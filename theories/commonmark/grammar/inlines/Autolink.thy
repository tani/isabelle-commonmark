theory Autolink
  imports RTG.RTG_Syntax Email_Autolink URI_Autolink
begin

section \<open>Autolinks (CommonMark 6.5)\<close>

text \<open>The two probes can share the private five-track email bank: each
  restores all scratch before returning. Inspect the opening bracket here
  so that on failure even that character is available to the next scanner.
  A successful scan commits by moving the body onto EmBody in reverse and
  removing the closing bracket. EmFlag is then a singleton: one for a URI,
  zero for email. The mailto prefix is implicit in the tag.\<close>

rtg_token al_lt :: scalar where
  "al_lt" ::= "scalar_of (ASCII ''<'')"
rtg_end

rtg_token al_tag :: "bool \<Rightarrow> scalar" where
  "al_tag uri" ::= "if uri then em_yes else em_no"
rtg_end

lemma al_tag_uri [simp]: "(al_tag uri = em_yes) = uri"
  using em_yes_no by (cases uri) (simp_all add: al_tag_def)

definition al_done :: "bool \<Rightarrow> source \<Rightarrow> source \<Rightarrow> (email_lane, scalar) store" where
  "al_done uri body rest = (em_store rest)(EmBody := rev body, EmFlag := [al_tag uri])"

rtg_fragment al_probe :: "(email_lane, scalar, bool option) probe" where
  "al_probe k" ::=
    bind_top "uri_probe EmSrc EmAux id" "u"
      (when_top "u"
         (\<open>k (Some True)\<close>)
       otherwise_top
         (bind_top "em_probe" "e"
            (\<open>k (if e then Some False else None)\<close>)))
rtg_end

rtg_fragment al_take :: "bool \<Rightarrow> (email_lane, scalar,scalar) phrase" where
  "al_take uri" ::=
    \<open>scan_while EmSrc EmBody (\<lambda>x. x \<noteq> em_gt)\<close>
    pop "EmSrc"
    push "EmFlag" "al_tag uri"
rtg_end

rtg_fragment al_scan :: "(email_lane, scalar,scalar) phrase" where
  "al_scan" ::=
    if_top "\<lambda>v. v EmSrc = Some al_lt"
      (pop "EmSrc"
       bind_top "al_probe" "r"
         (case_top "r"
            on "None" (push "EmSrc" "al_lt")
            on "Some uri" (\<open>al_take uri\<close>)))
    else_top (empty)
rtg_end

subsection \<open>Probe and commit\<close>

rtg_predicate al_uri :: "source \<Rightarrow> bool" where
  "al_uri xs" ::=
    "uri_prefix (take 34 xs) \<and>
      (case dropWhile uri_body_ch xs of [] \<Rightarrow> None | a # _ \<Rightarrow> Some a) = Some (scalar_of (ASCII ''>''))"
rtg_end

rtg_token al_class :: "source \<Rightarrow> bool option" where
  "al_class xs" ::=
    "Some True" when "al_uri xs"
    | "Some False" when "em_answer xs"
    | "None" otherwise
rtg_end

lemma al_probe_observes:
  assumes pos: "0 < n" and cap: "length xs \<le> n"
  shows "observes n al_probe (em_store xs) (al_class xs)"
proof (rule observesI)
  fix k out t
  assume cont: "derives n (k (al_class xs)) (em_store xs) out t"
  have branch: "derives n (if al_uri xs then k (Some True)
      else em_probe (\<lambda>e. k (if e then Some False else None))) (em_store xs) out t"
  proof (cases "al_uri xs")
    case True with cont show ?thesis by (simp add: al_class_def)
  next
    case False
    show ?thesis
      by (simp only: if_not_P[OF False], rule observes_derives[OF em_probe_observes[OF pos cap]])
         (use cont False in \<open>simp add: al_class_def\<close>)
  qed
  show "derives n (al_probe k) (em_store xs) out t"
    unfolding al_probe_def
    by (rule uri_probe_derives) (use cap branch in \<open>simp_all add: al_uri_def\<close>)
qed

lemma al_take_derives:
  assumes cap: "length xs < n" and close: "dropWhile (\<lambda>x. x \<noteq> em_gt) xs = c # rest"
  shows "derives n (al_take uri) (em_store xs) []
    (al_done uri (takeWhile (\<lambda>x. x \<noteq> em_gt) xs) rest)"
proof -
  let ?b = "rev (takeWhile (\<lambda>x. x \<noteq> em_gt) xs)"
  let ?s = "(em_store xs)(EmSrc := c # rest, EmBody := ?b)"
  have scan: "derives n (scan_while EmSrc EmBody (\<lambda>x. x \<noteq> em_gt)) (em_store xs) [] ?s"
    using scan_while_derives[of EmSrc EmBody "em_store xs" n "\<lambda>x. x \<noteq> em_gt"] cap close by simp
  have toss: "derives n (Discard EmSrc) ?s [] (?s(EmSrc := rest))"
    by (rule scalar_toss[where a=c]) simp
  have eq: "?s(EmSrc := rest) = (em_store rest)(EmBody := ?b)"
    by (auto simp: fun_eq_iff em_store_def split: email_lane.split)
  have push: "derives n (Store EmFlag (al_tag uri)) (?s(EmSrc := rest)) []
      (al_done uri (takeWhile (\<lambda>x. x \<noteq> em_gt) xs) rest)"
    using scalar_put[of "(em_store rest)(EmBody := ?b)" EmFlag n "al_tag uri"] cap
    by (simp add: eq al_done_def)
  show ?thesis unfolding al_take_def by (rule derives_seq0[OF scan derives_seq0[OF toss push]])
qed

lemma al_class_close:
  assumes hit: "al_class xs = Some uri"
  obtains c rest where "dropWhile (\<lambda>x. x \<noteq> em_gt) xs = c # rest"
proof (cases "dropWhile (\<lambda>x. x \<noteq> em_gt) xs")
  case Nil
  then have absent: "em_gt \<notin> set xs" by auto
  have no_uri: "\<not> al_uri xs"
  proof
    assume "al_uri xs"
    then have "em_gt \<in> set (dropWhile uri_body_ch xs)"
      by (cases "dropWhile uri_body_ch xs") (auto simp: al_uri_def em_gt_def)
    then show False using absent by (auto dest: set_dropWhileD)
  qed
  have "\<not> em_answer xs" by (simp only: em_answer_def Nil list.case simp_thms)
  with hit no_uri show thesis by (simp add: al_class_def)
next
  case (Cons c rest) then show thesis by (rule that)
qed

text \<open>Logical description of the final tracks. No list is passed through
  control: the only value returned by the combined probe is a nullable bit.\<close>

rtg_token al_result :: "source \<Rightarrow> (bool \<times> source \<times> source) option" where
  "al_result s" ::=
    "case s of [] \<Rightarrow> None | c # xs \<Rightarrow>
      if c = al_lt then map_option (\<lambda>uri. (uri, takeWhile (\<lambda>x. x \<noteq> em_gt) xs,
        tl (dropWhile (\<lambda>x. x \<noteq> em_gt) xs))) (al_class xs) else None"
rtg_end

definition al_after :: "source \<Rightarrow> (email_lane, scalar) store" where
  "al_after s = (case al_result s of None \<Rightarrow> em_store s | Some (uri,b,r) \<Rightarrow> al_done uri b r)"

lemma al_open_derives:
  assumes cap: "length xs < n"
  shows "derives n al_scan (em_store (al_lt # xs)) [] (al_after (al_lt # xs))"
proof -
  let ?k = "\<lambda>r. case r of None \<Rightarrow> Store EmSrc al_lt | Some uri \<Rightarrow> al_take uri"
  have update: "(em_store a)(EmSrc := b) = em_store b" for a b
    by (auto simp: fun_eq_iff em_store_def split: email_lane.split)
  have pop: "derives n (Discard EmSrc) (em_store (al_lt # xs)) [] (em_store xs)"
    using scalar_toss[of "em_store (al_lt # xs)" EmSrc al_lt xs n] by (simp add: update)
  have probe: "observes n al_probe (em_store xs) (al_class xs)"
    by (rule al_probe_observes) (use cap in simp_all)
  have call: "derives n (?k (al_class xs)) (em_store xs) [] (al_after (al_lt # xs))"
  proof (cases "al_class xs")
    case None
    then show ?thesis using scalar_put[of "em_store xs" EmSrc n al_lt] cap
      by (simp add: al_after_def al_result_def update)
  next
    case (Some uri)
    obtain c rest where close: "dropWhile (\<lambda>x. x \<noteq> em_gt) xs = c # rest"
      by (rule al_class_close[OF Some])
    show ?thesis using al_take_derives[OF cap close, of uri] Some close
      by (simp add: al_after_def al_result_def)
  qed
  show ?thesis unfolding al_scan_def
    by (rule derives.inspect)
       (use derives_seq0[OF pop observes_derives[where k="?k", OF probe call]] in \<open>simp add: peek_def\<close>)
qed

theorem al_scan_derives:
  assumes "length s \<le> n"
  shows "derives n al_scan (em_store s) [] (al_after s)"
proof (cases s)
  case Nil then show ?thesis
    by (simp add: al_scan_def al_after_def al_result_def derives.inspect peek_def derives.skip)
next
  case (Cons a xs)
  show ?thesis
  proof (cases "a = al_lt")
    case True with Cons assms show ?thesis by (simp add: al_open_derives)
  next
    case False with Cons show ?thesis
      by (simp add: al_scan_def al_after_def al_result_def derives.inspect peek_def derives.skip)
  qed
qed

end