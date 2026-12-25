theory Email_Autolink
  imports Offset_Probes RTG.RTG_Syntax
begin

section \<open>Nondestructive email autolink probe on a private bank\<close>

text \<open>The bank has five tracks over the scalar alphabet. The source track
  holds the input, which follows the opening angle bracket. The auxiliary
  track holds a reversed prefix, the body track the text before the first
  closing bracket, the done track the consumed part of the body in reverse,
  and the flag track the verdict. Local parts and labels are scanned by
  loops; a label is judged on a fixed window of 64 symbols. All tracks except
  the source are empty before and after the probe.\<close>

datatype email_lane = EmSrc | EmAux | EmBody | EmDone | EmFlag

instance email_lane :: finite
proof
  have "UNIV = set [EmSrc, EmAux, EmBody, EmDone, EmFlag]"
    by (auto; case_tac x; auto)
  then show "finite (UNIV :: email_lane set)" by (metis finite_set)
qed

abbreviation em_yes :: scalar where "em_yes \<equiv> scalar_of 1"
abbreviation em_no :: scalar where "em_no \<equiv> scalar_of 0"

rtg_token em_gt :: "scalar" where
  "em_gt" ::= "scalar_of (ASCII ''>'')"
rtg_end

rtg_token em_at :: "scalar" where
  "em_at" ::= "scalar_of (ASCII ''@'')"
rtg_end

rtg_token em_dot :: "scalar" where
  "em_dot" ::= "scalar_of (ASCII ''.'')"
rtg_end

rtg_token em_hyphen :: "scalar" where
  "em_hyphen" ::= "scalar_of (ASCII ''-'')"
rtg_end

definition em_store :: "source \<Rightarrow> (email_lane, scalar) store" where
  "em_store xs i = (case i of EmSrc \<Rightarrow> xs | _ \<Rightarrow> [])"

lemma em_store_lanes [simp]:
  "em_store xs EmSrc = xs" "em_store xs EmAux = []" "em_store xs EmBody = []"
  "em_store xs EmDone = []" "em_store xs EmFlag = []"
  by (simp_all add: em_store_def)

subsection \<open>Mathematical description of the verdict\<close>

rtg_predicate em_local :: "scalar \<Rightarrow> bool" where
  "em_local c" ::=
    "(ascii_alnum c \<or> c \<in> set (ascii ''.!#$%&'*+/=?^_`{|}~-''))"
rtg_end

rtg_predicate em_label :: "source \<Rightarrow> bool" where
  "em_label l" ::=
    "(case l of
      [] \<Rightarrow> False
      | c # _ \<Rightarrow> length l \<le> 63 \<and> ascii_alnum c \<and> ascii_alnum (last l) \<and>
      list_all (\<lambda>x. ascii_alnum x \<or> x = em_hyphen) l)"
rtg_end

lemma em_dropWhile_length: "dropWhile P d = x # r \<Longrightarrow> length r < length d"
proof -
  assume h: "dropWhile P d = x # r"
  have "length (dropWhile P d) \<le> length d" by (rule length_dropWhile_le)
  with h show ?thesis by simp
qed

function em_dom :: "source \<Rightarrow> bool" where
  "em_dom d =
    (em_label (takeWhile (\<lambda>x. x \<noteq> em_dot) d) \<and>
     (case dropWhile (\<lambda>x. x \<noteq> em_dot) d of
        [] \<Rightarrow> True
      | _ # r \<Rightarrow> em_dom r))"
  by pat_completeness auto

termination
  by (relation "measure length")
     (auto split: list.splits dest: em_dropWhile_length)

declare em_dom.simps [simp del]

lemma em_yes_no: "em_yes \<noteq> em_no"
  by (simp add: point_inject[symmetric] point_scalar_of scalar_valid_def)

rtg_predicate em_body :: "source \<Rightarrow> bool" where
  "em_body b" ::=
    "(takeWhile em_local b \<noteq> [] \<and>
      (case dropWhile em_local b of
      [] \<Rightarrow> False
      | c # dm \<Rightarrow> c = em_at \<and> em_dom dm))"
rtg_end

rtg_predicate em_answer :: "source \<Rightarrow> bool" where
  "em_answer xs" ::=
    "(case dropWhile (\<lambda>x. x \<noteq> em_gt) xs of
      [] \<Rightarrow> False
      | _ \<Rightarrow> em_body (takeWhile (\<lambda>x. x \<noteq> em_gt) xs))"
rtg_end

lemma em_takeWhile_take: "takeWhile P (take m d) = take m (takeWhile P d)"
proof (induction d arbitrary: m)
  case Nil show ?case by simp
next
  case (Cons a d)
  show ?case by (cases m; cases "P a") (simp_all add: Cons.IH)
qed

lemma em_label_long: "63 < length l \<Longrightarrow> \<not> em_label l"
  by (cases l) (simp_all add: em_label_def)

lemma em_label_take: "em_label (take 64 l) = em_label l"
proof (cases "length l \<le> 63")
  case True then show ?thesis by simp
next
  case False
  then have "63 < length l" "63 < length (take 64 l)" by simp_all
  then show ?thesis by (simp add: em_label_long)
qed

lemma em_label_window:
  "em_label (takeWhile P (take 64 d)) = em_label (takeWhile P d)"
  by (simp only: em_takeWhile_take em_label_take)

subsection \<open>The production\<close>

rtg_fragment em_step :: "(email_lane, scalar,scalar) phrase" where
  "em_step" ::=
    bind_top "window EmBody 64" "w" (
      when_top "em_label (takeWhile (\<lambda>x. x \<noteq> em_dot) w)" (
        \<open>scan_while EmBody EmDone (\<lambda>x. x \<noteq> em_dot)\<close>
        inspect "v" (
          case_top "v EmBody"
            on "None" (push "EmFlag" "em_yes")
            on "Some _" (\<open>move1 EmBody EmDone\<close>))
      ) otherwise_top (
        push "EmFlag" "em_no"))
rtg_end

rtg_fragment em_labels :: "(email_lane, scalar,scalar) phrase" where
  "em_labels" ::=
    while "\<lambda>v. v EmFlag = None" decreases "EmBody" (em_step)
rtg_end

rtg_fragment em_local_test :: "(email_lane, scalar,scalar) phrase" where
  "em_local_test" ::=
    inspect "v" (
      case_top "v EmDone"
        on "None" (push "EmFlag" "em_no")
        on "Some _" (
          case_top "v EmBody"
            on "None" (push "EmFlag" "em_no")
            on "Some c" (
              when_top "c = em_at" (\<open>move1 EmBody EmDone\<close> em_labels)
              otherwise_top (push "EmFlag" "em_no"))))
rtg_end

rtg_fragment em_local_part :: "(email_lane, scalar,scalar) phrase" where
  "em_local_part" ::=
    \<open>scan_while EmBody EmDone em_local\<close> em_local_test
rtg_end

rtg_fragment em_restore :: "(email_lane, scalar,scalar) phrase" where
  "em_restore" ::=
    \<open>drain EmDone EmBody\<close> \<open>drain EmBody EmAux\<close> \<open>drain EmAux EmSrc\<close>
rtg_end

rtg_fragment em_finish :: "(bool \<Rightarrow> (email_lane, scalar,scalar) phrase) \<Rightarrow> (email_lane, scalar,scalar) phrase" where
  "em_finish k" ::=
    inspect "v" (
      case_top "v EmFlag"
        on "None" (em_restore \<open>k False\<close>)
        on "Some x" (pop "EmFlag" em_restore \<open>k (x = em_yes)\<close>))
rtg_end

rtg_fragment em_probe :: "(email_lane, scalar, bool) probe" where
  "em_probe k" ::=
    \<open>scan_while EmSrc EmAux (\<lambda>x. x \<noteq> em_gt)\<close>
    inspect "v" (
      case_top "v EmSrc"
        on "None" (\<open>drain EmAux EmSrc\<close> \<open>k False\<close>)
        on "Some _" (\<open>drain EmAux EmBody\<close> em_local_part \<open>em_finish k\<close>))
rtg_end

subsection \<open>Restoration\<close>

lemma em_finish_derives:
  assumes flag: "t EmFlag = [r]" and aux: "t EmAux = []" and rv: "rev (t EmDone) @ t EmBody = B"
    and src: "t EmSrc = R" and len: "length (t EmDone) + length (t EmBody) = length B"
    and cap: "length B + length R \<le> n"
    and cont: "derives n (k (r = em_yes)) (em_store (B @ R)) out w"
  shows "derives n (em_finish k) t out w"
proof -
  define t1 where "t1 = t(EmFlag := [])"
  define t2 where "t2 = t1(EmDone := [], EmBody := B)"
  define t3 where "t3 = t2(EmBody := [], EmAux := rev B)"
  define t4 where "t4 = t3(EmAux := [], EmSrc := B @ R)"
  have a: "derives n (Discard EmFlag) t [] t1" unfolding t1_def by (rule derives.toss) (rule flag)
  have b0: "derives n (drain EmDone EmBody) t1 []
      (t1(EmDone := [], EmBody := rev (t1 EmDone) @ t1 EmBody))"
    by (rule drain_derives) (use len cap in \<open>simp_all add: t1_def\<close>)
  have b: "derives n (drain EmDone EmBody) t1 [] t2"
    using b0 rv by (simp add: t1_def t2_def)
  have c0: "derives n (drain EmBody EmAux) t2 []
      (t2(EmBody := [], EmAux := rev (t2 EmBody) @ t2 EmAux))"
    by (rule drain_derives) (use cap aux len rv in \<open>simp_all add: t2_def t1_def\<close>)
  have c: "derives n (drain EmBody EmAux) t2 [] t3"
    using c0 aux by (simp add: t2_def t1_def t3_def)
  have d0: "derives n (drain EmAux EmSrc) t3 []
      (t3(EmAux := [], EmSrc := rev (t3 EmAux) @ t3 EmSrc))"
    by (rule drain_derives) (use cap src aux len rv in \<open>simp_all add: t3_def t2_def t1_def\<close>)
  have d: "derives n (drain EmAux EmSrc) t3 [] t4"
    using d0 src by (simp add: t3_def t2_def t1_def t4_def)
  have eq: "t4 = em_store (B @ R)"
    by (rule ext) (use flag aux rv src in \<open>simp add: t4_def t3_def t2_def t1_def em_store_def split: email_lane.split\<close>)
  have rs: "derives n em_restore t1 [] t4"
    unfolding em_restore_def by (rule derives_seq0[OF b derives_seq0[OF c d]])
  show ?thesis unfolding em_finish_def
    by (rule derives.inspect) (use flag derives_seq0[OF a derives_seq0[OF rs cont[folded eq]]]
        in \<open>simp add: peek_def\<close>)
qed

subsection \<open>The label loop\<close>

lemma em_labels_derives:
  assumes pos: "0 < n"
  shows "length (s EmBody) = m \<Longrightarrow> s EmFlag = [] \<Longrightarrow>
    length (s EmDone) + length (s EmBody) \<le> n \<Longrightarrow>
    \<exists>t. derives n em_labels s [] t \<and>
      t EmFlag = [if em_dom (s EmBody) then em_yes else em_no] \<and>
      t EmSrc = s EmSrc \<and> t EmAux = s EmAux \<and>
      rev (t EmDone) @ t EmBody = rev (s EmDone) @ s EmBody \<and>
      length (t EmDone) + length (t EmBody) = length (s EmDone) + length (s EmBody)"
proof (induction m arbitrary: s rule: less_induct)
  case (less m s)
  have flag: "s EmFlag = []" and cap: "length (s EmDone) + length (s EmBody) \<le> n"
    using less.prems by simp_all
  define L where "L = takeWhile (\<lambda>x. x \<noteq> em_dot) (s EmBody)"
  define M where "M = dropWhile (\<lambda>x. x \<noteq> em_dot) (s EmBody)"
  have split: "s EmBody = L @ M" unfolding L_def M_def by simp
  have dom: "em_dom (s EmBody) = (em_label L \<and> (case M of [] \<Rightarrow> True | _ # r \<Rightarrow> em_dom r))"
    unfolding L_def M_def by (rule em_dom.simps)
  have guard: "(\<lambda>v. v EmFlag = None) (peek s)" using flag by (simp add: peek_def)
  have win: "length (s EmBody) \<le> n" using cap by simp
  have wl: "em_label (takeWhile (\<lambda>x. x \<noteq> em_dot) (take 64 (s EmBody))) = em_label L"
    by (simp add: em_label_window L_def)
  show ?case
  proof (cases "em_label L")
    case False
    define u where "u = s(EmFlag := [em_no])"
    have put: "derives n (Store EmFlag em_no) s [] u"
      using scalar_put[of s EmFlag n em_no] pos flag by (simp add: u_def)
    have body: "derives n em_step s [] u" unfolding em_step_def
      by (rule window_derives[where s=s and i=EmBody, OF win]) (use put False wl in simp)
    have stop: "derives n em_labels u [] u"
      unfolding em_labels_def by (rule derives.stop) (simp add: u_def peek_def)
    have loop: "derives n em_labels s [] u"
      unfolding em_labels_def
      by (rule derives_more0[OF guard body stop[unfolded em_labels_def]]) (simp add: u_def peek_def)
    have fl: "u EmFlag = [em_no]" by (simp add: u_def)
    have nd: "\<not> em_dom (s EmBody)" using dom False by simp
    show ?thesis
    proof (rule exI[of _ u], intro conjI)
      show "derives n em_labels s [] u" by (rule loop)
      show "u EmFlag = [if em_dom (s EmBody) then em_yes else em_no]" using nd by (simp add: u_def)
      show "u EmSrc = s EmSrc" "u EmAux = s EmAux" by (simp_all add: u_def)
      show "rev (u EmDone) @ u EmBody = rev (s EmDone) @ s EmBody" by (simp add: u_def)
      show "length (u EmDone) + length (u EmBody) = length (s EmDone) + length (s EmBody)"
        by (simp add: u_def)
    qed
  next
    case True
    define s1 where "s1 = s(EmBody := M, EmDone := rev L @ s EmDone)"
    have scan: "derives n (scan_while EmBody EmDone (\<lambda>x. x \<noteq> em_dot)) s [] s1"
      using scan_while_derives[of EmBody EmDone s n "\<lambda>x. x \<noteq> em_dot"] cap
      by (simp add: s1_def L_def M_def)
    show ?thesis
    proof (cases M)
      case Nil
      define s2 where "s2 = s1(EmFlag := [em_yes])"
      have put: "derives n (Store EmFlag em_yes) s1 [] s2"
        using scalar_put[of s1 EmFlag n em_yes] pos flag by (simp add: s2_def s1_def)
      have insp: "derives n (Predict (\<lambda>v. case v EmBody of None \<Rightarrow> Store EmFlag em_yes
          | Some _ \<Rightarrow> move1 EmBody EmDone)) s1 [] s2"
        by (rule derives.inspect) (use put Nil in \<open>simp add: peek_def s1_def\<close>)
      have body: "derives n em_step s [] s2" unfolding em_step_def
        by (rule window_derives[where s=s and i=EmBody, OF win]) (use derives_seq0[OF scan insp] True wl in simp)
      have stop: "derives n em_labels s2 [] s2"
        unfolding em_labels_def by (rule derives.stop) (simp add: s2_def peek_def)
      have loop: "derives n em_labels s [] s2"
        unfolding em_labels_def
        by (rule derives_more0[OF guard body stop[unfolded em_labels_def]]) (simp add: s2_def peek_def)
      have sp: "s EmBody = L" using split Nil by simp
      have nd: "em_dom (s EmBody)" using dom True Nil by simp
      have fl: "s2 EmFlag = [em_yes]" by (simp add: s2_def s1_def)
      show ?thesis
      proof (rule exI[of _ s2], intro conjI)
        show "derives n em_labels s [] s2" by (rule loop)
        show "s2 EmFlag = [if em_dom (s EmBody) then em_yes else em_no]" using nd fl by simp
        show "s2 EmSrc = s EmSrc" "s2 EmAux = s EmAux" by (simp_all add: s2_def s1_def)
        show "rev (s2 EmDone) @ s2 EmBody = rev (s EmDone) @ s EmBody"
          using sp Nil by (simp add: s2_def s1_def)
        show "length (s2 EmDone) + length (s2 EmBody) = length (s EmDone) + length (s EmBody)"
          using sp Nil by (simp add: s2_def s1_def)
      qed
    next
      case (Cons x r)
      define s2 where "s2 = s1(EmBody := r, EmDone := x # s1 EmDone)"
      have room: "length (s1 EmDone) < n" using cap split Cons by (simp add: s1_def)
      have mv: "derives n (move1 EmBody EmDone) s1 [] s2"
        unfolding s2_def by (rule move1_derives) (use room Cons in \<open>simp_all add: s1_def\<close>)
      have insp: "derives n (Predict (\<lambda>v. case v EmBody of None \<Rightarrow> Store EmFlag em_yes
          | Some _ \<Rightarrow> move1 EmBody EmDone)) s1 [] s2"
        by (rule derives.inspect) (use mv Cons in \<open>simp add: peek_def s1_def\<close>)
      have body: "derives n em_step s [] s2" unfolding em_step_def
        by (rule window_derives[where s=s and i=EmBody, OF win]) (use derives_seq0[OF scan insp] True wl in simp)
      have lenr: "length r < m"
        using less.prems(1) split Cons by simp
      have s2f: "s2 EmFlag = []" using flag by (simp add: s2_def s1_def)
      have s2b: "s2 EmBody = r" by (simp add: s2_def s1_def)
      have s2c: "length (s2 EmDone) + length (s2 EmBody) \<le> n"
        using cap split Cons by (simp add: s2_def s1_def)
      have s2len: "length (s2 EmBody) = length r" using s2b by simp
      obtain t where tr: "derives n em_labels s2 [] t" and tf: "t EmFlag = [if em_dom (s2 EmBody) then em_yes else em_no]"
        and ts: "t EmSrc = s2 EmSrc" and ta: "t EmAux = s2 EmAux"
        and trv: "rev (t EmDone) @ t EmBody = rev (s2 EmDone) @ s2 EmBody"
        and tl: "length (t EmDone) + length (t EmBody) = length (s2 EmDone) + length (s2 EmBody)"
        using less.IH[of "length r" s2, OF lenr s2len s2f s2c] by blast
      have loop: "derives n em_labels s [] t"
        unfolding em_labels_def
        by (rule derives_more0[OF guard body tr[unfolded em_labels_def]])
          (use split Cons s2b in simp)
      have dr: "em_dom (s EmBody) = em_dom r" using dom True Cons by simp
      show ?thesis
      proof (rule exI[of _ t], intro conjI)
        show "derives n em_labels s [] t" by (rule loop)
        show "t EmFlag = [if em_dom (s EmBody) then em_yes else em_no]" using tf dr s2b by simp
        show "t EmSrc = s EmSrc" using ts by (simp add: s2_def s1_def)
        show "t EmAux = s EmAux" using ta by (simp add: s2_def s1_def)
        show "rev (t EmDone) @ t EmBody = rev (s EmDone) @ s EmBody"
          using trv split Cons by (simp add: s2_def s1_def)
        show "length (t EmDone) + length (t EmBody) = length (s EmDone) + length (s EmBody)"
          using tl split Cons by (simp add: s2_def s1_def)
      qed
    qed
  qed
qed


subsection \<open>The local part\<close>

lemma em_local_derives:
  assumes pos: "0 < n" and flag: "s EmFlag = []" and dn: "s EmDone = []"
    and cap: "length (s EmBody) \<le> n"
  shows "\<exists>t. derives n em_local_part s [] t \<and>
    t EmFlag = [if em_body (s EmBody) then em_yes else em_no] \<and>
    t EmSrc = s EmSrc \<and> t EmAux = s EmAux \<and>
    rev (t EmDone) @ t EmBody = s EmBody \<and>
    length (t EmDone) + length (t EmBody) = length (s EmBody)"
proof -
  define L where "L = takeWhile em_local (s EmBody)"
  define M where "M = dropWhile em_local (s EmBody)"
  have split: "s EmBody = L @ M" unfolding L_def M_def by simp
  have bd: "em_body (s EmBody) =
      (L \<noteq> [] \<and> (case M of [] \<Rightarrow> False | c # dm \<Rightarrow> c = em_at \<and> em_dom dm))"
    unfolding em_body_def L_def M_def by (rule HOL.refl)
  define s1 where "s1 = s(EmBody := M, EmDone := rev L)"
  have scan: "derives n (scan_while EmBody EmDone em_local) s [] s1"
    using scan_while_derives[of EmBody EmDone s n em_local] cap dn by (simp add: s1_def L_def M_def)
  have s1f: "s1 EmFlag = []" using flag by (simp add: s1_def)
  have fail: "derives n em_local_test s1 [] (s1(EmFlag := [em_no])) \<Longrightarrow> \<not> em_body (s EmBody) \<Longrightarrow> ?thesis"
  proof -
    assume r: "derives n em_local_test s1 [] (s1(EmFlag := [em_no]))" and nb: "\<not> em_body (s EmBody)"
    show ?thesis
    proof (rule exI[of _ "s1(EmFlag := [em_no])"], intro conjI)
      show "derives n em_local_part s [] (s1(EmFlag := [em_no]))"
        unfolding em_local_part_def by (rule derives_seq0[OF scan r])
      show "(s1(EmFlag := [em_no])) EmFlag = [if em_body (s EmBody) then em_yes else em_no]"
        using nb by simp
      show "(s1(EmFlag := [em_no])) EmSrc = s EmSrc" "(s1(EmFlag := [em_no])) EmAux = s EmAux"
        by (simp_all add: s1_def)
      show "rev ((s1(EmFlag := [em_no])) EmDone) @ (s1(EmFlag := [em_no])) EmBody = s EmBody"
        using split by (simp add: s1_def)
      show "length ((s1(EmFlag := [em_no])) EmDone) + length ((s1(EmFlag := [em_no])) EmBody) = length (s EmBody)"
        using split by (simp add: s1_def)
    qed
  qed
  have put: "derives n (Store EmFlag em_no) s1 [] (s1(EmFlag := [em_no]))"
    using scalar_put[of s1 EmFlag n em_no] pos s1f by simp
  show ?thesis
  proof (cases "L = []")
    case True
    have "derives n em_local_test s1 [] (s1(EmFlag := [em_no]))"
      unfolding em_local_test_def by (rule derives.inspect) (use put True in \<open>simp add: peek_def s1_def\<close>)
    moreover have "\<not> em_body (s EmBody)" using True bd by simp
    ultimately show ?thesis by (rule fail)
  next
    case False
    obtain l' ls' where rl: "rev L = l' # ls'" using False by (cases "rev L") simp_all
    have s1d: "s1 EmDone = l' # ls'" using rl by (simp add: s1_def)
    show ?thesis
    proof (cases M)
      case Nil
      have "derives n em_local_test s1 [] (s1(EmFlag := [em_no]))"
        unfolding em_local_test_def by (rule derives.inspect) (use put Nil s1d in \<open>simp add: peek_def s1_def\<close>)
      moreover have "\<not> em_body (s EmBody)" using Nil bd by simp
      ultimately show ?thesis by (rule fail)
    next
      case (Cons c D)
      have s1b: "s1 EmBody = c # D" using Cons by (simp add: s1_def)
      show ?thesis
      proof (cases "c = em_at")
        case False
        have "derives n em_local_test s1 [] (s1(EmFlag := [em_no]))"
          unfolding em_local_test_def by (rule derives.inspect) (use put s1d s1b False in \<open>simp add: peek_def\<close>)
        moreover have "\<not> em_body (s EmBody)" using Cons False bd by simp
        ultimately show ?thesis by (rule fail)
      next
        case True
        define s2 where "s2 = s1(EmBody := D, EmDone := c # s1 EmDone)"
        have room: "length (s1 EmDone) < n" using cap split Cons s1d by (simp add: s1_def)
        have mv: "derives n (move1 EmBody EmDone) s1 [] s2"
          unfolding s2_def by (rule move1_derives) (use room s1b in simp_all)
        have s2f: "s2 EmFlag = []" using s1f by (simp add: s2_def)
        have s2b: "s2 EmBody = D" by (simp add: s2_def)
        have s2c: "length (s2 EmDone) + length (s2 EmBody) \<le> n"
          using cap split Cons s1d by (simp add: s2_def s1_def)
        obtain t where tr: "derives n em_labels s2 [] t"
          and tf: "t EmFlag = [if em_dom (s2 EmBody) then em_yes else em_no]"
          and ts: "t EmSrc = s2 EmSrc" and ta: "t EmAux = s2 EmAux"
          and trv: "rev (t EmDone) @ t EmBody = rev (s2 EmDone) @ s2 EmBody"
          and tl: "length (t EmDone) + length (t EmBody) = length (s2 EmDone) + length (s2 EmBody)"
          using em_labels_derives[OF pos HOL.refl s2f s2c] by blast
        have test: "derives n em_local_test s1 [] t"
          unfolding em_local_test_def by (rule derives.inspect) (use derives_seq0[OF mv tr] s1d s1b True in \<open>simp add: peek_def\<close>)
        have eb: "em_body (s EmBody) = em_dom D" using bd False Cons True by simp
        show ?thesis
        proof (rule exI[of _ t], intro conjI)
          show "derives n em_local_part s [] t" unfolding em_local_part_def by (rule derives_seq0[OF scan test])
          show "t EmFlag = [if em_body (s EmBody) then em_yes else em_no]" using tf eb s2b by simp
          show "t EmSrc = s EmSrc" using ts by (simp add: s2_def s1_def)
          show "t EmAux = s EmAux" using ta by (simp add: s2_def s1_def)
          show "rev (t EmDone) @ t EmBody = s EmBody"
            using trv split Cons by (simp add: s2_def s1_def)
          show "length (t EmDone) + length (t EmBody) = length (s EmBody)"
            using tl split Cons by (simp add: s2_def s1_def)
        qed
      qed
    qed
  qed
qed

subsection \<open>The probe observes the answer\<close>

theorem em_probe_observes:
  assumes pos: "0 < n" and len: "length xs \<le> n"
  shows "observes n em_probe (em_store xs) (em_answer xs)"
proof (rule observesI)
  fix k out t
  assume cont: "derives n (k (em_answer xs)) (em_store xs) out t"
  define s where "s = em_store xs"
  define B where "B = takeWhile (\<lambda>x. x \<noteq> em_gt) xs"
  define R where "R = dropWhile (\<lambda>x. x \<noteq> em_gt) xs"
  have split: "xs = B @ R" unfolding B_def R_def by simp
  define s1 where "s1 = s(EmSrc := R, EmAux := rev B)"
  have scan: "derives n (scan_while EmSrc EmAux (\<lambda>x. x \<noteq> em_gt)) s [] s1"
    using scan_while_derives[of EmSrc EmAux s n "\<lambda>x. x \<noteq> em_gt"] len
    by (simp add: s1_def s_def B_def R_def)
  have sans: "em_answer xs = (case R of [] \<Rightarrow> False | _ \<Rightarrow> em_body B)"
    unfolding em_answer_def R_def B_def by (rule HOL.refl)
  show "derives n (em_probe k) (em_store xs) out t"
    unfolding em_probe_def s_def[symmetric]
  proof (rule derives_seq0[OF scan])
    show "derives n (Predict (\<lambda>v. case v EmSrc of None \<Rightarrow> drain EmAux EmSrc ;; k False
        | Some _ \<Rightarrow> drain EmAux EmBody ;; em_local_part ;; em_finish k)) s1 out t"
    proof (cases R)
      case Nil
      have d: "derives n (drain EmAux EmSrc) s1 [] (s1(EmAux := [], EmSrc := rev (s1 EmAux) @ s1 EmSrc))"
        by (rule drain_derives) (use len split Nil in \<open>simp_all add: s1_def s_def\<close>)
      have eq: "s1(EmAux := [], EmSrc := rev (s1 EmAux) @ s1 EmSrc) = s"
        using split Nil by (auto simp: s1_def s_def fun_eq_iff em_store_def split: email_lane.split)
      have c: "derives n (k False) s out t" using cont sans Nil by (simp add: s_def)
      show ?thesis
        by (rule derives.inspect)
           (use derives_seq0[OF d c[folded eq]] Nil in \<open>simp add: peek_def s1_def\<close>)
    next
      case (Cons g R')
      define s2 where "s2 = s1(EmAux := [], EmBody := B)"
      have d0: "derives n (drain EmAux EmBody) s1 [] (s1(EmAux := [], EmBody := rev (s1 EmAux) @ s1 EmBody))"
        by (rule drain_derives) (use len split in \<open>simp_all add: s1_def s_def\<close>)
      have d: "derives n (drain EmAux EmBody) s1 [] s2"
        using d0 by (simp add: s2_def s1_def s_def)
      have s2f: "s2 EmFlag = []" and s2d: "s2 EmDone = []" and s2b: "s2 EmBody = B"
        and s2s: "s2 EmSrc = R" and s2a: "s2 EmAux = []"
        by (simp_all add: s2_def s1_def s_def)
      have lb: "length B \<le> n" using len split by simp
      obtain t0 where lr: "derives n em_local_part s2 [] t0"
        and tf: "t0 EmFlag = [if em_body (s2 EmBody) then em_yes else em_no]"
        and ts: "t0 EmSrc = s2 EmSrc" and ta: "t0 EmAux = s2 EmAux"
        and trv: "rev (t0 EmDone) @ t0 EmBody = s2 EmBody"
        and tl: "length (t0 EmDone) + length (t0 EmBody) = length (s2 EmBody)"
        using em_local_derives[OF pos s2f s2d] lb s2b by blast
      have eq: "em_store (B @ R) = em_store xs" using split by simp
      have rr: "((if em_body B then em_yes else em_no) = em_yes) = em_answer xs"
        using sans Cons em_yes_no by simp
      have fin: "derives n (em_finish k) t0 out t"
      proof (rule em_finish_derives[where r="if em_body B then em_yes else em_no" and B=B and R=R])
        show "t0 EmFlag = [if em_body B then em_yes else em_no]" using tf s2b by (simp only:)
        show "t0 EmAux = []" using ta s2a by (simp only:)
        show "rev (t0 EmDone) @ t0 EmBody = B" using trv s2b by (simp only:)
        show "t0 EmSrc = R" using ts s2s by (simp only:)
        show "length (t0 EmDone) + length (t0 EmBody) = length B" using tl s2b by (simp only:)
        show "length B + length R \<le> n" using len split by (metis length_append)
        show "derives n (k ((if em_body B then em_yes else em_no) = em_yes)) (em_store (B @ R)) out t"
          by (simp only: rr eq cont)
      qed
      show ?thesis
        by (rule derives.inspect)
           (use derives_seq0[OF d derives_seq0[OF lr fin]] Cons in \<open>simp add: peek_def s1_def\<close>)
    qed
  qed
qed

end
