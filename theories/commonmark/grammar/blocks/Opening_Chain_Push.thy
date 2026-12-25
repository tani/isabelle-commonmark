theory Opening_Chain_Push
  imports Container_Frames Opening_Chain
begin

section \<open>Pushing a chain of openings onto the frame track\<close>

text \<open>The openings recognised on one line wait on one lane, the first
  (outermost) opening at the head. Each is turned into one or two frame
  summaries on the frame lane: a quote is one frame; an item is one frame
  preceded by a list frame unless the innermost frame is already a list of
  the same kind. Growing the frame lane by two cells per opening is the
  whole budget, and the opening lane only shrinks.\<close>

definition fr_list_new :: "bool \<Rightarrow> scalar \<Rightarrow> scalar \<Rightarrow> scalar \<Rightarrow> fr_sym" where
  "fr_list_new k c hi lo = FSList k c (if k then Some (hi, lo) else None) True None False"

definition fr_joins :: "bool \<Rightarrow> scalar \<Rightarrow> fr_sym \<Rightarrow> bool" where
  "fr_joins k c f = (case f of FSList k' c' _ _ _ _ \<Rightarrow> k' = k \<and> c' = c | _ \<Rightarrow> False)"

definition fr_joins_top :: "bool \<Rightarrow> scalar \<Rightarrow> fr_sym list \<Rightarrow> bool" where
  "fr_joins_top k c fs = (case fs of f # _ \<Rightarrow> fr_joins k c f | [] \<Rightarrow> False)"

fun fr_push1 :: "open_symbol \<Rightarrow> fr_sym list \<Rightarrow> fr_sym list" where
  "fr_push1 QuoteOpen fs = FSQuote # fs"
| "fr_push1 (ItemOpen k c hi lo nd) fs = FSItem nd False False False False #
     (if fr_joins_top k c fs then fs else fr_list_new k c hi lo # fs)"

primrec fr_pushes :: "open_symbol list \<Rightarrow> fr_sym list \<Rightarrow> fr_sym list" where
  "fr_pushes [] fs = fs"
| "fr_pushes (x # os) fs = fr_pushes os (fr_push1 x fs)"

lemma fr_push1_length: "length (fr_push1 x fs) \<le> length fs + 2"
  by (cases x) simp_all

lemma fr_pushes_length: "length (fr_pushes os fs) \<le> length fs + 2 * length os"
proof (induction os arbitrary: fs)
  case Nil show ?case by simp
next
  case (Cons x os)
  have "length (fr_pushes os (fr_push1 x fs)) \<le> length (fr_push1 x fs) + 2 * length os" by (rule Cons.IH)
  also have "\<dots> \<le> length fs + 2 * length (x # os)" using fr_push1_length[of x fs] by simp
  finally show ?case by simp
qed

text \<open>Whether finishing a start chain must first close the innermost matched
  frame: a matched list frame survives only when the first opening is an item
  of the same list kind.\<close>

definition fr_drops :: "fr_sym \<Rightarrow> open_symbol option \<Rightarrow> bool" where
  "fr_drops f o' = (case f of
      FSList k c _ _ _ _ \<Rightarrow> (case o' of Some (ItemOpen k' c' _ _ _) \<Rightarrow> \<not> (k' = k \<and> c' = c) | _ \<Rightarrow> True)
    | _ \<Rightarrow> False)"

locale push_codec = frame_codec enc dec for enc :: "fr_sym \<Rightarrow> 'a" and dec +
  fixes oenc :: "open_symbol \<Rightarrow> 'a" and odec :: "'a \<Rightarrow> open_symbol"
  assumes odec_oenc [simp]: "odec (oenc x) = x"
begin

definition push_item :: "'i \<Rightarrow> bool \<Rightarrow> scalar \<Rightarrow> scalar \<Rightarrow> scalar \<Rightarrow> scalar \<Rightarrow> ('i,'a,scalar) phrase" where
  "push_item A k c hi lo nd = Predict (\<lambda>w.
     (if (case w A of Some a \<Rightarrow> fr_joins k c (dec a) | None \<Rightarrow> False) then Silent
      else Store A (enc (fr_list_new k c hi lo))) ;;
     Store A (enc (FSItem nd False False False False)))"

definition push_open :: "'i \<Rightarrow> 'i \<Rightarrow> ('i,'a,scalar) phrase" where
  "push_open O' A = Predict (\<lambda>v. case v O' of None \<Rightarrow> Silent | Some o' \<Rightarrow>
     Discard O' ;; (case odec o' of
        QuoteOpen \<Rightarrow> Store A (enc FSQuote)
      | ItemOpen k c hi lo nd \<Rightarrow> push_item A k c hi lo nd))"

definition push_opens :: "'i \<Rightarrow> 'i \<Rightarrow> ('i,'a,scalar) phrase" where
  "push_opens O' A = Repeat (Consume O') (\<lambda>v. v O' \<noteq> None) (push_open O' A)"

definition keep_probe :: "'i \<Rightarrow> 'i \<Rightarrow> ('i,'a,bool) probe" where
  "keep_probe F O' k = Predict (\<lambda>v.
     k (case v F of Some a \<Rightarrow> fr_drops (dec a) (map_option odec (v O')) | None \<Rightarrow> False))"

lemma push_item_derives:
  assumes "s A = map enc fs" "length fs + 2 \<le> n"
  shows "derives n (push_item A k c hi lo nd) s []
    (s(A := map enc (fr_push1 (ItemOpen k c hi lo nd) fs)))"
proof -
  let ?J = "fr_joins_top k c fs"
  let ?fs1 = "if ?J then fs else fr_list_new k c hi lo # fs"
  have pk: "(case peek s A of Some a \<Rightarrow> fr_joins k c (dec a) | None \<Rightarrow> False) = ?J"
    using assms(1) by (cases fs) (simp_all add: peek_def fr_joins_top_def)
  have first: "derives n (if ?J then Silent else Store A (enc (fr_list_new k c hi lo))) s []
      (s(A := map enc ?fs1))"
  proof (cases ?J)
    case True
    have "s(A := map enc fs) = s" using assms(1) by (auto simp: fun_eq_iff)
    then show ?thesis using True by (simp add: derives.skip)
  next
    case False
    have "derives n (Store A (enc (fr_list_new k c hi lo))) s [] (s(A := enc (fr_list_new k c hi lo) # s A))"
      using assms by (intro derives.put) simp
    then show ?thesis using False assms(1) by simp
  qed
  have second: "derives n (Store A (enc (FSItem nd False False False False))) (s(A := map enc ?fs1)) []
      (s(A := map enc (FSItem nd False False False False # ?fs1)))"
    using assms by (intro put_derives) (auto simp: fun_upd_idem)
  show ?thesis
    unfolding push_item_def using derives_seq0[OF first second]
    by (intro derives.inspect) (simp only: pk fr_push1.simps; simp)
qed

lemma push_open_derives:
  assumes ne: "A \<noteq> O'" and "s O' = map oenc (x # xs)" "s A = map enc fs" "length fs + 2 \<le> n"
  shows "derives n (push_open O' A) s []
    (s(O' := map oenc xs, A := map enc (fr_push1 x fs)))"
proof -
  let ?s1 = "s(O' := map oenc xs)"
  have pop: "derives n (Discard O') s [] ?s1"
    using assms(2) by (intro derives.toss) simp
  have a1: "?s1 A = map enc fs" using assms(3) ne by simp
  have body: "derives n (case x of QuoteOpen \<Rightarrow> Store A (enc FSQuote)
        | ItemOpen k c hi lo nd \<Rightarrow> push_item A k c hi lo nd) ?s1 []
      (?s1(A := map enc (fr_push1 x fs)))"
  proof (cases x)
    case QuoteOpen
    have "derives n (Store A (enc FSQuote)) ?s1 [] (?s1(A := enc FSQuote # ?s1 A))"
      using a1 assms(4) by (intro derives.put) simp
    then show ?thesis using QuoteOpen a1 by simp
  next
    case (ItemOpen k c hi lo nd)
    show ?thesis using push_item_derives[where s="?s1" and A=A and fs=fs and n=n, OF a1 assms(4), of k c hi lo nd] ItemOpen by simp
  qed
  show ?thesis
    unfolding push_open_def using derives_seq0[OF pop body] assms(2)
    by (intro derives.inspect) (simp add: peek_def)
qed

lemma push_opens_derives:
  assumes ne: "A \<noteq> O'" and "s O' = map oenc os" "s A = map enc fs"
    "length fs + 2 * length os \<le> n"
  shows "derives n (push_opens O' A) s [] (s(O' := [], A := map enc (fr_pushes os fs)))"
  using assms(2-)
proof (induction os arbitrary: s fs)
  case Nil
  have "s(O' := [], A := map enc fs) = s" using Nil by (auto simp: fun_eq_iff ne)
  moreover have "derives n (push_opens O' A) s [] s"
    unfolding push_opens_def using Nil(1) by (intro derives.stop) (simp add: peek_def)
  ultimately show ?case by (simp only: fr_pushes.simps(1))
next
  case (Cons x os)
  let ?s1 = "s(O' := map oenc os, A := map enc (fr_push1 x fs))"
  have step: "derives n (push_open O' A) s [] ?s1"
    by (rule push_open_derives[OF ne Cons.prems(1,2)]) (use Cons.prems(3) in simp)
  have rest: "derives n (push_opens O' A) ?s1 [] (?s1(O' := [], A := map enc (fr_pushes os (fr_push1 x fs))))"
    by (rule Cons.IH) (use ne fr_push1_length[of x fs] Cons.prems(3) in simp_all)
  have eq: "?s1(O' := [], A := map enc (fr_pushes os (fr_push1 x fs))) =
      s(O' := [], A := map enc (fr_pushes (x # os) fs))"
    using ne by (auto simp: fun_eq_iff)
  show ?case unfolding push_opens_def
    by (rule derives_more0[OF _ step rest[unfolded push_opens_def, unfolded eq]])
      (use ne Cons.prems(1) in \<open>simp_all add: peek_def\<close>)
qed

lemma keep_probe_observes:
  assumes "s F = map enc (f # ms)" "s O' = map oenc os"
  shows "observes n (keep_probe F O') s (fr_drops f (case os of [] \<Rightarrow> None | x # _ \<Rightarrow> Some x))"
proof (rule observesI)
  fix k out t
  assume "derives n (k (fr_drops f (case os of [] \<Rightarrow> None | x # _ \<Rightarrow> Some x))) s out t"
  moreover have "(case peek s F of Some a \<Rightarrow> fr_drops (dec a) (map_option odec (peek s O')) | None \<Rightarrow> False)
      = fr_drops f (case os of [] \<Rightarrow> None | x # _ \<Rightarrow> Some x)"
    using assms by (cases os) (simp_all add: peek_def)
  ultimately show "derives n (keep_probe F O' k) s out t"
    unfolding keep_probe_def by (intro derives.inspect) simp
qed

end

end
