theory Tape_Words
  imports Tape_Script
begin

definition move1 :: "'i \<Rightarrow> 'i \<Rightarrow> ('i,'a) script" where
  "move1 src dst = Inspect (\<lambda>v. case v src of None \<Rightarrow> Skip | Some x \<Rightarrow> Toss src ;; Put dst x)"

definition drain :: "'i \<Rightarrow> 'i \<Rightarrow> ('i,'a) script" where
  "drain src dst = Loop (Consume src) (\<lambda>v. v src \<noteq> None) (move1 src dst)"

fun pushes :: "'i \<Rightarrow> 'a list \<Rightarrow> ('i,'a) script" where
  "pushes dst [] = Skip"
| "pushes dst (x # xs) = Put dst x ;; pushes dst xs"

definition route :: "'i \<Rightarrow> 'i \<Rightarrow> ('a \<Rightarrow> 'a list) \<Rightarrow> ('i,'a) script" where
  "route src dst f = Loop (Consume src) (\<lambda>v. v src \<noteq> None)
    (Inspect (\<lambda>v. case v src of None \<Rightarrow> Skip | Some x \<Rightarrow> Toss src ;; pushes dst (f x)))"

definition scan_while :: "'i \<Rightarrow> 'i \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow> ('i,'a) script" where
  "scan_while src dst p = Loop (Consume src) (\<lambda>v. case v src of None \<Rightarrow> False | Some x \<Rightarrow> p x) (move1 src dst)"

lemma move1_runs:
  assumes "src \<noteq> dst" "s src = x # xs" "length (s dst) < n"
  shows "runs n (move1 src dst) s [] (s(src := xs, dst := x # s dst))"
proof -
  have a: "runs n (Toss src) s [] (s(src := xs))"
    using assms(2) by (rule runs.toss)
  have b: "runs n (Put dst x) (s(src := xs)) [] (s(src := xs, dst := x # s dst))"
    using assms(1,3) runs.put[of "s(src := xs)" dst n x] by simp
  have "runs n (Toss src ;; Put dst x) s ([] @ []) (s(src := xs, dst := x # s dst))"
    by (rule runs.seq[OF a b])
  then show ?thesis using assms by (simp add: move1_def peek_def runs.inspect)
qed

lemma pushes_runs:
  assumes "length (s dst) + length xs \<le> n"
  shows "runs n (pushes dst xs) s [] (s(dst := rev xs @ s dst))"
  using assms
proof (induction xs arbitrary: s)
  case Nil
  then show ?case by (simp add: runs.skip)
next
  case (Cons x xs)
  have a: "runs n (Put dst x) s [] (s(dst := x # s dst))"
    using Cons.prems by (intro runs.put) simp
  have b: "runs n (pushes dst xs) (s(dst := x # s dst)) []
    ((s(dst := x # s dst))(dst := rev xs @ (x # s dst)))"
    using Cons.IH[of "s(dst := x # s dst)"] Cons.prems by (simp only: fun_upd_same length_Cons add_Suc_right plus_1_eq_Suc)
  from runs.seq[OF a b] show ?case by (simp only: pushes.simps rev.simps append_assoc append_Cons append_Nil fun_upd_upd)
qed

lemma route_runs:
  assumes "src \<noteq> dst" "length (s dst) + length (concat (map f (s src))) \<le> n"
  shows "runs n (route src dst f) s []
    (s(src := [], dst := rev (concat (map f (s src))) @ s dst))"
  using assms
proof (induction "s src" arbitrary: s)
  case Nil
  have stop: "runs n (route src dst f) s [] s"
    unfolding route_def using Nil.hyps by (intro runs.stop) (simp add: peek_def)
  have eq: "s(src := [], dst := rev (concat (map f (s src))) @ s dst) = s"
    using Nil.hyps by (auto simp: fun_eq_iff)
  show ?case unfolding eq by (rule stop)
next
  case (Cons x xs)
  have sx: "s src = x # xs" using Cons.hyps(2) by simp
  define t where "t = s(src := xs, dst := rev (f x) @ s dst)"
  have pop: "runs n (Toss src) s [] (s(src := xs))"
    using sx by (rule runs.toss)
  have cap: "length ((s(src := xs)) dst) + length (f x) \<le> n"
    using Cons.prems sx by simp
  have push: "runs n (pushes dst (f x)) (s(src := xs)) [] t"
    using pushes_runs[of "s(src := xs)" dst "f x" n] cap Cons.prems(1) unfolding t_def by (simp only: fun_upd_apply not_sym[OF Cons.prems(1)] if_False)
  have body: "runs n (Inspect (\<lambda>v. case v src of None \<Rightarrow> Skip | Some x \<Rightarrow> Toss src ;; pushes dst (f x))) s [] t"
    using runs.seq[OF pop push] sx by (simp add: peek_def runs.inspect)
  have ts: "t src = xs" using Cons.prems(1) by (simp add: t_def)
  have bound: "length (t dst) + length (concat (map f (t src))) \<le> n"
    using Cons.prems sx by (simp add: t_def add.assoc add.commute add.left_commute)
  have ih: "runs n (route src dst f) t []
    (t(src := [], dst := rev (concat (map f (t src))) @ t dst))"
    by (rule Cons.hyps(1)) (use ts Cons.prems(1) bound in auto)
  have eq: "t(src := [], dst := rev (concat (map f (t src))) @ t dst) =
    s(src := [], dst := rev (concat (map f (s src))) @ s dst)"
    using Cons.prems(1) sx by (auto simp: t_def fun_eq_iff)
  have guard: "(\<lambda>v. v src \<noteq> None) (peek s)" using sx by (simp add: peek_def)
  have dec: "(\<lambda>v. v src \<noteq> None) (peek t) \<Longrightarrow> decreases (Consume src) s t"
    using ts sx by simp
  have tail: "runs n (Loop (Consume src) (\<lambda>v. v src \<noteq> None) (Inspect (\<lambda>v. case v src of None \<Rightarrow> Skip | Some x \<Rightarrow> Toss src ;; pushes dst (f x)))) t [] (s(src := [], dst := rev (concat (map f (s src))) @ s dst))"
    using ih eq unfolding route_def by simp
  show ?case unfolding route_def using runs.more[where g="\<lambda>v. v src \<noteq> None" and u="[]" and v="[]", OF guard body tail dec] by simp
qed

lemma scan_while_runs:
  assumes "src \<noteq> dst" "length (s src) + length (s dst) \<le> n"
  shows "runs n (scan_while src dst p) s []
    (s(src := dropWhile p (s src), dst := rev (takeWhile p (s src)) @ s dst))"
  using assms
proof (induction "s src" arbitrary: s)
  case Nil
  have stop: "runs n (scan_while src dst p) s [] s"
    unfolding scan_while_def using Nil.hyps by (intro runs.stop) (simp add: peek_def)
  have eq: "s(src := dropWhile p (s src), dst := rev (takeWhile p (s src)) @ s dst) = s"
    using Nil.hyps by (auto simp: fun_eq_iff)
  show ?case unfolding eq by (rule stop)
next
  case (Cons x xs)
  have sx: "s src = x # xs" using Cons.hyps(2) by simp
  show ?case
  proof (cases "p x")
    case False
    have stop: "runs n (scan_while src dst p) s [] s"
      unfolding scan_while_def using sx False by (intro runs.stop) (simp add: peek_def)
    have eq: "s(src := dropWhile p (s src), dst := rev (takeWhile p (s src)) @ s dst) = s"
      using sx False by (auto simp: fun_eq_iff)
    show ?thesis unfolding eq by (rule stop)
  next
    case True
    define t where "t = s(src := xs, dst := x # s dst)"
    have room: "length (s dst) < n" using sx Cons.prems by simp
    have body: "runs n (move1 src dst) s [] t"
      unfolding t_def by (rule move1_runs[OF Cons.prems(1) sx room])
    have ts: "t src = xs" using Cons.prems(1) by (simp add: t_def)
    have bound: "length (t src) + length (t dst) \<le> n"
      using sx Cons.prems by (simp add: t_def)
    have ih: "runs n (scan_while src dst p) t []
      (t(src := dropWhile p (t src), dst := rev (takeWhile p (t src)) @ t dst))"
      by (rule Cons.hyps(1)) (use ts Cons.prems(1) bound in auto)
    have eq: "t(src := dropWhile p (t src), dst := rev (takeWhile p (t src)) @ t dst) =
      s(src := dropWhile p (s src), dst := rev (takeWhile p (s src)) @ s dst)"
      using Cons.prems(1) sx True by (auto simp: t_def fun_eq_iff)
    have guard: "(\<lambda>v. case v src of None \<Rightarrow> False | Some x \<Rightarrow> p x) (peek s)"
      using sx True by (simp add: peek_def)
    have dec: "(\<lambda>v. case v src of None \<Rightarrow> False | Some x \<Rightarrow> p x) (peek t) \<Longrightarrow> decreases (Consume src) s t"
      using ts sx by simp
    have tail: "runs n (Loop (Consume src) (\<lambda>v. case v src of None \<Rightarrow> False | Some x \<Rightarrow> p x) (move1 src dst)) t []
      (s(src := dropWhile p (s src), dst := rev (takeWhile p (s src)) @ s dst))"
      using ih eq unfolding scan_while_def by simp
    show ?thesis unfolding scan_while_def
      using runs.more[where g="\<lambda>v. case v src of None \<Rightarrow> False | Some x \<Rightarrow> p x" and u="[]" and v="[]", OF guard body tail dec] by simp
  qed
qed

lemma drain_runs:
  assumes "src \<noteq> dst" "length (s src) + length (s dst) \<le> n"
  shows "runs n (drain src dst) s [] (s(src := [], dst := rev (s src) @ s dst))"
proof -
  have eq: "drain src dst = scan_while src dst (\<lambda>_. True)"
    unfolding drain_def scan_while_def by (rule arg_cong2[where f="Loop (Consume src)"]) (auto simp: fun_eq_iff split: option.splits)
  have take: "takeWhile (\<lambda>_. True) (s src) = s src"
    by (induction "s src") simp_all
  have drop: "dropWhile (\<lambda>_. True) (s src) = []"
    by (induction "s src") simp_all
  show ?thesis using scan_while_runs[OF assms, of "\<lambda>_. True"]
    unfolding eq[symmetric] take drop .
qed

end
