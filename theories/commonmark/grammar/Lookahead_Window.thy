theory Lookahead_Window
  imports Track_Transfer
begin

section \<open>Fixed lookahead by reversible head operations\<close>

text \<open>Lookahead widths are constants of a pass, not input-dependent
  offsets. Each level reads just the exposed symbol. The pending fixed
  sequence of puts restores that prefix before control branches.\<close>

fun window :: "'i \<Rightarrow> nat \<Rightarrow> ('a list \<Rightarrow> ('i,'a,scalar) phrase) \<Rightarrow> ('i,'a,scalar) phrase" where
  "window i 0 k = k []"
| "window i (Suc n) k = Predict (\<lambda>v. case v i of None \<Rightarrow> k []
      | Some c \<Rightarrow> Discard i ;; window i n (\<lambda>xs. Store i c ;; k (c # xs)))"

lemma window_derives:
  assumes room: "length (s i) \<le> n"
    and cont: "derives n (k (take m (s i))) s out t"
  shows "derives n (window i m k) s out t"
  using room cont
proof (induction m arbitrary: k s)
  case 0 then show ?case by simp
next
  case (Suc m)
  show ?case
  proof (cases "s i")
    case Nil with Suc.prems show ?thesis by (simp add: peek_def derives.inspect)
  next
    case (Cons c cs)
    have pop: "derives n (Discard i) s [] (s(i := cs))" by (rule scalar_toss[where a=c]) (rule Cons)
    have cap: "length ((s(i := cs)) i) < n" using Suc.prems(1) Cons by simp
    have push: "derives n (Store i c) (s(i := cs)) [] s"
    proof -
      have eq: "(s(i := cs))(i := c # (s(i := cs)) i) = s" using Cons by (auto simp: fun_eq_iff)
      show ?thesis by (rule scalar_put[where s="s(i := cs)" and i=i and a=c, OF cap, unfolded eq])
    qed
    have rest: "derives n (window i m (\<lambda>xs. Store i c ;; k (c # xs))) (s(i := cs)) out t"
      by (rule Suc.IH[where s="s(i := cs)", OF less_imp_le[OF cap]])
         (use derives_seq0[OF push Suc.prems(2)] in \<open>simp only: Cons take_Suc_Cons fun_upd_same\<close>)
    show ?thesis by (simp only: window.simps, rule derives.inspect)
      (use derives_seq0[OF pop rest] in \<open>simp only: peek_def Cons option.simps list.case\<close>)
  qed
qed

fun discard :: "'i \<Rightarrow> nat \<Rightarrow> ('i,'a,scalar) phrase" where
  "discard i 0 = Silent"
| "discard i (Suc n) = (Discard i ;; discard i n)"

lemma discard_derives:
  "s i = xs @ ys \<Longrightarrow> derives n (discard i (length xs)) s [] (s(i := ys))"
proof (induction xs arbitrary: s)
  case Nil
  then have "s(i := ys) = s" by (auto simp: fun_eq_iff)
  then show ?case by (simp only: list.size discard.simps derives.skip)
next
  case (Cons c cs)
  have toss: "derives n (Discard i) s [] (s(i := cs @ ys))" by (rule scalar_toss[where a=c]) (simp add: Cons.prems)
  have rest: "derives n (discard i (length cs)) (s(i := cs @ ys)) [] (s(i := ys))"
    using Cons.IH[of "s(i := cs @ ys)"] by (simp only: fun_upd_same fun_upd_upd)
  show ?case by (simp only: length_Cons discard.simps derives_seq0[OF toss rest])
qed

lemma discard_take:
  assumes "k \<le> length (s i)"
  shows "derives n (discard i k) s [] (s(i := drop k (s i)))"
  using discard_derives[where s=s and i=i and xs="take k (s i)" and ys="drop k (s i)" and n=n]
    assms by simp

end
