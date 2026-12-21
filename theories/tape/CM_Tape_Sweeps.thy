theory CM_Tape_Sweeps
  imports CM_Tape_Layout
begin

section \<open>Simulation of the two directional shifts\<close>

abbreviation at_front where
  "at_front n q s out \<equiv> Conf q [LeftEnd] (cols n s @ [RightEnd]) out"

definition behind :: "nat \<Rightarrow> ('i,'a) store \<Rightarrow> ('i,'a) tape_cell list" where
  "behind k s = rev (cols k s) @ [LeftEnd]"

definition ahead :: "nat \<Rightarrow> nat \<Rightarrow> ('i,'a) store \<Rightarrow> ('i,'a) tape_cell list" where
  "ahead k n s = map (\<lambda>j. Column (row s j)) [k..<n] @ [RightEnd]"

lemma behind_zero [simp]: "behind 0 s = [LeftEnd]" by (simp add: behind_def cols_def)
lemma behind_suc: "behind (Suc k) s = Column (row s k) # behind k s"
  by (simp add: behind_def cols_def)
lemma ahead_zero: "ahead 0 n s = cols n s @ [RightEnd]" by (simp add: ahead_def cols_def)
lemma ahead_end [simp]: "ahead n n s = [RightEnd]" by (simp add: ahead_def)
lemma ahead_cons: "k < n \<Longrightarrow> ahead k n s = Column (row s k) # ahead (Suc k) n s"
  by (simp add: ahead_def upt_rec)
lemma ahead_ne [simp]: "ahead k n s \<noteq> []" by (simp add: ahead_def)
lemma front_cons: "0 < n \<Longrightarrow> cols n s @ [RightEnd] = Column (peek s) # ahead 1 n s"
  using ahead_cons[of 0 n s] by (simp add: ahead_zero row_zero)

lemma one_local:
  "stepL d a = Some b \<Longrightarrow> reachL d a b"
  by (rule reachL.extend[OF reachL.refl])

lemma local_then:
  "stepL d a = Some b \<Longrightarrow> reachL d b c \<Longrightarrow> reachL d a c"
  by (rule reachL_join[OF one_local])

lemma push_row:
  assumes "t = s(i := x # s i)"
  shows "(row s k)(i := row t k i) = row t k" "row t (Suc k) i = row s k i"
  unfolding assms by (auto simp: fun_eq_iff row_def)

lemma pop_row:
  assumes "t = s(i := xs)" "s i = x # xs"
  shows "(row s k)(i := row s (Suc k) i) = row t k"
  using assms by (auto simp: fun_eq_iff row_def)

text \<open>At the boundary after k steps the prefix is already updated,
  the suffix is original, and the control holds the next symbol to write.\<close>

lemma shift_right_prefix:
  assumes push: "t = s(i := x # s i)" and lim: "k \<le> n"
  shows "reachL (sweep p) (at_front n (Pushing q i (Some x)) s out)
    (Conf (Pushing q i (row t k i)) (behind k t) (ahead k n s) out)"
  using lim
proof (induction k)
  case 0
  have "row t 0 i = Some x" by (simp add: push row_def)
  then show ?case by (simp add: ahead_zero reachL.refl)
next
  case (Suc k)
  have lt: "k < n" using Suc.prems by simp
  show ?case by (rule reachL.extend[OF Suc.IH[OF less_imp_le[OF lt]]])
    (simp add: ahead_cons[OF lt] behind_suc push_row[OF push])
qed

lemma seek_right_prefix:
  "k \<le> n \<Longrightarrow> reachL (sweep p) (at_front n (Seeking q i) s out)
    (Conf (Seeking q i) (behind k s) (ahead k n s) out)"
proof (induction k)
  case 0
  show ?case by (simp add: ahead_zero reachL.refl)
next
  case (Suc k)
  have lt: "k < n" using Suc.prems by simp
  show ?case by (rule reachL.extend[OF Suc.IH[OF less_imp_le[OF lt]]])
    (simp add: ahead_cons[OF lt] behind_suc)
qed

text \<open>Before moving left across the kth cell, the head is on the
  last symbol of the original prefix, or on the left marker if k is zero.\<close>

abbreviation returning where
  "returning q k s rest out \<equiv> Conf q (tl (behind k s)) (hd (behind k s) # rest) out"

lemma behind_split:
  "(case behind k s of [] \<Rightarrow> None | c # cs \<Rightarrow> Some (Conf q cs (c # rest) out)) =
   Some (returning q k s rest out)"
  by (cases k) (simp_all add: behind_suc)

lemma reset_left:
  "reachL (sweep p) (returning (Reset q) k s rest out)
     (Conf (Ready q) [LeftEnd] (cols k s @ rest) out)" if "rest \<noteq> []"
  using that
proof (induction k arbitrary: rest)
  case 0
  then show ?case by (intro one_local) (simp add: cols_def)
next
  case (Suc k)
  have step: "stepL (sweep p) (returning (Reset q) (Suc k) s rest out) =
      Some (returning (Reset q) k s (Column (row s k) # rest) out)"
    by (cases k) (simp_all add: behind_suc)
  show ?case by (rule local_then[OF step])
    (use Suc.IH[of "Column (row s k) # rest"] in \<open>simp add: cols_def\<close>)
qed

lemma push_sweep:
  assumes safe: "length (s i) < n" and push: "t = s(i := x # s i)"
  shows "reachL (sweep p) (at_front n (Pushing q i (Some x)) s out) (at_front n (Ready q) t out)"
proof -
  have no_overflow: "row t n i = None" using safe by (simp add: row_def push)
  have forward: "reachL (sweep p) (at_front n (Pushing q i (Some x)) s out)
    (Conf (Pushing q i None) (behind n t) [RightEnd] out)"
    using shift_right_prefix[where n=n and k=n and p=p and q=q and out=out, OF push order_refl] by (simp only: no_overflow ahead_end)
  have turn: "stepL (sweep p) (Conf (Pushing q i None) (behind n t) [RightEnd] out) =
      Some (returning (Reset q) n t [RightEnd] out)"
    by (cases n) (simp_all add: behind_suc)
  show ?thesis by (rule reachL_join[OF forward], rule local_then[OF turn], rule reset_left) simp
qed

lemma pull_left:
  assumes pop: "t = s(i := xs)" "s i = x # xs"
      and lim: "k \<le> n"
  shows "reachL (sweep p) (returning (Pulling q i (row s k i)) k s (ahead k n t) out)
    (at_front n (Ready q) t out)"
  using lim
proof (induction k)
  case 0
  show ?case by (rule one_local) (simp add: ahead_zero)
next
  case (Suc k)
  have lt: "k < n" using Suc.prems by simp
  show ?case by (rule local_then[OF _ Suc.IH[OF less_imp_le[OF lt]]])
    (simp add: behind_suc ahead_cons[OF lt] pop_row[OF pop] behind_split)
qed

lemma pop_sweep:
  assumes safe: "length (s i) \<le> n" and pop: "s i = x # xs"
  shows "reachL (sweep p) (at_front n (Seeking q i) s out) (at_front n (Ready q) (s(i := xs)) out)"
proof -
  have empty: "row s n i = None" using safe by (simp add: row_def)
  have forward: "reachL (sweep p) (at_front n (Seeking q i) s out)
    (Conf (Seeking q i) (behind n s) [RightEnd] out)"
    using seek_right_prefix[where n=n and k=n and p=p and q=q and i=i and s=s and out=out, OF order_refl] by simp
  have turn: "stepL (sweep p) (Conf (Seeking q i) (behind n s) [RightEnd] out) =
      Some (returning (Pulling q i None) n s [RightEnd] out)"
    by (cases n) (simp_all add: behind_suc)
  show ?thesis by (rule reachL_join[OF forward], rule local_then[OF turn],
       rule pull_left[where n=n and k=n and s=s and i=i and xs=xs, OF HOL.refl pop order_refl, unfolded empty ahead_end])
qed

section \<open>Executing compiled programs\<close>

theorem sweep_run:
  assumes ex: "executes n p q s ys" and pos: "0 < n" and fit: "fits n s"
  shows "\<exists>t. fits n t \<and> reachL (sweep p) (at_front n (Ready q) s out)
     (at_front n Accept t (rev ys @ out))"
  using ex fit
proof (induction arbitrary: out rule: executes.induct)
  case (finish q s)
  show ?case
    by (intro exI[of _ s] conjI finish.prems one_local)
       (simp add: front_cons[OF pos] finish.hyps)
next
  case (jump q s r ys)
  have first: "stepL (sweep p) (at_front n (Ready q) s out) = Some (at_front n (Ready r) s out)"
    by (simp add: front_cons[OF pos] jump.hyps)
  from jump.IH[OF jump.prems, of out] show ?case by (blast intro: local_then[OF first])
next
  case (push q s r i a ys)
  let ?t = "s(i := a # s i)"
  have first: "stepL (sweep p) (at_front n (Ready q) s out) =
     Some (at_front n (Pushing r i (Some a)) s out)"
    by (simp add: front_cons[OF pos] push.hyps)
  have steps: "reachL (sweep p) (at_front n (Ready q) s out) (at_front n (Ready r) ?t out)"
    by (rule local_then[OF first], rule push_sweep[where s=s and i=i, OF push.hyps(2)]) simp
  from push.IH[OF fits_push[OF push.prems push.hyps(2)], of out]
  show ?case by (blast intro: reachL_join[OF steps])
next
  case (pop q s r i a xs ys)
  have top: "peek s i = Some a" by (simp add: peek_def pop.hyps(2))
  have first: "stepL (sweep p) (at_front n (Ready q) s out) =
     Some (at_front n (Seeking r i) s out)"
    by (simp add: front_cons[OF pos] pop.hyps top)
  have safe: "length (s i) \<le> n" using pop.prems unfolding fits_def by blast
  have steps: "reachL (sweep p) (at_front n (Ready q) s out) (at_front n (Ready r) (s(i := xs)) out)"
    by (rule local_then[OF first], rule pop_sweep[where s=s and i=i, OF safe pop.hyps(2)])
  from pop.IH[OF fits_pop[OF pop.prems pop.hyps(2)], of out]
  show ?case by (blast intro: reachL_join[OF steps])
next
  case (emit q s r c ys)
  have first: "stepL (sweep p) (at_front n (Ready q) s out) = Some (at_front n (Ready r) s (c # out))"
    by (simp add: front_cons[OF pos] emit.hyps)
  from emit.IH[OF emit.prems, of "c # out"] show ?case
    by (simp only: rev.simps append_assoc append_Cons append_Nil) (blast intro: local_then[OF first])
qed

corollary sweep_halts:
  assumes "executes n p q s ys" "0 < n" "fits n s"
  shows "\<exists>t. fits n t \<and> reachL (sweep p) (boot n q s) (at_front n Accept t (rev ys))"
proof -
  have first: "stepL (sweep p) (boot n q s) = Some (at_front n (Ready q) s [])"
    by (simp add: boot_def)
  from sweep_run[OF assms, of "[]"] show ?thesis by (simp only: append_Nil2) (blast intro: local_then[OF first])
qed

end
