theory Tape_Sweeps
  imports Tape_Layout
begin

section \<open>Counting local steps\<close>

text \<open>@{text "stepsL d k s t"} holds when exactly @{text k} local steps lead from
  @{text s} to @{text t}; @{text "withinL d k s t"} allows any number up to @{text k}.\<close>

inductive stepsL :: "('q,'a,'b) transition \<Rightarrow> nat \<Rightarrow> ('q,'a,'b) configuration \<Rightarrow>
    ('q,'a,'b) configuration \<Rightarrow> bool"
  for d where
  refl: "stepsL d 0 s s"
| extend: "stepsL d k s u \<Longrightarrow> stepL d u = Some v \<Longrightarrow> stepsL d (Suc k) s v"

definition withinL :: "('q,'a,'b) transition \<Rightarrow> nat \<Rightarrow> ('q,'a,'b) configuration \<Rightarrow>
    ('q,'a,'b) configuration \<Rightarrow> bool" where
  "withinL d k s t \<longleftrightarrow> (\<exists>m\<le>k. stepsL d m s t)"

lemma stepsL_reachL: "stepsL d k s t \<Longrightarrow> reachL d s t"
  by (induction rule: stepsL.induct) (auto intro: reachL.intros)

lemma stepsL_eq: "stepsL d k s t \<Longrightarrow> k = l \<Longrightarrow> stepsL d l s t"
  by blast

lemma stepsL_join:
  assumes "stepsL d k a b" "stepsL d l b c"
  shows "stepsL d (k + l) a c"
  using assms(2,1) by (induction rule: stepsL.induct) (auto intro: stepsL.extend)

lemma stepsL_one: "stepL d a = Some b \<Longrightarrow> stepsL d (Suc 0) a b"
  by (rule stepsL.extend[OF stepsL.refl])

lemma stepsL_then: "stepL d a = Some b \<Longrightarrow> stepsL d k b c \<Longrightarrow> stepsL d (Suc k) a c"
  using stepsL_join[OF stepsL_one] by fastforce

lemma withinL_exact: "stepsL d k s t \<Longrightarrow> withinL d k s t"
  unfolding withinL_def by blast

lemma withinL_reachL: "withinL d k s t \<Longrightarrow> reachL d s t"
  unfolding withinL_def by (blast intro: stepsL_reachL)

lemma withinL_trans: "withinL d k a b \<Longrightarrow> withinL d l b c \<Longrightarrow> withinL d (k + l) a c"
  unfolding withinL_def by (blast dest: stepsL_join add_le_mono)

lemma withinL_mono: "withinL d k a b \<Longrightarrow> k \<le> l \<Longrightarrow> withinL d l a b"
  unfolding withinL_def by (blast intro: order_trans)

lemma withinL_one: "stepL d a = Some b \<Longrightarrow> withinL d 1 a b"
  unfolding withinL_def by (rule exI[of _ "Suc 0"], rule conjI, simp, rule stepsL_one)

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
  shows "stepsL (sweep p) k (at_front n (Pushing q i (Some x)) s out)
    (Conf (Pushing q i (row t k i)) (behind k t) (ahead k n s) out)"
  using lim
proof (induction k)
  case 0
  have "row t 0 i = Some x" by (simp add: push row_def)
  then show ?case by (simp add: ahead_zero stepsL.refl)
next
  case (Suc k)
  have lt: "k < n" using Suc.prems by simp
  show ?case by (rule stepsL.extend[OF Suc.IH[OF less_imp_le[OF lt]]])
    (simp add: ahead_cons[OF lt] behind_suc push_row[OF push])
qed

lemma seek_right_prefix:
  "k \<le> n \<Longrightarrow> stepsL (sweep p) k (at_front n (Seeking q i) s out)
    (Conf (Seeking q i) (behind k s) (ahead k n s) out)"
proof (induction k)
  case 0
  show ?case by (simp add: ahead_zero stepsL.refl)
next
  case (Suc k)
  have lt: "k < n" using Suc.prems by simp
  show ?case by (rule stepsL.extend[OF Suc.IH[OF less_imp_le[OF lt]]])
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
  "stepsL (sweep p) (Suc k) (returning (Reset q) k s rest out)
     (Conf (Ready q) [LeftEnd] (cols k s @ rest) out)" if "rest \<noteq> []"
  using that
proof (induction k arbitrary: rest)
  case 0
  then show ?case by (intro stepsL_one) (simp add: cols_def)
next
  case (Suc k)
  have step: "stepL (sweep p) (returning (Reset q) (Suc k) s rest out) =
      Some (returning (Reset q) k s (Column (row s k) # rest) out)"
    by (cases k) (simp_all add: behind_suc)
  show ?case by (rule stepsL_then[OF step])
    (use Suc.IH[of "Column (row s k) # rest"] in \<open>simp add: cols_def\<close>)
qed

lemma push_sweep:
  assumes safe: "length (s i) < n" and push: "t = s(i := x # s i)"
  shows "stepsL (sweep p) (2 * n + 2) (at_front n (Pushing q i (Some x)) s out)
    (at_front n (Ready q) t out)"
proof -
  have no_overflow: "row t n i = None" using safe by (simp add: row_def push)
  have forward: "stepsL (sweep p) n (at_front n (Pushing q i (Some x)) s out)
    (Conf (Pushing q i None) (behind n t) [RightEnd] out)"
    using shift_right_prefix[where n=n and k=n and p=p and q=q and out=out, OF push order_refl]
    by (simp only: no_overflow ahead_end)
  have turn: "stepL (sweep p) (Conf (Pushing q i None) (behind n t) [RightEnd] out) =
      Some (returning (Reset q) n t [RightEnd] out)"
    by (cases n) (simp_all add: behind_suc)
  have ret: "stepsL (sweep p) (Suc (Suc n)) (Conf (Pushing q i None) (behind n t) [RightEnd] out)
      (at_front n (Ready q) t out)"
    by (rule stepsL_then[OF turn reset_left]) simp
  show ?thesis by (rule stepsL_eq[OF stepsL_join[OF forward ret]]) arith
qed

lemma pull_left:
  assumes pop: "t = s(i := xs)" "s i = x # xs"
      and lim: "k \<le> n"
  shows "stepsL (sweep p) (Suc k) (returning (Pulling q i (row s k i)) k s (ahead k n t) out)
    (at_front n (Ready q) t out)"
  using lim
proof (induction k)
  case 0
  show ?case by (rule stepsL_one) (simp add: ahead_zero)
next
  case (Suc k)
  have lt: "k < n" using Suc.prems by simp
  show ?case by (rule stepsL_then[OF _ Suc.IH[OF less_imp_le[OF lt]]])
    (simp add: behind_suc ahead_cons[OF lt] pop_row[OF pop] behind_split)
qed

lemma pop_sweep:
  assumes safe: "length (s i) \<le> n" and pop: "s i = x # xs"
  shows "stepsL (sweep p) (2 * n + 2) (at_front n (Seeking q i) s out)
    (at_front n (Ready q) (s(i := xs)) out)"
proof -
  have empty: "row s n i = None" using safe by (simp add: row_def)
  have forward: "stepsL (sweep p) n (at_front n (Seeking q i) s out)
    (Conf (Seeking q i) (behind n s) [RightEnd] out)"
    using seek_right_prefix[where n=n and k=n and p=p and q=q and i=i and s=s and out=out, OF order_refl]
    by simp
  have turn: "stepL (sweep p) (Conf (Seeking q i) (behind n s) [RightEnd] out) =
      Some (returning (Pulling q i None) n s [RightEnd] out)"
    by (cases n) (simp_all add: behind_suc)
  have ret: "stepsL (sweep p) (Suc (Suc n)) (Conf (Seeking q i) (behind n s) [RightEnd] out)
      (at_front n (Ready q) (s(i := xs)) out)"
    by (rule stepsL_then[OF turn],
        rule pull_left[where n=n and k=n and s=s and i=i and xs=xs, OF HOL.refl pop order_refl,
          unfolded empty ahead_end])
  show ?thesis by (rule stepsL_eq[OF stepsL_join[OF forward ret]]) arith
qed

section \<open>Timed front actions\<close>

text \<open>Each action of a program, performed at the front of the tape, costs at most
  @{text "2*n+3"} local steps and leaves the head at the front again.\<close>

lemma timed_jump:
  assumes "0 < n" "p q (peek s) = Jump r"
  shows "withinL (sweep p) (2*n+3) (at_front n (Ready q) s out) (at_front n (Ready r) s out)"
proof -
  have "stepL (sweep p) (at_front n (Ready q) s out) = Some (at_front n (Ready r) s out)"
    by (simp add: front_cons[OF assms(1)] assms(2))
  then show ?thesis by (rule withinL_mono[OF withinL_one]) simp
qed

lemma timed_emit:
  assumes "0 < n" "p q (peek s) = Emit r c"
  shows "withinL (sweep p) (2*n+3) (at_front n (Ready q) s out) (at_front n (Ready r) s (c # out))"
proof -
  have "stepL (sweep p) (at_front n (Ready q) s out) = Some (at_front n (Ready r) s (c # out))"
    by (simp add: front_cons[OF assms(1)] assms(2))
  then show ?thesis by (rule withinL_mono[OF withinL_one]) simp
qed

lemma timed_finish:
  assumes "0 < n" "p q (peek s) = Finish"
  shows "withinL (sweep p) (2*n+3) (at_front n (Ready q) s out) (at_front n Accept s out)"
proof -
  have "stepL (sweep p) (at_front n (Ready q) s out) = Some (at_front n Accept s out)"
    by (simp add: front_cons[OF assms(1)] assms(2))
  then show ?thesis by (rule withinL_mono[OF withinL_one]) simp
qed

lemma timed_push:
  assumes "0 < n" "p q (peek s) = Push r i x" "length (s i) < n"
  shows "withinL (sweep p) (2*n+3) (at_front n (Ready q) s out)
    (at_front n (Ready r) (s(i := x # s i)) out)"
proof -
  have first: "stepL (sweep p) (at_front n (Ready q) s out) =
     Some (at_front n (Pushing r i (Some x)) s out)"
    by (simp add: front_cons[OF assms(1)] assms(2))
  have "stepsL (sweep p) (Suc (2*n+2)) (at_front n (Ready q) s out)
    (at_front n (Ready r) (s(i := x # s i)) out)"
    by (rule stepsL_then[OF first push_sweep[where s=s and i=i, OF assms(3) HOL.refl]])
  then show ?thesis by (intro withinL_exact) (erule stepsL_eq, simp)
qed

lemma timed_pop:
  assumes "0 < n" "p q (peek s) = Pop r i" "fits n s" "s i = x # xs"
  shows "withinL (sweep p) (2*n+3) (at_front n (Ready q) s out)
    (at_front n (Ready r) (s(i := xs)) out)"
proof -
  have top: "peek s i = Some x" by (simp add: peek_def assms(4))
  have first: "stepL (sweep p) (at_front n (Ready q) s out) =
     Some (at_front n (Seeking r i) s out)"
    by (simp add: front_cons[OF assms(1)] assms(2) top)
  have safe: "length (s i) \<le> n" using assms(3) unfolding fits_def by blast
  have "stepsL (sweep p) (Suc (2*n+2)) (at_front n (Ready q) s out)
    (at_front n (Ready r) (s(i := xs)) out)"
    by (rule stepsL_then[OF first pop_sweep[where s=s and i=i, OF safe assms(4)]])
  then show ?thesis by (intro withinL_exact) (erule stepsL_eq, simp)
qed

section \<open>Executing compiled programs\<close>

theorem sweep_run:
  assumes ex: "executes n p q s ys" and pos: "0 < n" and fit: "fits n s"
  shows "\<exists>t. fits n t \<and> reachL (sweep p) (at_front n (Ready q) s out)
     (at_front n Accept t (rev ys @ out))"
  using ex fit
proof (induction arbitrary: out rule: executes.induct)
  case (finish q s)
  have "reachL (sweep p) (at_front n (Ready q) s out) (at_front n Accept s out)"
    by (rule withinL_reachL[OF timed_finish[where p=p and q=q and s=s, OF pos finish.hyps]])
  with finish.prems show ?case by auto
next
  case (jump q s r ys)
  have steps: "reachL (sweep p) (at_front n (Ready q) s out) (at_front n (Ready r) s out)"
    by (rule withinL_reachL[OF timed_jump[where p=p and q=q and s=s, OF pos jump.hyps(1)]])
  from jump.IH[OF jump.prems, of out] show ?case by (blast intro: reachL_join[OF steps])
next
  case (push q s r i a ys)
  have steps: "reachL (sweep p) (at_front n (Ready q) s out)
      (at_front n (Ready r) (s(i := a # s i)) out)"
    by (rule withinL_reachL[OF timed_push[where p=p and q=q and s=s, OF pos push.hyps(1,2)]])
  from push.IH[OF fits_push[OF push.prems push.hyps(2)], of out]
  show ?case by (blast intro: reachL_join[OF steps])
next
  case (pop q s r i a xs ys)
  have steps: "reachL (sweep p) (at_front n (Ready q) s out)
      (at_front n (Ready r) (s(i := xs)) out)"
    by (rule withinL_reachL[OF timed_pop[where p=p and q=q and s=s, OF pos pop.hyps(1) pop.prems pop.hyps(2)]])
  from pop.IH[OF fits_pop[OF pop.prems pop.hyps(2)], of out]
  show ?case by (blast intro: reachL_join[OF steps])
next
  case (emit q s r c ys)
  have steps: "reachL (sweep p) (at_front n (Ready q) s out) (at_front n (Ready r) s (c # out))"
    by (rule withinL_reachL[OF timed_emit[where p=p and q=q and s=s, OF pos emit.hyps(1)]])
  from emit.IH[OF emit.prems, of "c # out"] show ?case
    by (simp only: rev.simps append_assoc append_Cons append_Nil) (blast intro: reachL_join[OF steps])
qed

corollary sweep_halts:
  assumes "executes n p q s ys" "0 < n" "fits n s"
  shows "\<exists>t. fits n t \<and> reachL (sweep p) (boot n q s) (at_front n Accept t (rev ys))"
proof -
  have first: "reachL (sweep p) (boot n q s) (at_front n (Ready q) s [])"
    by (rule stepsL_reachL[OF stepsL_one]) (simp add: boot_def)
  from sweep_run[OF assms, of "[]"] show ?thesis by (simp only: append_Nil2) (blast intro: reachL_join[OF first])
qed

end
