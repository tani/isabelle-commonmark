theory Wire_Split
imports Wire_Base
begin

section \<open>Splitting a list at a computed position\<close>

text \<open>The loop stores a unary count, a reversed prefix and the remaining
  suffix. A step moves one existing element and discards a count cell.
  Either an exhausted count or an empty suffix ends the loop.\<close>

abbreviation splitCountL where "splitCountL n \<equiv> listL (\<lambda>_. NilL) (replicate n ())"
abbreviation splitStateL where
 "splitStateL e n ys xs \<equiv> PairL (splitCountL n) (PairL (listL e ys) (listL e xs))"

definition splitStepL where
 "splitStepL =
   (let stop = ForkL UnitL RightL;
        rest = ThenL RightL RightL;
        push = ForkL (ThenL rest LeftL) (ThenL RightL LeftL);
        advance = ForkL (ThenL LeftL RightL) (ForkL push (ThenL rest RightL))
    in TestL LeftL (TestL rest (ForkL (ForkL UnitL UnitL) advance) stop) stop)"

lemma eval_split_stopL:
 assumes cap: "costL (PairL n v) + 4 \<le> k"
 shows "evalL k (ForkL UnitL RightL) (PairL n v) (doneL v)"
 by (rule evalL.fork[OF evalL.unit evalL.right]) ((use cap in \<open>simp; arith\<close>)+)

lemma eval_split_moreL:
 assumes cap: "costL (splitStateL e (Suc n) ys (x # xs)) + 4 \<le> k"
 shows "evalL k splitStepL (splitStateL e (Suc n) ys (x # xs))
                             (moreL (splitStateL e n (x # ys) xs))"
proof -
 let ?s = "PairL (doneL (splitCountL n)) (PairL (listL e ys) (PairL (e x) (listL e xs)))"
 have ready: "costL ?s \<le> k" using cap by simp
 have left: "evalL k LeftL ?s (doneL (splitCountL n))" by (rule evalL.left[OF ready])
 have right: "evalL k RightL ?s (PairL (listL e ys) (PairL (e x) (listL e xs)))"
   by (rule evalL.right[OF ready])
 have rest: "evalL k (ThenL RightL RightL) ?s (PairL (e x) (listL e xs))"
   by (rule evalL.seq[OF right evalL.right]) (use ready in simp)
 have push: "evalL k (ForkL (ThenL (ThenL RightL RightL) LeftL) (ThenL RightL LeftL))
               ?s (PairL (e x) (listL e ys))"
   by (rule evalL.fork[OF evalL.seq[OF rest evalL.left] evalL.seq[OF right evalL.left]])
      ((use ready in \<open>simp; arith\<close>)+)
 show ?thesis
   unfolding splitStepL_def Let_def
   apply (simp only: listL.simps replicate_Suc)
   apply (rule evalL.yes[OF left evalL.yes[OF rest]])
   apply (rule evalL.fork[OF evalL.fork[OF evalL.unit[OF ready] evalL.unit[OF ready]]
              evalL.fork[OF evalL.seq[OF left evalL.right]
              evalL.fork[OF push evalL.seq[OF rest evalL.right]]]])
   by ((use cap in \<open>simp; arith\<close>)+)
qed

lemma eval_split_loopL:
 assumes cap: "costL (splitStateL e n ys xs) + 4 \<le> k"
 shows "evalL k (LoopL splitStepL) (splitStateL e n ys xs)
             (PairL (listL e (rev (take n xs) @ ys)) (listL e (drop n xs)))"
 using cap
proof (induction n arbitrary: ys xs)
 case 0
 have end0: "evalL k splitStepL (splitStateL e 0 ys xs)
          (doneL (PairL (listL e ys) (listL e xs)))"
   unfolding splitStepL_def Let_def
   apply (simp only: listL.simps replicate_0)
   by (rule evalL.no[OF evalL.left eval_split_stopL]) (use 0 in simp_all)
 show ?case using evalL.stop[OF end0] by simp
next
 case (Suc n)
 show ?case
 proof (cases xs)
  case Nil
  have end0: "evalL k splitStepL (splitStateL e (Suc n) ys [])
           (doneL (PairL (listL e ys) (listL e [])))"
    unfolding splitStepL_def Let_def
    apply (simp only: listL.simps replicate_Suc)
    apply (rule evalL.yes[OF evalL.left evalL.no[OF evalL.seq[OF evalL.right evalL.right]
                    eval_split_stopL]])
    by ((use Suc.prems Nil in \<open>simp; arith\<close>)+)
  show ?thesis using evalL.stop[OF end0] by (simp add: Nil)
 next
  case (Cons x vs)
  have h: "costL (splitStateL e (Suc n) ys (x # vs)) + 4 \<le> k"
    using Suc.prems Cons by simp
  have b: "costL (splitStateL e n (x # ys) vs) + 4 \<le> k" using h by (simp; arith)
  show ?thesis using evalL.again[OF eval_split_moreL[OF h] Suc.IH[OF b]] by (simp add: Cons)
 qed
qed

lemma builds_splitL:
 assumes h: "builds P A (\<lambda>s. splitCountL (n s))"
     and v: "builds P A (\<lambda>s. listL e (xs s))"
 shows "builds P A (\<lambda>s. PairL (listL e (take (n s) (xs s))) (listL e (drop (n s) (xs s))))"
proof -
 let ?init = "\<lambda>s. splitStateL e (n s) [] (xs s)"
 have initial: "builds P A ?init" by (rule builds_fork[OF h builds_fork[OF builds_const v]])
 obtain p c where start: "\<And>s. P s \<Longrightarrow> evalL (c * costL (A s)) p (A s) (?init s)"
    using initial by (elim buildsE) blast
 have raw: "builds P A (\<lambda>s. PairL (listL e (rev (take (n s) (xs s)))) (listL e (drop (n s) (xs s))))"
 proof (rule buildsI[where p="ThenL p (LoopL splitStepL)" and c="c+4"])
  fix s assume ps: "P s"
  let ?k = "(c+4)*costL (A s)"
  have cap: "costL (?init s) + 4 \<le> ?k"
    using evalL_cost[OF start[OF ps]] bitsL_positive[of "A s"]
    by (simp add: distrib_right; arith)
  have go: "evalL ?k p (A s) (?init s)"
    by (rule evalL_mono[OF start[OF ps]]) (simp add: distrib_right)
  show "evalL ?k (ThenL p (LoopL splitStepL)) (A s)
          (PairL (listL e (rev (take (n s) (xs s)))) (listL e (drop (n s) (xs s))))"
    using evalL.seq[OF go eval_split_loopL[OF cap]] by simp
 qed
 show ?thesis using builds_fork[OF builds_rev[OF builds_left[OF raw]] builds_right[OF raw]] by simp
qed

lemma C_splitAt [wired]:
 "C A n \<Longrightarrow> C A xs \<Longrightarrow> C A (\<lambda>s. (take (n s) (xs s), drop (n s) (xs s)))"
 unfolding wire_nat_def wire_prod_def wire_list_def fst_conv snd_conv by (rule builds_splitL)

lemma C_take [wired]: "C A n \<Longrightarrow> C A xs \<Longrightarrow> C A (\<lambda>s. take (n s) (xs s))"
 using C_fst[OF C_splitAt] by simp

lemma C_drop [wired]: "C A n \<Longrightarrow> C A xs \<Longrightarrow> C A (\<lambda>s. drop (n s) (xs s))"
 using C_snd[OF C_splitAt] by simp

section \<open>Arithmetic on unary representations\<close>

lemma C_count_repL:
 "C A (\<lambda>s. replicate (n s) ()) \<longleftrightarrow> C A n"
proof -
 have u: "(wire :: unit \<Rightarrow> datumL) = (\<lambda>_. NilL)" by (rule ext) (simp add: wire_unit_def)
 show ?thesis by (simp only: wire_nat_def wire_list_def u)
qed

lemma C_replicate_fixed [wired]:
 assumes n: "C A n"
 shows "C A (\<lambda>s. replicate (n s) x)"
 using C_map[OF C_const[where a=x] C_count_repL[THEN iffD2, OF n]] by simp

lemma C_minus [wired]:
 fixes m n :: "'s \<Rightarrow> nat"
 assumes "C A m" "C A n"
 shows "C A (\<lambda>s. m s - n s)"
 using C_drop[OF assms(2) C_count_repL[THEN iffD2, OF assms(1)]]
 by (simp add: C_count_repL)

lemma C_zero_testL:
 fixes m :: "'s \<Rightarrow> nat"
 assumes h: "C A m"
 shows "C A (\<lambda>s. m s = 0)"
proof (rule builds_test[OF h])
 let ?P = "\<lambda>s. True \<and> wire (m s) \<noteq> NilL"
 show "builds ?P A (\<lambda>s. wire (m s = 0))"
   apply (rule builds_cong[OF builds_const[where P="?P" and A=A and a=NilL], where f=id])
   apply simp
   apply simp
   subgoal for s by (cases "m s") auto
   done
next
 let ?Q = "\<lambda>s. True \<and> wire (m s) = NilL"
 show "builds ?Q A (\<lambda>s. wire (m s = 0))"
   apply (rule builds_cong[OF builds_const[where P="?Q" and A=A and a="doneL NilL"], where f=id])
   apply simp
   apply simp
   subgoal for s by (cases "m s") auto
   done
qed

lemma C_less_eq [wired]:
 fixes m n :: "'s \<Rightarrow> nat"
 assumes "C A m" "C A n"
 shows "C A (\<lambda>s. m s \<le> n s)"
 using C_zero_testL[OF C_minus[OF assms]] by simp

lemma C_less [wired]:
 fixes m n :: "'s \<Rightarrow> nat"
 assumes "C A m" "C A n"
 shows "C A (\<lambda>s. m s < n s)"
 using C_less_eq[OF C_Suc[OF assms(1)] assms(2)] by (simp add: Suc_le_eq)

lemma C_eq_nat [wired]:
 fixes m n :: "'s \<Rightarrow> nat"
 assumes "C A m" "C A n"
 shows "C A (\<lambda>s. m s = n s)"
proof -
 have sum: "C A (\<lambda>s. (m s - n s) + (n s - m s))"
   unfolding wire_nat_def replicate_add
   by (rule builds_append[OF C_minus[OF assms, unfolded wire_nat_def]
                  C_minus[OF assms(2,1), unfolded wire_nat_def]])
 have eq: "\<And>a b::nat. (a - b + (b - a) = 0) = (a = b)" by arith
 show ?thesis using C_zero_testL[OF sum] by (simp only: eq)
qed
end
