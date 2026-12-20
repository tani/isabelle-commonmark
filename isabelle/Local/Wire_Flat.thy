theory Wire_Flat
imports Wire_Base
begin

section \<open>Flattening lists and counting cells\<close>

text \<open>The outer loop retains the remaining lists and the reversed
accumulator. The inner loop transfers one list to this accumulator.
A transferred cell is deleted from the remaining input, so the sum of
the two encoded lengths never increases.\<close>

definition flatStepL where
 "flatStepL =
   TestL LeftL
    (ForkL (ForkL UnitL UnitL)
      (ForkL (ThenL LeftL RightL)
        (ThenL (ForkL (ThenL LeftL LeftL) RightL) (LoopL (revmap_step IdL)))))
    (ForkL UnitL RightL)"

lemma eval_flatL:
 assumes budget: "2 * (costL (listL (listL e) xss) + costL (listL e ys)) + 5 \<le> k"
 shows "evalL k (LoopL flatStepL) (PairL (listL (listL e) xss) (listL e ys))
         (listL e (rev (concat xss) @ ys))"
 using budget
proof (induction xss arbitrary: ys)
 case Nil
 have cap: "costL (doneL (listL e ys)) \<le> k" using Nil.prems by (simp; arith)
 show ?case
   unfolding flatStepL_def
   apply (simp only: listL.simps concat.simps rev.simps append.simps)
   by (rule evalL.stop[OF evalL.no[OF evalL.left[OF cap]
       evalL.fork[OF evalL.unit[OF cap] evalL.right[OF cap] cap]]])
next
 case (Cons xs xss)
 let ?h = "listL e xs"
 let ?t = "listL (listL e) xss"
 let ?acc = "listL e ys"
 let ?rev = "listL e (rev xs @ ys)"
 let ?in = "PairL (PairL ?h ?t) ?acc"
 have le: "costL ?rev + 1 = costL ?h + costL ?acc"
 proof -
   have eq: "costL (listL e (rev zs)) = costL (listL e zs)" for zs
   proof (induction zs)
     case Nil then show ?case by simp
   next
     case (Cons z zs)
     show ?case using Cons.IH listL_append_cost[of e "rev zs" "[z]"] by (simp; arith)
   qed
   show ?thesis by (simp only: listL_append_cost eq)
 qed
 have rec: "2 * (costL ?t + costL ?rev) + 5 \<le> k" using le Cons.prems by (simp; arith)
 have cap: "costL ?in \<le> k" using Cons.prems by (simp; arith)
 have read: "evalL k LeftL ?in (PairL ?h ?t)" by (rule evalL.left[OF cap])
 have tail: "evalL k (ThenL LeftL RightL) ?in ?t"
   by (rule evalL.seq[OF read evalL.right]) (use cap in simp)
 have src: "evalL k (ForkL (ThenL LeftL LeftL) RightL) ?in (PairL ?h ?acc)"
   by (rule evalL.fork[OF evalL.seq[OF read evalL.left] evalL.right[OF cap]])
      ((use cap in \<open>simp; arith\<close>)+)
 have transfer: "evalL k (LoopL (revmap_step IdL)) (PairL ?h ?acc) ?rev"
   by (rule eval_revmap[where c=1]) (simp add: evalL.id, use Cons.prems in \<open>simp; arith\<close>)
 have step: "evalL k flatStepL ?in (moreL (PairL ?t ?rev))"
   unfolding flatStepL_def
   apply (rule evalL.yes[OF read])
   apply (rule evalL.fork[OF evalL.fork[OF evalL.unit[OF cap] evalL.unit[OF cap]]
      evalL.fork[OF tail evalL.seq[OF src transfer]]])
   by ((use rec in \<open>simp; arith\<close>)+)
 show ?case using evalL.again[OF step Cons.IH[OF rec]] by simp
qed

lemma builds_flatL:
 assumes src: "builds P A (\<lambda>s. listL (listL e) (xss s))"
 shows "builds P A (\<lambda>s. listL e (concat (xss s)))"
proof -
 obtain p c where init: "\<And>s. P s \<Longrightarrow> evalL (c * costL (A s)) p (A s)
      (PairL (listL (listL e) (xss s)) NilL)"
   using builds_fork[OF src builds_nil] by (elim buildsE) blast
 have loop: "builds P A (\<lambda>s. listL e (rev (concat (xss s))))"
 proof (rule buildsI[where p="ThenL p (LoopL flatStepL)" and c="7*c"])
   fix s assume ps: "P s"
   have bound: "2 * (costL (listL (listL e) (xss s)) + costL (listL e [])) + 5 \<le>
                7*c*costL (A s)"
     using evalL_cost[OF init[OF ps]] by (simp add: mult.assoc; arith)
   have up: "c * costL (A s) \<le> 7*c*costL (A s)" by (simp add: mult.assoc)
   show "evalL (7*c*costL (A s)) (ThenL p (LoopL flatStepL)) (A s)
           (listL e (rev (concat (xss s))))"
     using evalL.seq[OF evalL_mono[OF init[OF ps] up] eval_flatL[OF bound, simplified]] by simp
 qed
 show ?thesis using builds_rev[OF loop] by simp
qed

lemma C_concat [wired]:
 "C A f \<Longrightarrow> C A (\<lambda>s. concat (f s))"
 unfolding wire_list_def[abs_def] by (rule builds_flatL)

subsection \<open>Unary arithmetic\<close>

text \<open>Counting replaces each element with a unit. Addition joins two
such lists. Multiplication by a fixed natural is a finite sequence of
additions.\<close>

lemma C_length [wired]:
 assumes xs: "C A f"
 shows "C A (\<lambda>s. length (f s))"
 using C_map[OF C_const[where a="()"] xs]
 by (simp add: map_replicate_const wire_list_def wire_unit_def[abs_def] wire_nat_def)

lemma C_add [wired]:
 fixes n m :: "'s \<Rightarrow> nat"
 shows "C A n \<Longrightarrow> C A m \<Longrightarrow> C A (\<lambda>s. n s + m s)"
 unfolding wire_nat_def replicate_add by (rule builds_append)

lemma C_mult_const [wired]:
 fixes n :: "'s \<Rightarrow> nat"
 assumes num: "C A n"
 shows "C A (\<lambda>s. k * n s)"
proof (induction k)
 case 0 show ?case using C_const[where A=A and a="0::nat"] by simp
next
 case (Suc k) show ?case using C_add[OF num Suc.IH] by simp
qed

lemma C_mult_const_right [wired]:
 fixes n :: "'s \<Rightarrow> nat"
 shows "C A n \<Longrightarrow> C A (\<lambda>s. n s * k)"
 by (subst mult.commute, rule C_mult_const)

end
