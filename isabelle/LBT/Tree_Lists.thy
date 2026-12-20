theory Tree_Lists
imports Tree_Build
begin

section \<open>Linear-space traversal of lists\<close>

text \<open>A single loop transfers the elements of its left list, applying
  the element program as it goes, onto the front of the right list.
  We charge each unprocessed element for its image in advance.\<close>

definition revmap_step where
 "revmap_step p =
    TestL LeftL
      (ForkL (ForkL UnitL UnitL)
         (ForkL (ThenL LeftL RightL)
           (ForkL (ThenL (ThenL LeftL LeftL) p) RightL)))
      (ForkL UnitL RightL)"

lemma eval_revmap:
 assumes h: "\<And>x. x \<in> set xs \<Longrightarrow> evalL (c * costL (e x)) p (e x) (f x)"
 and b: "Suc c * costL (listL e xs) + costL (listL f ys) + 5 \<le> k"
 shows "evalL k (LoopL (revmap_step p)) (PairL (listL e xs) (listL f ys))
        (listL f (rev xs @ ys))"
 using h b
proof (induction xs arbitrary: ys)
 case Nil
 have cap: "costL (doneL (listL f ys)) \<le> k" using Nil.prems(2) by simp
 show ?case
   unfolding revmap_step_def
   apply (simp only: listL.simps rev.simps append.simps)
   by (rule evalL.stop[OF evalL.no[OF evalL.left[OF cap]
       evalL.fork[OF evalL.unit[OF cap] evalL.right[OF cap] cap]]])
next
 case (Cons x xs)
 let ?es = "listL e xs"
 let ?fs = "listL f ys"
 let ?in = "PairL (PairL (e x) ?es) ?fs"
 let ?out = "PairL ?es (PairL (f x) ?fs)"
 have hx: "evalL (c * costL (e x)) p (e x) (f x)"
   by (rule Cons.prems(1)) simp
 have bound: "Suc c * costL ?es + costL (listL f (x#ys)) + 5 \<le> k"
   using Cons.prems(2) evalL_cost[OF hx] by (simp add: distrib_left; arith)
 have inp: "costL ?in \<le> k" and obj: "c * costL (e x) \<le> k"
   by ((use Cons.prems(2) in \<open>simp add: distrib_left; arith\<close>)+)
 have fst: "evalL k LeftL ?in (PairL (e x) ?es)" by (rule evalL.left[OF inp])
 have tail: "evalL k (ThenL LeftL RightL) ?in ?es"
   by (rule evalL.seq[OF fst evalL.right]) (use inp in simp)
 have head: "evalL k (ThenL (ThenL LeftL LeftL) p) ?in (f x)"
   by (rule evalL.seq[OF evalL.seq[OF fst evalL.left] evalL_mono[OF hx obj]])
     (use inp in simp)
 have step: "evalL k (revmap_step p) ?in (moreL ?out)"
   unfolding revmap_step_def
   apply (rule evalL.yes[OF fst])
   apply (rule evalL.fork[OF evalL.fork[OF evalL.unit[OF inp] evalL.unit[OF inp]]
     evalL.fork[OF tail evalL.fork[OF head evalL.right[OF inp]]]])
   by ((use bound in \<open>simp; arith\<close>)+)
 have rec: "evalL k (LoopL (revmap_step p)) ?out (listL f (rev xs @ x#ys))"
   using Cons.IH[OF _ bound] Cons.prems(1) by simp
 show ?case using evalL.again[OF step rec] by simp
qed

lemma builds_revmap:
 assumes xs: "builds P A (\<lambda>s. listL e (xs s))"
 and ys: "builds P A (\<lambda>s. listL f (ys s))"
 and conv: "builds Q e f"
 and valid: "\<And>s x. P s \<Longrightarrow> x \<in> set (xs s) \<Longrightarrow> Q x"
 shows "builds P A (\<lambda>s. listL f (rev (xs s) @ ys s))"
proof -
 obtain p c where act: "\<And>x. Q x \<Longrightarrow> evalL (c * costL (e x)) p (e x) (f x)"
   using conv by (elim buildsE) blast
 obtain q d where init: "\<And>s. P s \<Longrightarrow> evalL (d * costL (A s)) q (A s)
      (PairL (listL e (xs s)) (listL f (ys s)))"
   using builds_fork[OF xs ys] by (elim buildsE) blast
 show ?thesis
 proof (rule buildsI[where p="ThenL q (LoopL (revmap_step p))" and c="(c+6)*d"])
  fix s assume st: "P s"
  let ?es = "listL e (xs s)"
  let ?fs = "listL f (ys s)"
  have cap: "costL (PairL ?es ?fs) \<le> d * costL (A s)"
    using evalL_cost[OF init[OF st]] by simp
  have up: "(c+6) * costL (PairL ?es ?fs) \<le> (c+6)*(d*costL (A s))"
    by (rule mult_le_mono2[OF cap])
  show "evalL ((c+6)*d*costL (A s)) (ThenL q (LoopL (revmap_step p))) (A s)
           (listL f (rev (xs s) @ ys s))"
   unfolding mult.assoc
   apply (rule evalL.seq[OF evalL_mono[OF init[OF st]] eval_revmap[where c=c]])
   subgoal by (simp add: distrib_right)
   subgoal by (rule act) (auto intro: valid[OF st])
   subgoal by (rule order_trans[OF _ up]) (simp add: distrib_left distrib_right; arith)
   done
 qed
qed

lemma builds_rev:
 assumes xs: "builds P A (\<lambda>s. listL e (xs s))"
 shows "builds P A (\<lambda>s. listL e (rev (xs s)))"
 using builds_revmap[OF xs, where ys="\<lambda>_. []" and Q="\<lambda>_. True" and f=e]
 by (simp add: builds_id builds_nil)

lemma builds_append:
 assumes xs: "builds P A (\<lambda>s. listL e (xs s))"
 and ys: "builds P A (\<lambda>s. listL e (ys s))"
 shows "builds P A (\<lambda>s. listL e (xs s @ ys s))"
 using builds_revmap[OF builds_rev[OF xs] ys builds_id, where Q="\<lambda>_. True"] by simp

lemma builds_listL:
 assumes xs: "builds P A (\<lambda>s. listL e (xs s))"
 and conv: "builds Q e f"
 and valid: "\<And>s x. P s \<Longrightarrow> x \<in> set (xs s) \<Longrightarrow> Q x"
 shows "builds P A (\<lambda>s. listL f (xs s))"
 using builds_revmap[OF builds_rev[OF xs] _ conv, where ys="\<lambda>_. []"]
 by (simp add: builds_nil valid)

lemma listL_map:
 "listL f (map h xs) = listL (\<lambda>x. f (h x)) xs"
 by (induction xs) simp_all

lemma builds_map:
 assumes "builds P A (\<lambda>s. listL e (xs s))"
 and "builds Q e (\<lambda>x. f (h x))"
 and "\<And>s x. P s \<Longrightarrow> x \<in> set (xs s) \<Longrightarrow> Q x"
 shows "builds P A (\<lambda>s. listL f (map h (xs s)))"
 unfolding listL_map by (rule builds_listL[OF assms])

lemma listL_append_cost:
 "costL (listL e (xs@ys)) + 1 = costL (listL e xs) + costL (listL e ys)"
 by (induction xs) (simp_all add: add.assoc)

lemma listL_length_bound:
 "Suc (length xs) \<le> costL (listL e xs)"
 by (induction xs; simp; arith)

lemma listL_upper:
 "(\<And>x. x \<in> set xs \<Longrightarrow> costL (e x) \<le> C) \<Longrightarrow> costL (listL e xs) \<le> Suc (Suc C * length xs)"
proof (induction xs)
 case Nil then show ?case by simp
next
 case (Cons x xs)
 have tail: "costL (listL e xs) \<le> Suc (Suc C * length xs)"
   by (rule Cons.IH) (simp add: Cons.prems)
 have head: "costL (e x) \<le> C" by (rule Cons.prems) simp
 show ?case using tail head by (simp; arith)
qed

end
