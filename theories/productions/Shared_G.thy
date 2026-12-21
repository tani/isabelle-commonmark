theory Shared_G
 imports Attribute_Grammar
begin

section \<open>Comparison of inherited list attributes\<close>

definition compareStepG where
 "compareStepG eq =
    (let yes = literalG (doneL (wire True)); no = literalG (doneL (wire False));
         heads = ForkL (ThenL LeftL LeftL) (ThenL RightL LeftL);
         tails = ForkL (ThenL LeftL RightL) (ThenL RightL RightL)
     in TestL LeftL
        (TestL RightL (TestL (ThenL heads eq) (ForkL (ForkL UnitL UnitL) tails) no) no)
        (TestL RightL no yes))"

lemma compareListG:
 assumes eq: "\<And>x y. \<parallel>PairL (e x) (e y)\<parallel> + 6 \<le> k \<Longrightarrow>
     k \<turnstile>\<^sub>E cmp : (PairL (e x) (e y)) \<Down> (wire (x=y))"
 and cap: "\<parallel>PairL (listL e xs) (listL e ys)\<parallel> + 6 \<le> k"
 shows "k \<turnstile>\<^sub>E (LoopL (compareStepG cmp)) :
   (PairL (listL e xs) (listL e ys)) \<Down> (wire (xs=ys))"
 using cap
proof (induction xs arbitrary: ys)
 case Nil
 show ?case
   unfolding compareStepG_def Let_def
   apply (cases ys; simp only: listL.simps list.distinct list.inject simp_thms)
   subgoal by (rule evalL.stop[OF evalL.no[OF evalL.left
      evalL.no[OF evalL.right literalG_eval]]]) ((use Nil.prems in \<open>simp; arith\<close>)+)
   subgoal by (rule evalL.stop[OF evalL.no[OF evalL.left
      evalL.yes[OF evalL.right literalG_eval]]]) ((use Nil.prems in \<open>simp; arith\<close>)+)
   done
next
 case (Cons x xs)
 show ?case
 proof (cases ys)
   case Nil
   show ?thesis unfolding Nil compareStepG_def Let_def
     apply (simp only: listL.simps list.distinct simp_thms)
     apply (rule evalL.stop[OF evalL.yes[OF evalL.left evalL.no[OF evalL.right literalG_eval]]])
     by ((use Cons.prems Nil in \<open>simp; arith\<close>)+)
 next
   case (Cons y zs)
   let ?in = "PairL (listL e (x#xs)) (listL e (y#zs))"
   have room: "\<parallel>?in\<parallel> + 6 \<le> k" using Cons.prems Cons by simp
   have heads: "k \<turnstile>\<^sub>E (ThenL (ForkL (ThenL LeftL LeftL) (ThenL RightL LeftL)) cmp) :
       ?in \<Down> (wire (x=y))"
     apply (simp only: listL.simps)
     apply (rule evalL.seq[OF evalL.fork[OF evalL.seq[OF evalL.left evalL.left]
            evalL.seq[OF evalL.right evalL.left]] eq])
     by ((use room in \<open>simp; arith\<close>)+)
   show ?thesis
   proof (cases "x=y")
     case False
     have no: "wire (x=y) = NilL" using False by simp
     show ?thesis unfolding Cons compareStepG_def Let_def
       apply (simp only: listL.simps list.inject False simp_thms)
       apply (rule evalL.stop[OF evalL.yes[OF evalL.left evalL.yes[OF evalL.right
          evalL.no[OF heads[unfolded no listL.simps] literalG_eval]]]])
       by ((use room in \<open>simp; arith\<close>)+)
   next
     case True
     have yes: "wire (x=y) = doneL NilL" using True by simp
     have tail: "\<parallel>PairL (listL e xs) (listL e zs)\<parallel> + 6 \<le> k" using room by (simp; arith)
     show ?thesis unfolding Cons compareStepG_def Let_def
       apply (simp only: listL.simps list.inject True simp_thms)
       apply (rule evalL.again[OF evalL.yes[OF evalL.left evalL.yes[OF evalL.right
         evalL.yes[OF heads[unfolded yes listL.simps, simplified True]
          evalL.fork[OF evalL.fork[OF evalL.unit evalL.unit]
          evalL.fork[OF evalL.seq[OF evalL.left evalL.right]
              evalL.seq[OF evalL.right evalL.right]]]]]]
          Cons.IH[OF tail, unfolded compareStepG_def Let_def]])
       by ((use room True in \<open>simp; arith\<close>)+)
   qed
 qed
qed

section \<open>Ordered lookup on a shared attribute\<close>

definition lookupStepG where
 "lookupStepG cmp fallback =
   (let entry = ThenL RightL LeftL;
        test = ThenL (ForkL LeftL (ThenL entry LeftL)) cmp;
        found = ForkL UnitL (ThenL entry RightL);
        more = ForkL (ForkL UnitL UnitL) (ForkL LeftL (ThenL RightL RightL))
    in TestL RightL (TestL test found more) (literalG (doneL fallback)))"

text \<open>Each miss advances by one entry while retaining the key. A hit
  returns immediately, so later entries never shadow earlier bindings.\<close>
theorem lookupStepG_correct:
 assumes eq: "\<And>x y. \<parallel>PairL (e x) (e y)\<parallel> + 6 \<le> k \<Longrightarrow>
     k \<turnstile>\<^sub>E cmp : (PairL (e x) (e y)) \<Down> (wire (x=y))"
 and cap: "\<parallel>PairL (e key) (listL (\<lambda>(a,b). PairL (e a) (f b)) ds)\<parallel> + 6 \<le> k"
 and default: "\<parallel>doneL (f z)\<parallel> \<le> k"
 shows "k \<turnstile>\<^sub>E (LoopL (lookupStepG cmp (f z))) :
    (PairL (e key) (listL (\<lambda>(a,b). PairL (e a) (f b)) ds)) \<Down>
    (f (case_option z id (map_of ds key)))"
 using cap
proof (induction ds)
 case Nil
 show ?case unfolding lookupStepG_def Let_def
   apply (simp only: listL.simps map_of.simps option.case)
   apply (rule evalL.stop[OF evalL.no[OF evalL.right literalG_eval[OF _ default]]])
   by ((use Nil.prems in \<open>simp; arith\<close>)+)
next
 case (Cons h ds)
 obtain a b where h: "h=(a,b)" by (cases h)
 let ?ds = "listL (\<lambda>(a,b). PairL (e a) (f b)) ds"
 let ?in = "PairL (e key) (PairL (PairL (e a) (f b)) ?ds)"
 have room: "\<parallel>?in\<parallel> + 6 \<le> k" using Cons.prems by (simp add: h)
 have test: "k \<turnstile>\<^sub>E (ThenL (ForkL LeftL (ThenL (ThenL RightL LeftL) LeftL)) cmp) :
       ?in \<Down> (wire (key=a))"
   by (rule evalL.seq[OF evalL.fork[OF evalL.left
           evalL.seq[OF evalL.seq[OF evalL.right evalL.left] evalL.left]] eq])
      ((use room in \<open>simp; arith\<close>)+)
 show ?case
 proof (cases "key=a")
   case True
   have yes: "wire (key=a) = doneL NilL" using True by simp
   have hit: "map_of (h#ds) key = Some b" using True by (simp add: h)
   show ?thesis unfolding hit lookupStepG_def Let_def
     apply (simp only: h listL.simps case_prod_conv option.case id_apply)
     apply (rule evalL.stop[OF evalL.yes[OF evalL.right evalL.yes[OF test[unfolded yes]
          evalL.fork[OF evalL.unit evalL.seq[OF evalL.seq[OF evalL.right evalL.left] evalL.right]]]]])
     by ((use room in \<open>simp; arith\<close>)+)
 next
   case False
   have no: "wire (key=a) = NilL" using False by simp
   have miss: "map_of (h#ds) key = map_of ds key" using False by (simp add: h)
   have rest: "\<parallel>PairL (e key) ?ds\<parallel> + 6 \<le> k" using room by (simp; arith)
   show ?thesis unfolding miss lookupStepG_def Let_def
     apply (simp only: h listL.simps case_prod_conv)
     apply (rule evalL.again[OF evalL.yes[OF evalL.right evalL.no[OF test[unfolded no]
          evalL.fork[OF evalL.fork[OF evalL.unit evalL.unit]
             evalL.fork[OF evalL.left evalL.seq[OF evalL.right evalL.right]]]]]
          Cons.IH[OF rest, unfolded lookupStepG_def Let_def]])
     by ((use room in \<open>simp; arith\<close>)+)
 qed
qed

end
