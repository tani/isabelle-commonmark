theory Attribute_Grammar
imports LBATG.Transition_Table
begin

section \<open>Literal attributes and ordered matching\<close>

primrec literalG where
 "literalG NilL = UnitL"
| "literalG (PairL a b) = ForkL (literalG a) (literalG b)"

lemma literalG_eval:
 "\<parallel>x\<parallel> \<le> k \<Longrightarrow> \<parallel>a\<parallel> \<le> k \<Longrightarrow> k \<turnstile>\<^sub>E (literalG a) : x \<Down> a"
 by (induction a) (auto intro: evalL.unit evalL.fork)

text \<open>A test observes the inherited value without consuming it. Descend
  only after the outer pair test succeeds.\<close>
primrec matchG :: "datumL \<Rightarrow> expL" where
 "matchG NilL = TestL IdL UnitL (ForkL UnitL UnitL)"
| "matchG (PairL a b) = TestL IdL
     (TestL (ThenL LeftL (matchG a)) (ThenL RightL (matchG b)) UnitL) UnitL"

lemma matchG_eval:
 assumes "\<parallel>x\<parallel> \<le> k" "3 \<le> k"
 shows "k \<turnstile>\<^sub>E (matchG a) : x \<Down> (wire (x=a))"
 using assms
proof (induction a arbitrary: x)
 case NilL
 then show ?case by (cases x)
   (auto intro!: evalL.no[OF evalL.id] evalL.yes[OF evalL.id] evalL.fork evalL.unit)
next
 case (PairL a b)
 show ?case
 proof (cases x)
   case NilL
   then show ?thesis using PairL.prems by (auto intro!: evalL.no[OF evalL.id] evalL.unit)
 next
   case (PairL u v)
   then have cap: "\<parallel>x\<parallel> \<le> k" using \<open>\<parallel>x\<parallel> \<le> k\<close> by simp
   have left: "k \<turnstile>\<^sub>E (ThenL LeftL (matchG a)) : x \<Down> (wire (u=a))"
     unfolding PairL by (rule evalL.seq[OF evalL.left PairL.IH(1)])
       (use cap \<open>3 \<le> k\<close> in \<open>simp_all add: PairL\<close>)
   have right: "k \<turnstile>\<^sub>E (ThenL RightL (matchG b)) : x \<Down> (wire (v=b))"
     unfolding PairL by (rule evalL.seq[OF evalL.right PairL.IH(2)])
       (use cap \<open>3 \<le> k\<close> in \<open>simp_all add: PairL\<close>)
   have id: "k \<turnstile>\<^sub>E IdL : x \<Down> (PairL u v)" using evalL.id[OF cap] PairL by simp
   show ?thesis
     apply (subst matchG.simps, rule evalL.yes[OF id])
     apply (cases "u=a")
     subgoal using left right by (simp add: PairL, blast intro: evalL.yes)
     subgoal using left evalL.unit[OF cap] by (simp add: PairL, blast intro: evalL.no)
     done
 qed
qed

fun dispatchG where
 "dispatchG key [] fallback = fallback"
| "dispatchG key ((a,p)#rs) fallback =
    TestL (ThenL key (matchG a)) p (dispatchG key rs fallback)"

lemma dispatchG_eval:
 assumes key: "k \<turnstile>\<^sub>E key : x \<Down> a" and cap: "3 \<le> k"
 and found: "map_of rs a = Some p" and action: "k \<turnstile>\<^sub>E p : x \<Down> y"
 shows "k \<turnstile>\<^sub>E (dispatchG key rs fallback) : x \<Down> y"
 using found
proof (induction rs)
 case Nil then show ?case by simp
next
 case (Cons r rs)
 obtain b q where r: "r=(b,q)" by (cases r)
 have test: "k \<turnstile>\<^sub>E (ThenL key (matchG b)) : x \<Down> (wire (a=b))"
   by (rule evalL.seq[OF key matchG_eval[OF conjunct2[OF evalL_cost[OF key]] cap]])
 show ?case
 proof (cases "a=b")
   case True
   then have "q=p" using Cons.prems by (simp add: r)
   then show ?thesis using test True action by (simp add: r, blast intro: evalL.yes)
 next
   case False
   then have tail: "map_of rs a = Some p" using Cons.prems by (simp add: r)
   show ?thesis using test False Cons.IH[OF tail] by (simp add: r, blast intro: evalL.no)
 qed
qed

section \<open>Finite-state attributed scans\<close>

text \<open>The frame holds a list of unread symbols, a control attribute and
  a reversed output list. Each transition emits at most one symbol.\<close>
type_synonym scanRowG = "datumL \<times> (datumL \<times> datumL option)"

definition scanFrameG where
 "scanFrameG xs q acc = PairL xs (PairL q acc)"

definition scanKeyG where
 "scanKeyG = ForkL (ThenL RightL LeftL) (ThenL LeftL LeftL)"

definition scanActionG where
 "scanActionG r = ForkL (literalG (fst r))
    (case snd r of None \<Rightarrow> ThenL RightL RightL
      | Some a \<Rightarrow> ForkL (literalG a) (ThenL RightL RightL))"

definition scanStepG where
 "scanStepG rows = TestL LeftL
    (ForkL (ForkL UnitL UnitL)
      (ForkL (ThenL LeftL RightL)
        (dispatchG scanKeyG (map (\<lambda>(a,r). (a,scanActionG r)) rows) UnitL)))
    (ForkL UnitL (ThenL RightL RightL))"

definition scanG :: "scanRowG list \<Rightarrow> datumL \<Rightarrow> expL" where
 "scanG rows q = ThenL (ForkL IdL (ForkL (literalG q) UnitL))
    (ThenL (LoopL (scanStepG rows))
      (ThenL (ForkL IdL UnitL) (LoopL (revmap_step IdL))))"

fun pushScanG where
 "pushScanG None acc = acc"
| "pushScanG (Some x) acc = PairL x acc"

lemma scanDispatchG:
 assumes "map_of rs a = Some r"
 shows "map_of (map (\<lambda>(k,v). (k,scanActionG v)) rs) a = Some (scanActionG r)"
 using assms by (induction rs) (auto split: if_splits)

lemma scanMoreG:
 assumes row: "map_of rows (PairL q a) = Some (r,b)"
 and fit: "\<parallel>scanFrameG (PairL a xs) q acc\<parallel> \<le> k"
 and room: "\<parallel>moreL (scanFrameG xs r (pushScanG b acc))\<parallel> \<le> k"
 shows "k \<turnstile>\<^sub>E (scanStepG rows) : (scanFrameG (PairL a xs) q acc) \<Down>
         (moreL (scanFrameG xs r (pushScanG b acc)))"
proof -
 let ?x = "scanFrameG (PairL a xs) q acc"
 have cap: "3 \<le> k" using room by (simp add: scanFrameG_def)
 have key: "k \<turnstile>\<^sub>E scanKeyG : ?x \<Down> (PairL q a)"
   unfolding scanKeyG_def scanFrameG_def
   by (rule evalL.fork[OF evalL.seq[OF evalL.right evalL.left]
        evalL.seq[OF evalL.left evalL.left]]) ((use fit in \<open>simp add: scanFrameG_def; arith\<close>)+)
 have action: "k \<turnstile>\<^sub>E (scanActionG (r,b)) : ?x \<Down> (PairL r (pushScanG b acc))"
   using fit room unfolding scanActionG_def scanFrameG_def
   by (cases b, simp_all only: fst_conv snd_conv option.case pushScanG.simps,
       (intro evalL.fork literalG_eval evalL.seq[OF evalL.right evalL.right];
        simp_all; arith)+)
 have step: "k \<turnstile>\<^sub>E (dispatchG scanKeyG (map (\<lambda>(a,r). (a,scanActionG r)) rows) UnitL) :
             ?x \<Down> (PairL r (pushScanG b acc))"
   by (rule dispatchG_eval[OF key cap scanDispatchG[OF row] action])
 show ?thesis
   unfolding scanStepG_def scanFrameG_def
   apply (rule evalL.yes[OF evalL.left])
   prefer 2
   apply (rule evalL.fork[OF evalL.fork[OF evalL.unit evalL.unit]
         evalL.fork[OF evalL.seq[OF evalL.left evalL.right] step[unfolded scanFrameG_def]]])
   by ((use fit room in \<open>simp add: scanFrameG_def; arith\<close>)+)
qed

lemma scanStopG:
 assumes "\<parallel>scanFrameG NilL q acc\<parallel> \<le> k"
 shows "k \<turnstile>\<^sub>E (scanStepG rows) : (scanFrameG NilL q acc) \<Down> (doneL acc)"
 unfolding scanStepG_def scanFrameG_def
 by (rule evalL.no[OF evalL.left evalL.fork[OF evalL.unit
      evalL.seq[OF evalL.right evalL.right]]]) ((use assms in \<open>simp add: scanFrameG_def; arith\<close>)+)

text \<open>The bound charges one control tree, each input code and at most
  one output code per remaining symbol.\<close>
fun scanWordG where
 "scanWordG d q [] = []"
| "scanWordG d q (a#xs) =
    (case d q a of (r,None) \<Rightarrow> scanWordG d r xs
        | (r,Some b) \<Rightarrow> b # scanWordG d r xs)"

lemma scanLoopG:
 assumes rows: "\<And>q a. a \<in> set xs \<Longrightarrow> map_of rs (PairL (u q) (e a)) =
                  Some (u (fst (d q a)),map_option f (snd (d q a)))"
 and state: "\<And>q. \<parallel>u q\<parallel> \<le> U"
 and out: "\<And>q a b. a \<in> set xs \<Longrightarrow> snd (d q a) = Some b \<Longrightarrow> Suc \<parallel>f b\<parallel> \<le> D"
 and fit: "6 + U + \<parallel>listL e xs\<parallel> + \<parallel>listL f ys\<parallel> + D * length xs \<le> k"
 shows "k \<turnstile>\<^sub>E (LoopL (scanStepG rs)) :
         (scanFrameG (listL e xs) (u q) (listL f ys)) \<Down> (listL f (rev (scanWordG d q xs) @ ys))"
 using rows out fit
proof (induction xs arbitrary: ys q)
 case Nil
 show ?case by (simp only: listL.simps scanWordG.simps rev.simps append.simps,
      rule evalL.stop[OF scanStopG]) (use Nil.prems(3) state[of q] in \<open>simp add: scanFrameG_def\<close>)
next
 case (Cons a xs)
 obtain r b where delta: "d q a = (r,b)" by (cases "d q a")
 let ?ys = "case b of None \<Rightarrow> ys | Some v \<Rightarrow> v#ys"
 have fit: "6 + U + \<parallel>listL e xs\<parallel> + \<parallel>listL f ?ys\<parallel> + D * length xs \<le> k"
 proof (cases b)
   case None then show ?thesis using Cons.prems(3) by (simp; arith)
 next
   case (Some v)
   have "Suc \<parallel>f v\<parallel> \<le> D" by (rule Cons.prems(2)[of a q v]) (simp_all add: delta Some)
   then show ?thesis using Cons.prems(3) Some by (simp; arith)
 qed
 have row: "map_of rs (PairL (u q) (e a)) = Some (u r,map_option f b)"
   using Cons.prems(1)[of a q] by (simp add: delta)
 have push: "pushScanG (map_option f b) (listL f ys) = listL f ?ys" by (cases b) simp_all
 have step: "k \<turnstile>\<^sub>E (scanStepG rs) :
     (scanFrameG (listL e (a#xs)) (u q) (listL f ys)) \<Down>
     (moreL (scanFrameG (listL e xs) (u r) (listL f ?ys)))"
   apply (simp only: listL.simps push[symmetric])
   apply (rule scanMoreG[OF row])
   by ((use Cons.prems(3) state[of q] fit state[of r] in \<open>simp add: scanFrameG_def push; arith\<close>)+)
 have tail: "k \<turnstile>\<^sub>E (LoopL (scanStepG rs)) :
     (scanFrameG (listL e xs) (u r) (listL f ?ys)) \<Down> (listL f (rev (scanWordG d r xs) @ ?ys))"
   by (rule Cons.IH[OF _ _ fit]) (auto intro: Cons.prems(1,2))
 show ?case using evalL.again[OF step tail] by (cases b) (simp_all add: delta)
qed

definition scanWidthG :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
 "scanWidthG U D = 2 * (8 + U + D) + 6"

theorem scanG_correct:
 assumes rows: "\<And>q a. a \<in> set xs \<Longrightarrow> map_of rs (PairL (u q) (e a)) =
                  Some (u (fst (d q a)),map_option f (snd (d q a)))"
 and state: "\<And>q. \<parallel>u q\<parallel> \<le> U"
 and out: "\<And>q a b. a \<in> set xs \<Longrightarrow> snd (d q a) = Some b \<Longrightarrow> Suc \<parallel>f b\<parallel> \<le> D"
 shows "(scanWidthG U D * \<parallel>listL e xs\<parallel>) \<turnstile>\<^sub>E (scanG rs (u q)) :
     (listL e xs) \<Down> (listL f (scanWordG d q xs))"
proof -
 let ?n = "\<parallel>listL e xs\<parallel>"
 let ?m = "(8 + U + D) * ?n"
 let ?k = "scanWidthG U D * ?n"
 let ?ys = "rev (scanWordG d q xs)"
 have pos: "1 \<le> ?n" using listL_length_bound[of xs e] by arith
 have len: "length xs \<le> ?n" using listL_length_bound[of xs e] by arith
 have lim: "6 + U + ?n + \<parallel>listL f []\<parallel> + D * length xs \<le> ?m"
   using mult_le_mono2[OF pos, of U] mult_le_mono2[OF len, of D] pos
   by (simp add: distrib_right; arith)
 have cap: "2 * ?m + 6 \<le> ?k"
   using pos unfolding scanWidthG_def by (simp only: distrib_right mult.assoc; arith)
 have start: "?k \<turnstile>\<^sub>E (ForkL IdL (ForkL (literalG (u q)) UnitL)) :
       (listL e xs) \<Down> (scanFrameG (listL e xs) (u q) NilL)"
   unfolding scanFrameG_def
   by (rule evalL.fork[OF evalL.id evalL.fork[OF literalG_eval evalL.unit]])
      ((use lim cap pos state[of q] in \<open>simp only: bitsL.simps length_append listL.simps list.size; linarith\<close>)+)
 have run: "?m \<turnstile>\<^sub>E (LoopL (scanStepG rs)) :
       (scanFrameG (listL e xs) (u q) NilL) \<Down> (listL f ?ys)"
   using scanLoopG[OF rows state out lim, where q=q] by simp
 have size: "\<parallel>listL f ?ys\<parallel> \<le> ?m" by (rule conjunct2[OF evalL_cost[OF run]])
 have init: "?k \<turnstile>\<^sub>E (ForkL IdL UnitL) : (listL f ?ys) \<Down> (PairL (listL f ?ys) NilL)"
   by (rule evalL.fork[OF evalL.id evalL.unit]) ((use size cap in \<open>simp only: bitsL.simps length_append listL.simps list.size; linarith\<close>)+)
 have rev: "?k \<turnstile>\<^sub>E (LoopL (revmap_step IdL)) :
      (PairL (listL f ?ys) (listL f [])) \<Down> (listL f (rev ?ys @ []))"
   by (rule eval_revmap[where c=1]) (simp add: evalL.id, use size cap in \<open>simp only: listL.simps bitsL.simps list.size Suc_1; linarith\<close>)
 show ?thesis unfolding scanG_def
   by (rule evalL.seq[OF start evalL.seq[OF evalL_mono[OF run] evalL.seq[OF init]]])
      (use cap in linarith, use rev in simp)
qed

section \<open>Lexical combinators\<close>

text \<open>A successful match returns a tagged suffix, including the empty
  suffix. Failure is a leaf. Both alternatives inherit the original tree.\<close>

definition successG where "successG = ForkL UnitL IdL"
definition consumeG where "consumeG = ForkL UnitL RightL"
definition sequenceG where
 "sequenceG p q = ThenL p (TestL IdL (ThenL RightL q) UnitL)"
definition choiceG where "choiceG p q = TestL p p q"

primrec memberG where
 "memberG [] = UnitL"
| "memberG (a#as) = TestL (matchG a) (ForkL UnitL UnitL) (memberG as)"

definition tokenG where
 "tokenG neg chars = TestL IdL
     (TestL (ThenL LeftL (memberG chars))
        (if neg then UnitL else consumeG)
        (if neg then consumeG else UnitL)) UnitL"

primrec prefixG where
 "prefixG [] = successG"
| "prefixG (a#as) = sequenceG (tokenG False [a]) (prefixG as)"

definition seekG where
 "seekG p = LoopL (TestL IdL (TestL p (ForkL UnitL p)
       (ForkL (ForkL UnitL UnitL) RightL)) (ForkL UnitL UnitL))"

text \<open>The left list is a clock. Consuming a tick even after an empty
  match implements the bound on nullable repetitions.\<close>
definition repeatStepG where
 "repeatStepG p =
   TestL LeftL (TestL (ThenL RightL p)
     (ForkL (ForkL UnitL UnitL)
        (ForkL (ThenL LeftL RightL) (ThenL (ThenL RightL p) RightL)))
     (ForkL UnitL RightL)) (ForkL UnitL RightL)"

definition repeatG where
 "repeatG p = ThenL (ForkL IdL IdL) (ThenL (LoopL (repeatStepG p)) successG)"

lemma successG_eval:
 "\<parallel>x\<parallel> + 2 \<le> k \<Longrightarrow> k \<turnstile>\<^sub>E successG : x \<Down> (doneL x)"
 unfolding successG_def by (intro evalL.fork evalL.unit evalL.id) simp_all

lemma memberG_eval:
 assumes "\<parallel>x\<parallel> \<le> k" "3 \<le> k"
 shows "k \<turnstile>\<^sub>E (memberG cs) : x \<Down> (wire (x \<in> set cs))"
proof (induction cs)
 case Nil then show ?case by (simp add: evalL.unit assms)
next
 case (Cons a cs)
 have test: "k \<turnstile>\<^sub>E (matchG a) : x \<Down> (wire (x=a))" by (rule matchG_eval[OF assms])
 show ?case
 proof (cases "x=a")
   case True
   then have ok: "k \<turnstile>\<^sub>E (matchG a) : x \<Down> (doneL NilL)" using test by simp
   show ?thesis by (simp only: memberG.simps, rule evalL.yes[OF ok])
     (simp add: True[symmetric], intro evalL.fork evalL.unit, ((use assms in \<open>simp; arith\<close>)+))
 next
   case False
   then have no: "k \<turnstile>\<^sub>E (matchG a) : x \<Down> NilL" using test by simp
   show ?thesis by (simp only: memberG.simps, rule evalL.no[OF no])
     (simp add: False Cons.IH)
 qed
qed

section \<open>Concatenation of synthesized lists\<close>

text \<open>The outer loop retains the remaining lists and the reversed
accumulator. The inner loop transfers one list to this accumulator.
A transferred cell is deleted from the remaining input, so the sum of
the two encoded lengths never increases.\<close>

text \<open>Advance the traversal that flattens an encoded list of lists.\<close>
definition flatStepL where
 "flatStepL =
   TestL LeftL
    (ForkL (ForkL UnitL UnitL)
      (ForkL (ThenL LeftL RightL)
        (ThenL (ForkL (ThenL LeftL LeftL) RightL) (LoopL (revmap_step IdL)))))
    (ForkL UnitL RightL)"

text \<open>Evaluate the flattening loop while preserving list order. Used in builds_flatL.\<close>
lemma eval_flatL:
 assumes budget: "2 * (\<parallel>listL (listL e) xss\<parallel> + \<parallel>listL e ys\<parallel>) + 5 \<le> k"
 shows "k \<turnstile>\<^sub>E (LoopL flatStepL) : (PairL (listL (listL e) xss) (listL e ys)) \<Down>
         (listL e (rev (concat xss) @ ys))"
 using budget
proof (induction xss arbitrary: ys)
 case Nil
 have cap: "\<parallel>doneL (listL e ys)\<parallel> \<le> k" using Nil.prems by (simp; arith)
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
 have le: "\<parallel>?rev\<parallel> + 1 = \<parallel>?h\<parallel> + \<parallel>?acc\<parallel>"
 proof -
   have eq: "\<parallel>listL e (rev zs)\<parallel> = \<parallel>listL e zs\<parallel>" for zs
   proof (induction zs)
     case Nil then show ?case by simp
   next
     case (Cons z zs)
     show ?case using Cons.IH listL_append_cost[of e "rev zs" "[z]"] by (simp; arith)
   qed
   show ?thesis by (simp only: listL_append_cost eq)
 qed
 have rec: "2 * (\<parallel>?t\<parallel> + \<parallel>?rev\<parallel>) + 5 \<le> k" using le Cons.prems by (simp; arith)
 have cap: "\<parallel>?in\<parallel> \<le> k" using Cons.prems by (simp; arith)
 have read: "k \<turnstile>\<^sub>E LeftL : ?in \<Down> (PairL ?h ?t)" by (rule evalL.left[OF cap])
 have tail: "k \<turnstile>\<^sub>E (ThenL LeftL RightL) : ?in \<Down> ?t"
   by (rule evalL.seq[OF read evalL.right]) (use cap in simp)
 have src: "k \<turnstile>\<^sub>E (ForkL (ThenL LeftL LeftL) RightL) : ?in \<Down> (PairL ?h ?acc)"
   by (rule evalL.fork[OF evalL.seq[OF read evalL.left] evalL.right[OF cap]])
      ((use cap in \<open>simp; arith\<close>)+)
 have transfer: "k \<turnstile>\<^sub>E (LoopL (revmap_step IdL)) : (PairL ?h ?acc) \<Down> ?rev"
   by (rule eval_revmap[where c=1]) (simp add: evalL.id, use Cons.prems in \<open>simp; arith\<close>)
 have step: "k \<turnstile>\<^sub>E flatStepL : ?in \<Down> (moreL (PairL ?t ?rev))"
   unfolding flatStepL_def
   apply (rule evalL.yes[OF read])
   apply (rule evalL.fork[OF evalL.fork[OF evalL.unit[OF cap] evalL.unit[OF cap]]
      evalL.fork[OF tail evalL.seq[OF src transfer]]])
   by ((use rec in \<open>simp; arith\<close>)+)
 show ?case using evalL.again[OF step Cons.IH[OF rec]] by simp
qed

export_code scanG scanWidthG compileTableG checking SML

section \<open>Composing bounded list productions\<close>

definition loopListG where
 "loopListG p = ThenL (ForkL IdL UnitL) (LoopL p)"

definition mapListG where
 "mapListG p = ThenL (loopListG (revmap_step p)) (loopListG (revmap_step IdL))"

definition flattenG where
 "flattenG = ThenL (loopListG flatStepL) (loopListG (revmap_step IdL))"

definition expandG where "expandG p = ThenL (mapListG p) flattenG"

text \<open>Every evaluation uses a common budget. The second stage can
  receive up to c times the original tree size, so its bound scales by c.\<close>
lemma composeEvalG:
 assumes a: "(c * \<parallel>x\<parallel>) \<turnstile>\<^sub>E p : x \<Down> y"
 and b: "(d * \<parallel>y\<parallel>) \<turnstile>\<^sub>E q : y \<Down> z"
 shows "((c+d*c) * \<parallel>x\<parallel>) \<turnstile>\<^sub>E (ThenL p q) : x \<Down> z"
proof -
 have lim: "d * \<parallel>y\<parallel> \<le> d * (c * \<parallel>x\<parallel>)" by (rule mult_le_mono2[OF conjunct2[OF evalL_cost[OF a]]])
 show ?thesis unfolding add_mult_distrib mult.assoc
   by (rule evalL.seq[OF evalL_mono[OF a] evalL_mono[OF b]])
      (simp, rule order_trans[OF lim], simp)
qed

lemma loopListG_eval:
 assumes "\<parallel>x\<parallel> + 2 \<le> k" "k \<turnstile>\<^sub>E (LoopL p) : (PairL x NilL) \<Down> y"
 shows "k \<turnstile>\<^sub>E (loopListG p) : x \<Down> y"
 unfolding loopListG_def
 by (rule evalL.seq[OF evalL.fork[OF evalL.id evalL.unit] assms(2)])
    ((use assms(1) in \<open>simp; arith\<close>)+)

lemma reverseMapG_eval:
 assumes h: "\<And>x. x \<in> set xs \<Longrightarrow> (c * \<parallel>e x\<parallel>) \<turnstile>\<^sub>E p : (e x) \<Down> (f x)"
 shows "((c+7) * \<parallel>listL e xs\<parallel>) \<turnstile>\<^sub>E (loopListG (revmap_step p)) :
          (listL e xs) \<Down> (listL f (rev xs))"
proof -
 let ?k = "(c+7) * \<parallel>listL e xs\<parallel>"
 have pos: "0 < \<parallel>listL e xs\<parallel>" by (rule bitsL_positive)
 have room: "Suc c * \<parallel>listL e xs\<parallel> + \<parallel>listL f []\<parallel> + 5 \<le> ?k"
   using pos by (simp add: distrib_right; arith)
 show ?thesis by (rule loopListG_eval[OF _ eval_revmap[OF h room, simplified]])
    (use pos in \<open>simp add: distrib_right; arith\<close>)
qed

lemma reverseG_eval:
 "(8 * \<parallel>listL e xs\<parallel>) \<turnstile>\<^sub>E (loopListG (revmap_step IdL)) :
          (listL e xs) \<Down> (listL e (rev xs))"
 using reverseMapG_eval[where c=1 and p=IdL and xs=xs and e=e and f=e]
 by (simp add: evalL.id)

lemma flattenG_eval:
 "(81 * \<parallel>listL (listL e) xs\<parallel>) \<turnstile>\<^sub>E flattenG :
     (listL (listL e) xs) \<Down> (listL e (concat xs))"
proof -
 let ?x = "listL (listL e) xs"
 have pos: "0 < \<parallel>?x\<parallel>" by (rule bitsL_positive)
 have cap: "2 * (\<parallel>?x\<parallel> + \<parallel>listL e []\<parallel>) + 5 \<le> 9 * \<parallel>?x\<parallel>" using pos by (simp; arith)
 have rev: "(9 * \<parallel>?x\<parallel>) \<turnstile>\<^sub>E (loopListG flatStepL) : ?x \<Down> (listL e (rev (concat xs)))"
   by (rule loopListG_eval[OF _ eval_flatL[OF cap, simplified]]) (use pos in arith)
 show ?thesis using composeEvalG[OF rev reverseG_eval] by (simp add: flattenG_def)
qed

definition expandWidthG :: "nat \<Rightarrow> nat" where
 "expandWidthG c = 82 * (9 * (c+7))"

theorem expandG_eval:
 assumes h: "\<And>x. x \<in> set xs \<Longrightarrow> (c * \<parallel>e x\<parallel>) \<turnstile>\<^sub>E p : (e x) \<Down> (listL f (g x))"
 shows "(expandWidthG c * \<parallel>listL e xs\<parallel>) \<turnstile>\<^sub>E (expandG p) :
     (listL e xs) \<Down> (listL f (concat (map g xs)))"
proof -
 let ?n = "c+7"
 have m: "((?n+8*?n) * \<parallel>listL e xs\<parallel>) \<turnstile>\<^sub>E (mapListG p) :
         (listL e xs) \<Down> (listL (listL f) (map g xs))"
   using composeEvalG[OF reverseMapG_eval[OF h] reverseG_eval]
   by (simp only: mapListG_def rev_rev_ident listL_map)
 have coeff: "expandWidthG c = (?n+8*?n) + 81*(?n+8*?n)" unfolding expandWidthG_def by arith
 show ?thesis unfolding coeff expandG_def by (rule composeEvalG[OF m flattenG_eval])
qed

end
