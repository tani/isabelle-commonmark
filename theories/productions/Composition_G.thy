theory Composition_G
 imports Execute_G
begin

section \<open>Composition over represented attributes\<close>

definition realizesG where
 "realizesG P A g F \<longleftrightarrow> (\<forall>x. P x \<longrightarrow> derivesG g (A x) (F x))"

type_synonym programG = "expL \<times> nat"

definition implementsG where
 "implementsG P A B (r::programG) \<longleftrightarrow>
    (\<forall>x. P x \<longrightarrow> (snd r * \<parallel>A x\<parallel>) \<turnstile>\<^sub>E (fst r) : (A x) \<Down> (B x))"

lemma implementsG_iff:
 "P \<turnstile>\<^sub>L A \<longmapsto> B \<longleftrightarrow> (\<exists>r. implementsG P A B r)"
 unfolding builds_def implementsG_def by (metis fst_conv snd_conv)

definition applyG where
 "applyG r g = PassG (fst r) (snd r) g"

theorem composeG:
 assumes pre: "implementsG P A (\<lambda>x. B (f x)) r"
 and post: "realizesG Q B g F"
 and valid: "\<And>x. P x \<Longrightarrow> Q (f x)"
 shows "realizesG P A (applyG r g) (\<lambda>x. F (f x))"
 unfolding realizesG_def applyG_def
 by (intro allI impI, rule derivesG.pass[OF pre[unfolded implementsG_def, rule_format]])
    (use post valid in \<open>auto simp: realizesG_def\<close>)

section \<open>A stream with an optional continuation\<close>

definition optionalG where
 "optionalG A s = (case s of None \<Rightarrow> NilL | Some x \<Rightarrow> doneL (A x))"

definition resumeG where
 "resumeG p = TestL IdL (ThenL RightL p) UnitL"

lemma stream_monoG:
 "k \<turnstile>\<^sub>H p : s \<Down> bs \<Longrightarrow> k \<le> l \<Longrightarrow> l \<turnstile>\<^sub>H p : s \<Down> bs"
 by (induction rule: streamW.induct) (auto intro: streamW.intros evalL_mono)

theorem streamG:
 assumes step: "\<And>s. (c * \<parallel>A s\<parallel>) \<turnstile>\<^sub>E p : (A s) \<Down>
        (PairL (wire (firstBit s)) (optionalG A (residual s)))"
 and empty: "traceBits None = []"
 and emit: "\<And>s. traceBits (Some s) = firstBit s # traceBits (residual s)"
 and fit: "\<And>s. \<parallel>A s\<parallel> \<le> cap s"
 and stable: "\<And>s r. residual s = Some r \<Longrightarrow> cap r \<le> cap s"
 and room: "\<And>s. state = Some s \<Longrightarrow> cap s \<le> B"
 and out: "traceBits state = bs"
 shows "(2 + B + c*B) \<turnstile>\<^sub>H (resumeG p) : (optionalG A state) \<Down> bs"
 using out room
proof (induction bs arbitrary: state)
 case Nil
 have "state = None" using Nil.prems(1) by (cases state) (auto simp: emit)
 then show ?case unfolding resumeG_def
   by (simp add: optionalG_def, intro streamW.stop evalL.no evalL.id evalL.unit, simp_all)
next
 case (Cons b bs)
 obtain s where s: "state = Some s" using Cons.prems(1) empty by (cases state) auto
 have h: "firstBit s = b" "traceBits (residual s) = bs" using Cons.prems(1) by (simp_all add: s emit)
 have cap: "cap s \<le> B" by (rule Cons.prems(2)[OF s])
 have size: "\<parallel>A s\<parallel> \<le> B" by (rule order_trans[OF fit cap])
 let ?k = "2 + B + c*B"
 have full: "\<parallel>doneL (A s)\<parallel> \<le> ?k" using size by simp
 have one: "?k \<turnstile>\<^sub>E (resumeG p) : (optionalG A state) \<Down>
     (PairL (wire b) (optionalG A (residual s)))"
   unfolding s optionalG_def option.case resumeG_def h(1)[symmetric]
   by (rule evalL.yes[OF evalL.id[OF full] evalL.seq[OF evalL.right[OF full]]],
       rule evalL_mono[OF step[unfolded optionalG_def]],
       rule order_trans[OF mult_le_mono2[OF size]]) simp
 show ?case by (rule streamW.emit[OF one Cons.IH[OF h(2)]])
    (blast intro: order_trans[OF stable cap])
qed

section \<open>Building bounded expressions with their coefficients\<close>

definition atG where
 "atG (r::programG) x y \<longleftrightarrow> (snd r * \<parallel>x\<parallel>) \<turnstile>\<^sub>E (fst r) : x \<Down> y"

definition pairProgramG :: "programG \<Rightarrow> programG \<Rightarrow> programG" where
 "pairProgramG p q = (ForkL (fst p) (fst q), Suc (snd p + snd q))"

definition seqProgramG where
 "seqProgramG p q = (ThenL (fst p) (fst q), snd p + snd q * snd p :: nat)"

definition constProgramG where "constProgramG a = (literalG a, \<parallel>a\<parallel>)"

definition mapProgramG where "mapProgramG p = (mapListG (fst p), 9 * (snd p + 7) :: nat)"

definition appendProgramG where
 "appendProgramG p q = seqProgramG
   (pairProgramG p (pairProgramG q (constProgramG NilL))) (flattenG,81)"

lemma pair_atG:
 assumes a: "atG p x y" and b: "atG q x z"
 shows "atG (pairProgramG p q) x (PairL y z)"
 unfolding atG_def pairProgramG_def fst_conv snd_conv
 apply (rule evalL.fork[OF evalL_mono[OF a[unfolded atG_def]] evalL_mono[OF b[unfolded atG_def]]])
 apply (rule mult_le_mono1, simp, rule mult_le_mono1, simp)
 using evalL_cost[OF a[unfolded atG_def]] evalL_cost[OF b[unfolded atG_def]] bitsL_positive[of x]
 by (simp_all add: add_mult_distrib; arith)

lemma seq_atG:
 "atG p x y \<Longrightarrow> atG q y z \<Longrightarrow> atG (seqProgramG p q) x z"
 unfolding atG_def seqProgramG_def fst_conv snd_conv by (rule composeEvalG)

lemma const_atG: "atG (constProgramG a) x a"
proof -
 have pos: "1 \<le> \<parallel>a\<parallel>" "1 \<le> \<parallel>x\<parallel>" using bitsL_positive[of a] bitsL_positive[of x] by arith+
 show ?thesis unfolding atG_def constProgramG_def fst_conv snd_conv
   by (rule literalG_eval) (use mult_le_mono1[OF pos(1), of "\<parallel>x\<parallel>"]
      mult_le_mono2[OF pos(2), of "\<parallel>a\<parallel>"] in simp_all)
qed

lemma map_widthG: "a + 8*a = 9*(a::nat)" by arith

lemma map_atG:
 assumes h: "\<And>x. x \<in> set xs \<Longrightarrow> atG p (e x) (f x)"
 shows "atG (mapProgramG p) (listL e xs) (listL f xs)"
 using composeEvalG[OF reverseMapG_eval[OF h[unfolded atG_def]] reverseG_eval]
 unfolding atG_def mapProgramG_def mapListG_def fst_conv snd_conv rev_rev_ident
 by (simp only: map_widthG)

lemma append_atG:
 assumes "atG p x (listL f ys)" "atG q x (listL f zs)"
 shows "atG (appendProgramG p q) x (listL f (ys@zs))"
 unfolding appendProgramG_def
 apply (rule seq_atG[OF pair_atG[OF assms(1) pair_atG[OF assms(2) const_atG]]])
 using flattenG_eval[where xs="[ys,zs]" and e=f] by (simp only: atG_def fst_conv snd_conv listL.simps concat.simps append_Nil2)


section \<open>Projected fields and shape tests\<close>

abbreviation leftProgramG :: programG where "leftProgramG \<equiv> (LeftL,1)"
abbreviation rightProgramG :: programG where "rightProgramG \<equiv> (RightL,1)"

lemma left_atG: "atG leftProgramG (PairL x y) x" by (simp add: atG_def evalL.left)
lemma right_atG: "atG rightProgramG (PairL x y) y" by (simp add: atG_def evalL.right)

definition branchProgramG :: "programG \<Rightarrow> programG \<Rightarrow> programG \<Rightarrow> programG" where
 "branchProgramG h p q = (TestL (fst h) (fst p) (fst q), snd h + snd p + snd q)"

lemma branch_yesG:
 assumes test: "atG h x (PairL a b)" and take: "atG p x y"
 shows "atG (branchProgramG h p q) x y"
 unfolding atG_def branchProgramG_def fst_conv snd_conv
 by (rule evalL.yes[OF evalL_mono[OF test[unfolded atG_def]] evalL_mono[OF take[unfolded atG_def]]])
    (simp_all add: add_mult_distrib)

lemma branch_noG:
 assumes test: "atG h x NilL" and take: "atG q x y"
 shows "atG (branchProgramG h p q) x y"
 unfolding atG_def branchProgramG_def fst_conv snd_conv
 by (rule evalL.no[OF evalL_mono[OF test[unfolded atG_def]] evalL_mono[OF take[unfolded atG_def]]])
    (simp_all add: add_mult_distrib)

text \<open>A step returns either a leaf or a pair of an output fragment and
  a fresh state. Compute it once and retain the old output alongside it.\<close>
definition accumulateG where
 "accumulateG step = seqProgramG (pairProgramG (seqProgramG leftProgramG step) rightProgramG)
    (branchProgramG leftProgramG
      (pairProgramG (constProgramG (doneL NilL))
         (pairProgramG (seqProgramG leftProgramG rightProgramG)
            (appendProgramG rightProgramG (seqProgramG leftProgramG leftProgramG))))
      (pairProgramG (constProgramG NilL) rightProgramG))"

lemma accumulate_stopG:
 assumes "atG step x NilL"
 shows "atG (accumulateG step) (PairL x acc) (doneL acc)"
 unfolding accumulateG_def
 by (rule seq_atG[OF pair_atG[OF seq_atG[OF left_atG assms] right_atG]
       branch_noG[OF left_atG pair_atG[OF const_atG right_atG]]])

lemma accumulate_moreG:
 assumes "atG step x (PairL (listL e ys) y)"
 shows "atG (accumulateG step) (PairL x (listL e xs)) (moreL (PairL y (listL e (xs@ys))))"
 unfolding accumulateG_def
 by (rule seq_atG[OF pair_atG[OF seq_atG[OF left_atG assms] right_atG]
       branch_yesG[OF left_atG pair_atG[OF const_atG
        pair_atG[OF seq_atG[OF left_atG right_atG]
          append_atG[OF right_atG seq_atG[OF left_atG left_atG]]]]]])


end
