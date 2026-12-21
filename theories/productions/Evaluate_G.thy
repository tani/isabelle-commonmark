theory Evaluate_G
 imports Attribute_Grammar
begin

section \<open>A bounded evaluator for closed attribute expressions\<close>

text \<open>Fuel bounds the depth of the derivation, including each iteration.
  The separate index k checks the cost of the trees. An empty option reports
  an incomplete derivation, including a failed shape or resource check.\<close>

fun evaluateE where
 "evaluateE 0 k p x = None"
| "evaluateE (Suc n) k IdL x = (if \<parallel>x\<parallel> \<le> k then Some x else None)"
| "evaluateE (Suc n) k UnitL x = (if \<parallel>x\<parallel> \<le> k then Some NilL else None)"
| "evaluateE (Suc n) k LeftL x = (case x of NilL \<Rightarrow> None
     | PairL a b \<Rightarrow> if \<parallel>x\<parallel> \<le> k then Some a else None)"
| "evaluateE (Suc n) k RightL x = (case x of NilL \<Rightarrow> None
     | PairL a b \<Rightarrow> if \<parallel>x\<parallel> \<le> k then Some b else None)"
| "evaluateE (Suc n) k (ForkL p q) x =
    (case evaluateE n k p x of None \<Rightarrow> None | Some a \<Rightarrow>
      (case evaluateE n k q x of None \<Rightarrow> None | Some b \<Rightarrow>
         if \<parallel>PairL a b\<parallel> \<le> k then Some (PairL a b) else None))"
| "evaluateE (Suc n) k (ThenL p q) x =
    (case evaluateE n k p x of None \<Rightarrow> None | Some a \<Rightarrow> evaluateE n k q a)"
| "evaluateE (Suc n) k (TestL g p q) x =
    (case evaluateE n k g x of None \<Rightarrow> None | Some NilL \<Rightarrow> evaluateE n k q x
       | Some (PairL a b) \<Rightarrow> evaluateE n k p x)"
| "evaluateE (Suc n) k (LoopL p) x =
    (case evaluateE n k p x of Some (PairL tag a) \<Rightarrow>
       (if tag=NilL then Some a else if tag=doneL NilL then evaluateE n k (LoopL p) a
        else None)
     | _ \<Rightarrow> None)"

text \<open>Expose the fuel check before matching the expression so the same
  equation also works with target-language integer representations of nat.\<close>
lemma evaluateE_code [code]:
 "evaluateE m k p x = (if m = 0 then None else
    let n = m - 1 in case p of
   IdL \<Rightarrow> (if \<parallel>x\<parallel> \<le> k then Some x else None)
 |    UnitL \<Rightarrow> (if \<parallel>x\<parallel> \<le> k then Some NilL else None)
 |    LeftL \<Rightarrow> (case x of NilL \<Rightarrow> None
     | PairL a b \<Rightarrow> if \<parallel>x\<parallel> \<le> k then Some a else None)
 |    RightL \<Rightarrow> (case x of NilL \<Rightarrow> None
     | PairL a b \<Rightarrow> if \<parallel>x\<parallel> \<le> k then Some b else None)
 |    (ForkL p q) \<Rightarrow> (case evaluateE n k p x of None \<Rightarrow> None | Some a \<Rightarrow>
      (case evaluateE n k q x of None \<Rightarrow> None | Some b \<Rightarrow>
         if \<parallel>PairL a b\<parallel> \<le> k then Some (PairL a b) else None))
 |    (ThenL p q) \<Rightarrow> (case evaluateE n k p x of None \<Rightarrow> None | Some a \<Rightarrow> evaluateE n k q a)
 |    (TestL g p q) \<Rightarrow> (case evaluateE n k g x of None \<Rightarrow> None | Some NilL \<Rightarrow> evaluateE n k q x
       | Some (PairL a b) \<Rightarrow> evaluateE n k p x)
 |    (LoopL p) \<Rightarrow> (case evaluateE n k p x of Some (PairL tag a) \<Rightarrow>
       (if tag=NilL then Some a else if tag=doneL NilL then evaluateE n k (LoopL p) a
        else None)
     | _ \<Rightarrow> None))"
 by (cases m; cases p; simp add: Let_def)

lemma evaluateE_sound:
 "evaluateE n k p x = Some y \<Longrightarrow> k \<turnstile>\<^sub>E p : x \<Down> y"
proof (induction n arbitrary: p x y)
 case 0 then show ?case by simp
next
 case (Suc n)
 show ?case using Suc.prems
   by (cases p; auto split: option.splits datumL.splits if_splits
       intro: evalL.intros Suc.IH)
qed

text \<open>A successful derivation has a depth beyond which the result is stable.\<close>
definition stableG where
 "stableG P \<longleftrightarrow> (\<exists>m::nat. \<forall>n. m \<le> n \<longrightarrow> P n)"

lemma stable_stepG:
 assumes "stableG P" "stableG Q" "\<And>n. P n \<Longrightarrow> Q n \<Longrightarrow> R (Suc n)"
 shows "stableG R"
proof -
 obtain a b where p: "\<forall>n. a \<le> n \<longrightarrow> P n" and q: "\<forall>n. b \<le> n \<longrightarrow> Q n"
   using assms(1,2) unfolding stableG_def by blast
 show ?thesis unfolding stableG_def
 proof (rule exI[where x="Suc (max a b)"], intro allI impI)
   fix n assume lim: "Suc (max a b) \<le> n"
   show "R n" using lim by (cases n) (auto intro: assms(3) p[rule_format] q[rule_format])
 qed
qed

lemma stable_oneG:
 "stableG P \<Longrightarrow> (\<And>n. P n \<Longrightarrow> R (Suc n)) \<Longrightarrow> stableG R"
 by (rule stable_stepG[where P=P and Q=P]) auto

lemma stable_baseG:
 "(\<And>n. P (Suc n)) \<Longrightarrow> stableG P"
 unfolding stableG_def by (intro exI[where x=1] allI impI, rename_tac n, case_tac n) auto

lemma evaluateE_complete:
 "k \<turnstile>\<^sub>E p : x \<Down> y \<Longrightarrow> stableG (\<lambda>n. evaluateE n k p x = Some y)"
proof (induction rule: evalL.induct)
 case (id x) then show ?case by (intro stable_baseG) simp
next
 case (unit x) then show ?case by (intro stable_baseG) simp
next
 case (left x y) then show ?case by (intro stable_baseG) simp
next
 case (right x y) then show ?case by (intro stable_baseG) simp
next
 case fork show ?case by (rule stable_stepG[OF fork.IH]) (use fork.hyps(3) in simp)
next
 case seq show ?case by (rule stable_stepG[OF seq.IH]) simp
next
 case yes show ?case by (rule stable_stepG[OF yes.IH]) simp
next
 case no show ?case by (rule stable_stepG[OF no.IH]) simp
next
 case stop show ?case by (rule stable_oneG[OF stop.IH]) simp
next
 case again show ?case by (rule stable_stepG[OF again.IH]) simp
qed

fun evaluateH where
 "evaluateH 0 k p x = None"
| "evaluateH (Suc n) k p x = (case evaluateE n k p x of
     None \<Rightarrow> None | Some NilL \<Rightarrow> Some []
   | Some (PairL a r) \<Rightarrow>
       if a = NilL \<or> a = doneL NilL
       then map_option ((#) (a = doneL NilL)) (evaluateH n k p r)
       else None)"

lemma evaluateH_sound:
 "evaluateH n k p x = Some w \<Longrightarrow> k \<turnstile>\<^sub>H p : x \<Down> w"
proof (induction n arbitrary: x w)
 case 0 then show ?case by simp
next
 case (Suc n)
 show ?case using Suc.prems
    by (auto split: option.splits datumL.splits if_splits
        intro: streamW.stop[OF evaluateE_sound] streamW.emit[OF evaluateE_sound Suc.IH]
        simp: wire_bool_def)
qed

lemma evaluateH_complete:
 "k \<turnstile>\<^sub>H p : x \<Down> w \<Longrightarrow> stableG (\<lambda>n. evaluateH n k p x = Some w)"
proof (induction rule: streamW.induct)
 case stop show ?case by (rule stable_oneG[OF evaluateE_complete[OF stop.hyps]]) simp
next
 case (emit s b r bs)
 show ?case by (rule stable_stepG[OF evaluateE_complete[OF emit.hyps(1)] emit.IH])
    (cases b; simp)
qed

primrec evaluateG where
 "evaluateG (PassG p c g) n x = (case evaluateE n (c * \<parallel>x\<parallel>) p x of
     None \<Rightarrow> None | Some y \<Rightarrow> evaluateG g n y)"
| "evaluateG (StreamG p c) n x = evaluateH n (c * \<parallel>x\<parallel>) p x"
| "evaluateG DrainG n x = Some (bitsL x)"

lemma evaluateG_sound:
 "evaluateG g n x = Some w \<Longrightarrow> derivesG g x w"
 by (induction g arbitrary: x)
    (auto split: option.splits intro: derivesG.pass[OF evaluateE_sound]
       derivesG.stream[OF evaluateH_sound] derivesG.drain)

lemma evaluateG_complete:
 "derivesG g x w \<Longrightarrow> stableG (\<lambda>n. evaluateG g n x = Some w)"
proof (induction rule: derivesG.induct)
 case (pass c x p y g w)
 obtain a b where p: "\<forall>n. a \<le> n \<longrightarrow> evaluateE n (c * \<parallel>x\<parallel>) p x = Some y"
   and q: "\<forall>n. b \<le> n \<longrightarrow> evaluateG g n y = Some w"
   using evaluateE_complete[OF pass.hyps(1)] pass.IH unfolding stableG_def by blast
 show ?case unfolding stableG_def
   by (intro exI[where x="max a b"] allI impI) (auto simp: p[rule_format] q[rule_format])
next
 case stream show ?case unfolding evaluateG.simps by (rule evaluateH_complete[OF stream.hyps])
next
 case drain show ?case by (simp add: stableG_def)
qed

theorem evaluateG_iff:
 "derivesG g x w \<longleftrightarrow> (\<exists>n. evaluateG g n x = Some w)"
 using evaluateG_complete[of g x w] evaluateG_sound[of g _ x w] unfolding stableG_def
 by (meson order_refl)

theorem conditionsG_iff:
 "requiresG g R x \<longleftrightarrow> (\<exists>n w. evaluateG g n x = Some w \<and> R w)"
 by (auto simp: requiresG_iff evaluateG_iff)

export_code evaluateG checking SML

end
