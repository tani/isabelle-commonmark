theory LBATG
  imports Stream_Core
begin

section \<open>Tree attributes and streaming productions\<close>

text \<open>A nonterminal inherits a tree and synthesizes a word. The finite
  attribute language expL includes pairing, projections, tests and iteration.
  PassG binds a synthesized tree as the next inherited attribute. StreamG
  tail-recurses on the residual tree, charging every emission to the same
  initial budget. DrainG emits a complete attribute in prefix order.
  Each coefficient is a literal of the grammar.\<close>
datatype grammarG = PassG expL nat grammarG | StreamG expL nat | DrainG

inductive derivesG where
 pass: "(c * \<parallel>x\<parallel>) \<turnstile>\<^sub>E p : x \<Down> y \<Longrightarrow> derivesG g y w \<Longrightarrow>
        derivesG (PassG p c g) x w"
| stream: "(c * \<parallel>x\<parallel>) \<turnstile>\<^sub>H p : x \<Down> w \<Longrightarrow> derivesG (StreamG p c) x w"
| drain: "derivesG DrainG x (bitsL x)"

section \<open>Conditions on inherited attributes\<close>

text \<open>Propagate a predicate on the synthesized word back through each
  production. A blocked or nonterminating evaluation fails the condition.\<close>
primrec requiresG where
 "requiresG (PassG p c g) R x =
    (\<exists>y. (c * \<parallel>x\<parallel>) \<turnstile>\<^sub>E p : x \<Down> y \<and> requiresG g R y)"
| "requiresG (StreamG p c) R x =
    (\<exists>w. (c * \<parallel>x\<parallel>) \<turnstile>\<^sub>H p : x \<Down> w \<and> R w)"
| "requiresG DrainG R x = R (bitsL x)"

inductive_simps drainG_iff: "derivesG DrainG x w"
inductive_simps passG_iff: "derivesG (PassG p c g) x w"
inductive_simps streamG_iff: "derivesG (StreamG p c) x w"

theorem requiresG_iff:
 "requiresG g R x \<longleftrightarrow> (\<exists>w. derivesG g x w \<and> R w)"
 by (induction g arbitrary: x)
    (auto simp: passG_iff streamG_iff drainG_iff)

section \<open>Structural compilation\<close>

primrec compileG where
 "compileG (PassG p c g) = SeqS (compileL p) (compileG g)"
| "compileG (StreamG p c) = SeqS (streamCodeW p) dropL"
| "compileG DrainG = drainS"

primrec widthG where
 "widthG (PassG p c g) = max (widthL p) (widthG g) * c"
| "widthG (StreamG p c) = widthL p * c"
| "widthG DrainG = 1"

text \<open>The two stages reuse the same columns. The intermediate tree fits
  the first budget, hence the maximum suffices even for nested passes.\<close>
theorem compileG_correct:
 assumes "derivesG g x w" "widthG g * \<parallel>x\<parallel> \<le> k"
 shows "k \<turnstile>\<^sub>S (compileG g) : (bank (bitsL x)) \<midarrow> w \<rightarrow> (bank [])"
 using assms
proof (induction rule: derivesG.induct)
 case (pass c x p y g w)
 have room: "max (widthL p) (widthG g) * (c * \<parallel>x\<parallel>) \<le> k"
   using pass.prems by (simp only: widthG.simps mult.assoc)
 have first: "widthL p * (c * \<parallel>x\<parallel>) \<le> k"
   by (rule order_trans[OF mult_le_mono1[OF max.cobounded1] room])
 have rest: "widthG g * \<parallel>y\<parallel> \<le> k"
   by (rule order_trans[OF mult_le_mono[OF max.cobounded2
         conjunct2[OF evalL_cost[OF pass.hyps(1)]]] room])
 have run: "k \<turnstile>\<^sub>A (compileL p) : (bitsL x) \<Down> (bitsL y)"
   using compileL_correct[OF pass.hyps(1), where w="[]" and l=k] first by simp
 show ?case using execS.seq[OF run pass.IH[OF rest]] by simp
next
 case (stream c x p w)
 show ?case unfolding compileG.simps
   by (rule stream_outputW[OF stream.hyps]) (use stream.prems in \<open>simp add: mult.assoc\<close>)
next
 case (drain x)
 then show ?case by (simp add: drainS_exec)
qed

lemma derivesG_unique:
 assumes "derivesG g x u" "derivesG g x v"
 shows "u = v"
proof -
 let ?k = "widthG g * \<parallel>x\<parallel>"
 let ?s = "stackConfig ?k [compileG g] (bank (bitsL x)) []"
 have halt: "\<exists>z. reachL machineS ?s z \<and> stepL machineS z = None \<and> result z = w"
   if "derivesG g x w" for w
   using conjunct2[OF execS_correct[OF compileG_correct[OF that order_refl]]]
   unfolding successfulL_def Let_def by blast
 obtain a where a: "reachL machineS ?s a" "stepL machineS a = None" "result a = u"
   using halt[OF assms(1)] by blast
 obtain b where b: "reachL machineS ?s b" "stepL machineS b = None" "result b = v"
   using halt[OF assms(2)] by blast
 have "b = a" by (rule reachL_from_halt[OF reachL_to_halt[OF a(1,2) b(1)] b(2)])
 then show ?thesis using a b by simp
qed

end
