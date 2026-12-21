theory Stream_Core
imports Tree_Programs
begin

text \<open>Associate a binary tree representation with each data type so the same program
  judgement can handle different HOL values.\<close>
class coded =
 fixes wire :: "'a \<Rightarrow> datumL"

text \<open>Begin the structural encoding of bool so bounded programs can pass values of this
  type through the common tree interface.\<close>
instantiation bool :: coded
begin

text \<open>Distinguish the two truth values by their structural codes.\<close>
definition wire_bool where "wire (b::bool) = (if b then doneL NilL else NilL)"

text \<open>Register the encoding of bool for type inference when wire is applied to a value of
  this type.\<close>
instance ..
end

lemma bit_wire [simp]: "wire True = doneL NilL" "wire False = NilL"
 by (simp_all add: wire_bool_def)

section \<open>Incremental output from a bounded tree program\<close>

text \<open>A step either returns NilL or pairs a bit with the next state.
Only the current step is charged to the work tape. The length of the
inductively generated trace has no a priori linear bound.\<close>

text \<open>Under the given budget, repeatedly run the same program to emit the
  remaining bits.\<close>

text \<open>Iterate a bounded tree program that returns either a bit and continuation or a
  final leaf.\<close>
inductive streamW ::
  "nat \<Rightarrow> expL \<Rightarrow> datumL \<Rightarrow> bool list \<Rightarrow> bool"
  ("_ \<turnstile>\<^sub>H _ : _ \<Down> _" [51, 51, 51, 51] 50)
  for k p where
  stop:
   "k \<turnstile>\<^sub>E p : s \<Down> NilL \<Longrightarrow>
    k \<turnstile>\<^sub>H p : s \<Down> ([] :: bool list)"
| emit:
   "k \<turnstile>\<^sub>E p : s \<Down> (PairL (wire b) r) \<Longrightarrow>
    k \<turnstile>\<^sub>H p : r \<Down> bs \<Longrightarrow>
    k \<turnstile>\<^sub>H p : s \<Down> (b#bs)"

text \<open>Test the encoded Boolean before choosing which output instruction to execute.\<close>
abbreviation bitGuardW where "bitGuardW \<equiv> (\<lambda>t::tops. t W = Some True)"

text \<open>Emit the bit of the current pair and expose the continuation underneath.\<close>
definition sendW where
 "sendW = SeqS dropL (SeqS (IfS bitGuardW (DoS (EmitS True)) (DoS (EmitS False)))
             (SeqS (IfS bitGuardW (SeqS dropL dropL) SkipS) dropL))"

text \<open>Verify that sending a bit removes its code and leaves the continuation ready for
  the next iteration. Used in streamW_correct.\<close>
lemma sendW_correct:
 assumes fit: "\<parallel>PairL (wire b) r\<parallel> \<le> k"
 shows "k \<turnstile>\<^sub>S sendW : (bank (bitsL (PairL (wire b) r))) \<midarrow> [b] \<rightarrow> (bank (bitsL r))"
proof -
 let ?xs = "bitsL r"
 let ?ys = "bitsL (wire b) @ ?xs"
 have a: "k \<turnstile>\<^sub>A dropL : (True#?ys) \<Down> ?ys" by (rule popL) (use fit in simp)
 have e: "k \<turnstile>\<^sub>S (IfS bitGuardW (DoS (EmitS True)) (DoS (EmitS False))) :
             (bank ?ys) \<midarrow> [b] \<rightarrow> (bank ?ys)"
 proof -
  obtain tail where t: "?ys = b # tail" by (cases b) auto
  show ?thesis unfolding t by (rule emitS_top) (use execS_fits[OF a] in \<open>simp add: t\<close>)
 qed
 have d: "k \<turnstile>\<^sub>A (SeqS (IfS bitGuardW (SeqS dropL dropL) SkipS) dropL) : ?ys \<Down> ?xs"
 proof (cases b)
  case True
  have bound: "Suc (Suc (Suc (length ?xs))) \<le> k" using fit True by simp
  have pair: "k \<turnstile>\<^sub>A (SeqS dropL dropL) : (True#False#False#?xs) \<Down> (False#?xs)"
    by (rule seqL[OF popL popL]) (use bound in simp_all)
  show ?thesis apply (simp only: True bit_wire bitsL.simps append_Cons append_Nil)
    by (rule seqL[OF execS.yes[OF _ pair] popL]) (use bound in \<open>simp_all add: topsS_def bank_def\<close>)
 next
  case False
  have bound: "Suc (length ?xs) \<le> k" using fit False by simp
  show ?thesis apply (simp only: False bit_wire bitsL.simps append_Cons append_Nil)
    by (rule seqL[OF execS.no[OF _ execS.skip] popL])
       (use bound in \<open>simp_all add: topsS_def bank_def fitsS_def\<close>)
 qed
 show ?thesis using execS.seq[OF a execS.seq[OF e d]] by (simp add: sendW_def)
qed

text \<open>Compile the bounded step and send loop into one stack program.\<close>
definition streamCodeW where
 "streamCodeW p = SeqS (compileL p) (WhileS bitGuardW (SeqS sendW (compileL p)))"

text \<open>Implement the bounded stream judgement by compiling the step and iterating the send
  program. Used in stream_outputW.\<close>
lemma streamW_correct:
 assumes "k \<turnstile>\<^sub>H p : s \<Down> bs" "widthL p * k \<le> l"
 shows "\<exists>m. l \<turnstile>\<^sub>S (compileL p) : (bank (bitsL s)) \<midarrow> [] \<rightarrow> m \<and>
             l \<turnstile>\<^sub>S (WhileS bitGuardW (SeqS sendW (compileL p))) : m \<midarrow> bs \<rightarrow> (bank [False])"
 using assms(1)
proof (induction rule: streamW.induct)
 case (stop s)
 have a: "l \<turnstile>\<^sub>A (compileL p) : (bitsL s) \<Down> [False]"
   using compileL_correct[OF stop.hyps, where w="[]" and l=l] assms(2) by simp
 show ?case
   by (rule exI[where x="bank [False]"], rule conjI[OF a], rule execS.stop, simp add: topsS_def bank_def)
      (use execS_fits[OF a] in simp)
next
 case (emit s b r bs)
 let ?ys = "bitsL (PairL (wire b) r)"
 let ?loop = "WhileS bitGuardW (SeqS sendW (compileL p))"
 have a: "l \<turnstile>\<^sub>A (compileL p) : (bitsL s) \<Down> ?ys"
   using compileL_correct[OF emit.hyps(1), where w="[]" and l=l] assms(2) by simp
 have e: "l \<turnstile>\<^sub>S sendW : (bank ?ys) \<midarrow> [b] \<rightarrow> (bank (bitsL r))"
   by (rule sendW_correct) (use execS_fits[OF a] in simp)
 obtain m where f: "l \<turnstile>\<^sub>S (compileL p) : (bank (bitsL r)) \<midarrow> [] \<rightarrow> m"
   and g: "l \<turnstile>\<^sub>S ?loop : m \<midarrow> bs \<rightarrow> (bank [False])"
   using emit.IH by blast
 have test: "bitGuardW (topsS (bank ?ys))" by (simp add: topsS_def bank_def)
 have "l \<turnstile>\<^sub>S ?loop : (bank ?ys) \<midarrow> (b#bs) \<rightarrow> (bank [False])"
   using execS.loop[OF test execS.seq[OF e f] g] by simp
 then show ?case using a by blast
qed

text \<open>Use the stack implementation of streaming output as the final stage of a bounded
  computation. Used in compileG_correct.\<close>
lemma stream_outputW:
 assumes "k \<turnstile>\<^sub>H p : s \<Down> bs" "widthL p * k \<le> l"
 shows "l \<turnstile>\<^sub>S (SeqS (streamCodeW p) dropL) : (bank (bitsL s)) \<midarrow> bs \<rightarrow> (bank [])"
proof -
 obtain m where a: "l \<turnstile>\<^sub>S (compileL p) : (bank (bitsL s)) \<midarrow> [] \<rightarrow> m"
    and b: "l \<turnstile>\<^sub>S (WhileS bitGuardW (SeqS sendW (compileL p))) : m \<midarrow> bs \<rightarrow> (bank [False])"
   using streamW_correct[OF assms] by blast
 have c: "l \<turnstile>\<^sub>A dropL : [False] \<Down> []" by (rule popL) (use execS_fits[OF b] in simp)
 show ?thesis using execS.seq[OF execS.seq[OF a b] c] by (simp add: streamCodeW_def)
qed

end
