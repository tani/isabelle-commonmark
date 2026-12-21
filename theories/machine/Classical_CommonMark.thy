theory Classical_CommonMark
imports Block_Program Emphasis_Program
begin

text \<open>Connect the parser program to the local tape machine. The conditional construction
  identifies the two step implementations supplied in the final session.\<close>

section \<open>Emphasis and the last step of an inline scan\<close>

text \<open>Provide the document driver with bounded delimiter resolution on admissible stacks.
  Used in grammar_program_if_ticks.\<close>
theorem builds_resolveRuns:
 "(resolveDomainL t) \<turnstile>\<^sub>L (\<lambda>ps. spansL t (enc_stack ps)) \<longmapsto>
     (\<lambda>ps. spansL t (enc_nodes (resolveRuns ps)))" by (rule builds_reduceL[OF _ builds_redActionL])
    (unfold resolveDomainL_def, rule builds_read_stackL)

section \<open>A uniform bound in source characters\<close>

text \<open>The program, control set and coefficient are fixed before the
source word is supplied. The initial configuration is the marked first
input cell followed by the remaining input bits and blank padding, as in
successfulL_raw. The length of this tape is one plus the stack capacity.\<close>

text \<open>Require one bounded program and one finite control set for all source words in the
  chosen alphabet.\<close>
definition wordMachineL where
 "wordMachineL S B \<equiv> (\<exists>p K Q.
   finite_control Q UNIV UNIV machineS \<and> finite (finite_table Q UNIV machineS) \<and>
   (\<forall>xs. set xs \<subseteq> S \<longrightarrow> successfulL Q p (K * Suc (length xs))
        (sourceBitsL S xs) (B xs)))"

text \<open>Expose the actual stack program and its coefficient for the LBATG
  translation, before existential abstraction in the machine theorem.\<close>
lemma pipeline_runL:
 assumes fin: "finite S"
 and h: "\<And>xs. set xs \<subseteq> S \<Longrightarrow> (c * \<parallel>sourceL S xs\<parallel>) \<turnstile>\<^sub>E p : (sourceL S xs) \<Down> (B xs)"
 and suffix_run: "\<And>xs k. set xs \<subseteq> S \<Longrightarrow> d * \<parallel>B xs\<parallel> \<le> k \<Longrightarrow>
     k \<turnstile>\<^sub>S post : (bank (bitsL (B xs))) \<midarrow> (F xs) \<rightarrow> (bank [])"
 and a: "set xs \<subseteq> S"
 shows "successfulL (stackStates (statesS (SeqS (compileL p) post))) (SeqS (compileL p) post)
    ((widthL p + d) * c * Suc (symbol_widthL S) * Suc (length xs)) (sourceBitsL S xs) (F xs)"
proof -
 let ?q = "SeqS (compileL p) post"
 let ?Q = "stackStates (statesS ?q)"
 let ?K = "(widthL p + d) * c * Suc (symbol_widthL S)"
  let ?k = "?K * Suc (length xs)"
  have lim: "(widthL p + d) * (c * \<parallel>sourceL S xs\<parallel>) \<le> ?k"
   unfolding mult.assoc by (rule mult_le_mono2, rule mult_le_mono2, rule source_lengthL[OF fin a])
  have first: "widthL p * (c * \<parallel>sourceL S xs\<parallel>) \<le> ?k"
    using lim by (simp only: add_mult_distrib; arith)
  have pre: "?k \<turnstile>\<^sub>A (compileL p) : (sourceBitsL S xs) \<Down> (bitsL (B xs))"
   using compileL_correct[OF h[OF a], where w="[]" and l="?k"] first by simp
  have suf: "?k \<turnstile>\<^sub>S post : (bank (bitsL (B xs))) \<midarrow> (F xs) \<rightarrow> (bank [])"
  proof (rule suffix_run[OF a])
   have "d * \<parallel>B xs\<parallel> \<le> d * (c * \<parallel>sourceL S xs\<parallel>)"
     by (rule mult_le_mono2[OF conjunct2[OF evalL_cost[OF h[OF a]]]])
   also have "... \<le> ?k" using lim by (simp only: add_mult_distrib; arith)
   finally show "d * \<parallel>B xs\<parallel> \<le> ?k" .
  qed
  show "successfulL ?Q ?q ?k (sourceBitsL S xs) (F xs)"
    using conjunct2[OF execS_correct[OF execS.seq[OF pre suf]]] by simp
qed

text \<open>Compose a bounded tree computation with an output program that consumes its result.
  This permits a separate streaming implementation of rendering. Used in
  build_word_machine.\<close>
lemma build_pipeline:
 assumes fin: "finite S" and program: "(\<lambda>xs. set xs \<subseteq> S) \<turnstile>\<^sub>L (sourceL S) \<longmapsto> B"
 and suffix_run: "\<And>xs k. set xs \<subseteq> S \<Longrightarrow> d * \<parallel>B xs\<parallel> \<le> k \<Longrightarrow>
     k \<turnstile>\<^sub>S post : (bank (bitsL (B xs))) \<midarrow> (F xs) \<rightarrow> (bank [])"
 shows "wordMachineL S F"
proof -
 obtain p c where h: "\<And>xs. set xs \<subseteq> S \<Longrightarrow> (c * \<parallel>sourceL S xs\<parallel>) \<turnstile>\<^sub>E p : (sourceL S xs) \<Down> (B xs)"
   using program by (elim buildsE) blast
 let ?q = "SeqS (compileL p) post"
 let ?Q = "stackStates (statesS ?q)"
 let ?K = "(widthL p + d) * c * Suc (symbol_widthL S)"
 have table: "finite_control ?Q UNIV UNIV machineS" by (rule stack_finite[OF controlS_finite])
 show ?thesis unfolding wordMachineL_def
 proof (intro exI[where x="?q"] exI[where x="?K"] exI[where x="?Q"]
              conjI table local_table_finite[OF table] allI impI)
  fix xs assume a: "set xs \<subseteq> S"
  show "successfulL ?Q ?q (?K * Suc (length xs)) (sourceBitsL S xs) (F xs)"
    by (rule pipeline_runL[OF fin h suffix_run a])
 qed
qed

text \<open>Specialize the pipeline to a program that writes its completed binary result. Used
  in commonmark_LBT.\<close>
lemma build_word_machine:
 "finite S \<Longrightarrow> (\<lambda>xs. set xs \<subseteq> S) \<turnstile>\<^sub>L (sourceL S) \<longmapsto> B \<Longrightarrow>
    wordMachineL S (\<lambda>xs. bitsL (B xs))"
 by (rule build_pipeline[where d=1 and post=drainS], assumption+, rule drainS_exec, simp)

section \<open>End of the block pass\<close>

text \<open>Supply the end-of-block handover required by the global driver. Used in
  grammar_program_if_ticks.\<close>
theorem builds_handover:
 "(\<lambda>s. blockDomainL t (endBlockL s)) \<turnstile>\<^sub>L (\<lambda>s. blockInputL t (endBlockL s)) \<longmapsto>
      (\<lambda>s. blockTickL t (endBlockL s))"
 by (rule builds_handover_via_rev[OF builds_rev_refsL builds_pack_revL])

section \<open>Composition of the document machine from two local transitions\<close>

text \<open>Reduce the global parser construction to the implementation of one active block
  step and one visible scanner step. Used in grammar_program.\<close>
theorem grammar_program_if_ticks:
 assumes fin: "finite S"
 and block: "(activeBlockL t) \<turnstile>\<^sub>L (blockInputL t) \<longmapsto> (activeResultL t)"
 and scan: "(frontDomainL t) \<turnstile>\<^sub>L (frontArgsL t) \<longmapsto> (frontTickL t)"
 shows "(\<lambda>xs. set xs \<subseteq> S) \<turnstile>\<^sub>L (sourceL S) \<longmapsto> (\<lambda>xs. outL t (encodeDoc (parse t xs)))"
 by (rule builds_document[OF builds_initial[OF fin]
        builds_phases[OF builds_blockTick[OF block builds_handover]
          builds_scanner[OF builds_scannerTickL[OF scan] builds_finish[OF builds_resolveRuns]] ]])

text \<open>Characterize equality of valid syntax codes by successful grammar evaluation. Used
  in document_bitsW.\<close>
lemma grammar_bits_iff:
 assumes valid: "set (encodeDoc d) \<subseteq> output_cells t"
 shows "(syntaxBitsL t (parse t xs) = syntaxBitsL t d) =
        (evaluate t grammar (SourceD xs) = Some (DocumentD d))"
proof -
 have inverse: "parse t xs = d" if b: "syntaxBitsL t (parse t xs) = syntaxBitsL t d"
 proof -
  have "encodeDoc (parse t xs) = encodeDoc d"
    by (rule symbol_list_inj[OF output_finite conjunct1[OF output_linear] valid bitsL_inj[OF b]])
  then show ?thesis by (metis decode_encode_doc)
 qed
 show ?thesis by (auto simp: parse_total intro: inverse)
qed

end
