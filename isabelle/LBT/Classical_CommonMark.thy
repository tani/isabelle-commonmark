theory Classical_CommonMark
imports Block_Program Emphasis_Program
begin

section \<open>Emphasis and the last step of an inline scan\<close>

theorem builds_resolveRuns:
 "builds (resolveDomainL t) (\<lambda>ps. spansL t (enc_stack ps))
     (\<lambda>ps. spansL t (enc_nodes (resolveRuns ps)))" by (rule builds_reduceL[OF _ builds_redActionL])
    (unfold resolveDomainL_def, rule builds_read_stackL)

section \<open>A uniform bound in source characters\<close>

text \<open>The program, control set and coefficient are fixed before the
source word is supplied. The initial configuration is the marked first
input cell followed by the remaining input bits and blank padding, as in
successfulL_raw. The length of this tape is one plus the stack capacity.\<close>

definition wordMachineL where
 "wordMachineL S B \<equiv> (\<exists>p K Q.
   finite_control Q UNIV UNIV machineS \<and> finite (finite_table Q UNIV machineS) \<and>
   (\<forall>xs. set xs \<subseteq> S \<longrightarrow> successfulL Q p (K * Suc (length xs))
        (sourceBitsL S xs) (B xs)))"

lemma build_pipeline:
 assumes fin: "finite S" and program: "builds (\<lambda>xs. set xs \<subseteq> S) (sourceL S) B"
 and suffix_run: "\<And>xs k. set xs \<subseteq> S \<Longrightarrow> d * costL (B xs) \<le> k \<Longrightarrow>
     execS k post (bank (bitsL (B xs))) (F xs) (bank [])"
 shows "wordMachineL S F"
proof -
 obtain p c where h: "\<And>xs. set xs \<subseteq> S \<Longrightarrow> evalL (c * costL (sourceL S xs)) p (sourceL S xs) (B xs)"
   using program by (elim buildsE) blast
 let ?q = "SeqS (compileL p) post"
 let ?Q = "stackStates (statesS ?q)"
 let ?K = "(widthL p + d) * c * Suc (symbol_widthL S)"
 have table: "finite_control ?Q UNIV UNIV machineS" by (rule stack_finite[OF controlS_finite])
 show ?thesis unfolding wordMachineL_def
 proof (intro exI[where x="?q"] exI[where x="?K"] exI[where x="?Q"]
              conjI table local_table_finite[OF table] allI impI)
  fix xs assume a: "set xs \<subseteq> S"
  let ?k = "?K * Suc (length xs)"
  have lim: "(widthL p + d) * (c * costL (sourceL S xs)) \<le> ?k"
   unfolding mult.assoc by (rule mult_le_mono2, rule mult_le_mono2, rule source_lengthL[OF fin a])
  have first: "widthL p * (c * costL (sourceL S xs)) \<le> ?k"
    using lim by (simp only: add_mult_distrib; arith)
  have pre: "actsL ?k (compileL p) (sourceBitsL S xs) (bitsL (B xs))"
   using compileL_correct[OF h[OF a], where w="[]" and l="?k"] first by simp
  have suf: "execS ?k post (bank (bitsL (B xs))) (F xs) (bank [])"
  proof (rule suffix_run[OF a])
   have "d * costL (B xs) \<le> d * (c * costL (sourceL S xs))"
     by (rule mult_le_mono2[OF conjunct2[OF evalL_cost[OF h[OF a]]]])
   also have "... \<le> ?k" using lim by (simp only: add_mult_distrib; arith)
   finally show "d * costL (B xs) \<le> ?k" .
  qed
  show "successfulL ?Q ?q ?k (sourceBitsL S xs) (F xs)"
    using conjunct2[OF execS_correct[OF execS.seq[OF pre suf]]] by simp
 qed
qed

lemma build_word_machine:
 "finite S \<Longrightarrow> builds (\<lambda>xs. set xs \<subseteq> S) (sourceL S) B \<Longrightarrow>
    wordMachineL S (\<lambda>xs. bitsL (B xs))"
 by (rule build_pipeline[where d=1 and post=drainS], assumption+, rule drainS_exec, simp)

section \<open>End of the block pass\<close>

theorem builds_handover:
 "builds (\<lambda>s. blockDomainL t (endBlockL s)) (\<lambda>s. blockInputL t (endBlockL s))
      (\<lambda>s. blockTickL t (endBlockL s))"
 by (rule builds_handover_via_rev[OF builds_rev_refsL builds_pack_revL])

section \<open>Composition of the document machine from two local transitions\<close>

theorem grammar_program_if_ticks:
 assumes fin: "finite S"
 and block: "builds (activeBlockL t) (blockInputL t) (activeResultL t)"
 and scan: "builds (frontDomainL t) (frontArgsL t) (frontTickL t)"
 shows "builds (\<lambda>xs. set xs \<subseteq> S) (sourceL S) (\<lambda>xs. outL t (encodeDoc (parse t xs)))"
 by (rule builds_document[OF builds_initial[OF fin]
        builds_phases[OF builds_blockTick[OF block builds_handover]
          builds_scanner[OF builds_scannerTickL[OF scan] builds_finish[OF builds_resolveRuns]] ]])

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
