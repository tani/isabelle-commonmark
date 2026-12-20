theory Classical_CommonMark
imports Tree_Handover Tree_Block_Fields Tree_Front Tree_Red_Run Tree_Red_Read Tree_Red_Dispatch
begin

section \<open>Emphasis and the last step of an inline scan\<close>

theorem builds_resolveRuns:
 "builds (resolveDomainL t) (\<lambda>ps. spansL t (enc_stack ps))
     (\<lambda>ps. spansL t (enc_nodes (resolveRuns ps)))"
 by (rule builds_reduceL[OF _ builds_redActionL])
    (unfold resolveDomainL_def, rule builds_read_stackL)

theorem resolveRuns_classical:
 "classicalL (resolveDomainL t) (\<lambda>ps. bitsL (spansL t (enc_stack ps)))
     (\<lambda>ps. bitsL (spansL t (enc_nodes (resolveRuns ps))))"
 by (rule builds_classical[OF builds_resolveRuns])

theorem finish_classical:
 "classicalL (finishDomainL t) (sourceBitsL (scanner_cells t))
    (\<lambda>z. bitsL (outL t (writeSpans (resolveRuns (finalPiecesL z)))))"
 by (rule builds_classical[OF builds_finish[OF builds_resolveRuns]])

section \<open>A uniform bound in source characters\<close>

text \<open>The program, control set and coefficient are fixed before the
source word is supplied. The initial configuration is the marked first
input cell followed by the remaining input bits and blank padding, as in
successfulL_raw. The length of this tape is one plus the stack capacity.\<close>

definition wordMachineL where
 "wordMachineL S B \<equiv> (\<exists>p K Q.
   finite_control Q UNIV UNIV machineS \<and> finite (finite_table Q UNIV machineS) \<and>
   (\<forall>xs. set xs \<subseteq> S \<longrightarrow> successfulL Q p (K * Suc (length xs))
        (sourceBitsL S xs) (bitsL (B xs))))"

lemma build_word_machine:
 assumes fin: "finite S" and program: "builds (\<lambda>xs. set xs \<subseteq> S) (sourceL S) B"
 shows "wordMachineL S B"
proof -
 obtain p c where h: "\<And>xs. set xs \<subseteq> S \<Longrightarrow> evalL (c * costL (sourceL S xs)) p (sourceL S xs) (B xs)"
   using program by (elim buildsE) blast
 let ?q = "outputS (compileL p)"
 let ?Q = "stackStates (statesS ?q)"
 let ?K = "widthL p * c * Suc (symbol_widthL S)"
 have table: "finite_control ?Q UNIV UNIV machineS" by (rule stack_finite[OF controlS_finite])
 show ?thesis unfolding wordMachineL_def
 proof (intro exI[where x="?q"] exI[where x="?K"] exI[where x="?Q"]
              conjI table local_table_finite[OF table] allI impI)
  fix xs assume a: "set xs \<subseteq> S"
  have le: "widthL p * (c * costL (sourceL S xs)) + length ([]::bool list) \<le> ?K * Suc (length xs)"
   unfolding mult.assoc list.size add_0_right
   by (rule mult_le_mono2, rule mult_le_mono2, rule source_lengthL[OF fin a])
  show "successfulL ?Q ?q (?K * Suc (length xs)) (sourceBitsL S xs) (bitsL (B xs))"
   by (rule conjunct2[OF outputS_correct]) (use compileL_correct[OF h[OF a] le] in simp)
 qed
qed

theorem initial_word_machine:
 "finite S \<Longrightarrow> wordMachineL S (\<lambda>xs. storeL t (word_start xs))"
 by (rule build_word_machine[OF _ builds_initial]) assumption+

section \<open>End of the block pass\<close>

theorem builds_handover:
 "builds (\<lambda>s. blockDomainL t (endBlockL s)) (\<lambda>s. blockInputL t (endBlockL s))
      (\<lambda>s. blockTickL t (endBlockL s))"
 by (rule builds_handover_via_rev[OF builds_rev_refsL builds_pack_revL])

theorem handover_classical:
 "classicalL (\<lambda>s. blockDomainL t (endBlockL s)) (\<lambda>s. bitsL (blockInputL t (endBlockL s)))
      (\<lambda>s. bitsL (blockTickL t (endBlockL s)))"
 by (rule builds_classical[OF builds_handover])

theorem event_classical:
 "classicalL (eventDomain t) (\<lambda>u. bitsL (storeL t u)) (\<lambda>u. bitsL (decisionL t u))"
 by (rule builds_classical[OF builds_events])

section \<open>Composition of the document machine from two local transitions\<close>

theorem grammar_program_if_ticks:
 assumes fin: "finite S"
 and block: "builds (activeBlockL t) (blockInputL t) (activeResultL t)"
 and scan: "builds (frontDomainL t) (frontArgsL t) (frontTickL t)"
 shows "builds (\<lambda>xs. set xs \<subseteq> S) (sourceL S) (\<lambda>xs. outL t (encodeDoc (parse t xs)))"
 by (rule builds_document[OF builds_initial[OF fin]
        builds_phases[OF builds_blockTick[OF block builds_handover]
          builds_scanner[OF builds_scannerTickL[OF scan] builds_finish[OF builds_resolveRuns]] ]])

theorem commonmark_LBT_if_ticks:
 assumes fin: "finite S"
 and block: "builds (activeBlockL t) (blockInputL t) (activeResultL t)"
 and scan: "builds (frontDomainL t) (frontArgsL t) (frontTickL t)"
 shows "wordMachineL S (\<lambda>xs. outL t (encodeDoc (parse t xs)))"
 by (rule build_word_machine[OF fin grammar_program_if_ticks[OF fin block scan]])

corollary unicode_LBT_if_ticks:
 assumes block: "builds (activeBlockL t) (blockInputL t) (activeResultL t)"
 and scan: "builds (frontDomainL t) (frontArgsL t) (frontTickL t)"
 shows "wordMachineL {..1114111} (\<lambda>xs. outL t (encodeDoc (parse t xs)))"
 by (rule commonmark_LBT_if_ticks[OF finite_atMost block scan])


section \<open>Observable terminal configurations\<close>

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

lemma terminal_grammarL:
 assumes "\<exists>z. reachL machineS s z \<and> stepL machineS z = None \<and> control z = ([],AtTop) \<and>
         result z = syntaxBitsL t (parse t xs) \<and> F z"
 shows "\<exists>z. reachL machineS s z \<and> stepL machineS z = None \<and> control z = ([],AtTop) \<and>
         result z = syntaxBitsL t (parse t xs) \<and>
         (\<forall>d. set (encodeDoc d) \<subseteq> output_cells t \<longrightarrow>
           (result z = syntaxBitsL t d) = (evaluate t grammar (SourceD xs) = Some (DocumentD d))) \<and> F z"
proof -
 obtain z where h: "reachL machineS s z" "stepL machineS z = None" "control z = ([],AtTop)"
      "result z = syntaxBitsL t (parse t xs)" "F z" using assms by blast
 show ?thesis by (intro exI[where x=z] conjI h allI impI)
    (unfold h(4), rule grammar_bits_iff, assumption)
qed

theorem local_execution_if_ticks:
 assumes fin: "finite S"
 and block: "builds (activeBlockL t) (blockInputL t) (activeResultL t)"
 and scan: "builds (frontDomainL t) (frontArgsL t) (frontTickL t)"
 shows "\<exists>Q p K. finite_control Q UNIV UNIV machineS \<and>
   finite (finite_table Q UNIV machineS) \<and>
   (\<forall>xs. set xs \<subseteq> S \<longrightarrow>
     (let bs = sourceBitsL S xs; n = Suc (K * Suc (length xs));
          start = Conf ([p],AtTop) []
            (markFirst True (map bitColumn bs @ replicate (n - length bs) blankColumn)) []
      in \<exists>z. reachL machineS start z \<and> stepL machineS z = None \<and> control z = ([],AtTop) \<and>
         result z = syntaxBitsL t (parse t xs) \<and>
         (\<forall>d. set (encodeDoc d) \<subseteq> output_cells t \<longrightarrow>
           (result z = syntaxBitsL t d) = (evaluate t grammar (SourceD xs) = Some (DocumentD d))) \<and>
         (\<forall>u. reachL machineS start u \<longrightarrow> tape_size u = n \<and> alphabet_ok Q UNIV UNIV u)))"
proof -
 obtain p K Q where tab: "finite_control Q UNIV UNIV machineS" "finite (finite_table Q UNIV machineS)"
    and run: "\<And>xs. set xs \<subseteq> S \<Longrightarrow> successfulL Q p (K * Suc (length xs))
                (sourceBitsL S xs) (syntaxBitsL t (parse t xs))"
   using commonmark_LBT_if_ticks[OF fin block scan] unfolding wordMachineL_def by blast
 show ?thesis
   apply (intro exI[where x=Q] exI[where x=p] exI[where x=K] conjI tab allI impI)
   subgoal premises h for xs
    unfolding Let_def
    by (rule terminal_grammarL, rule successfulL_raw[OF run[OF h]])
   done
qed
end
