theory CommonMark_Classical
imports Wire_Decode Wire_Step Wire_Front Finite_Transitions
begin

section \<open>Unconditional refinement of the document grammar\<close>

theorem builds_activeResultL:
 "builds (activeBlockL t) (blockInputL t) (activeResultL t)"
 by (rule builds_activeW[OF C_block_step])

corollary activeResult_classical:
 "classicalL (activeBlockL t) (\<lambda>b. bitsL (blockInputL t b)) (\<lambda>b. bitsL (activeResultL t b))"
 by (rule builds_classical[OF builds_activeResultL])

theorem grammar_program:
 "finite S \<Longrightarrow> builds (\<lambda>xs. set xs \<subseteq> S) (sourceL S) (\<lambda>xs. outL t (encodeDoc (parse t xs)))"
 by (rule grammar_program_if_ticks[OF _ builds_activeResultL builds_frontTickL])

theorem commonmark_LBT:
 "finite S \<Longrightarrow> wordMachineL S (\<lambda>xs. outL t (encodeDoc (parse t xs)))"
 by (rule build_word_machine[OF _ grammar_program])

theorem unicode_LBT:
 "wordMachineL {..1114111} (\<lambda>xs. outL t (encodeDoc (parse t xs)))"
 by (rule commonmark_LBT[OF finite_atMost])

lemmas local_execution = local_execution_if_ticks[OF _ builds_activeResultL builds_frontTickL]

section \<open>A finite list of instructions for the whole grammar\<close>

text \<open>Fix the dictionaries once. The list of rows, the start state and
the coefficient are chosen before quantifying over inputs. The reference
table and the syntax forest are the two components of a document.
A candidate document with an out-of-alphabet symbol is never a result.\<close>

lemma document_bitsW:
 "(set (encodeDoc d) \<subseteq> output_cells t \<and> syntaxBitsL t (parse t xs) = syntaxBitsL t d) =
    (evaluate t grammar (SourceD xs) = Some (DocumentD d))"
proof (cases "set (encodeDoc d) \<subseteq> output_cells t")
 case True then show ?thesis by (simp add: grammar_bits_iff[OF True])
next
 case False
 have "parse t xs \<noteq> d" using False conjunct1[OF output_linear, of t xs] by auto
 then show ?thesis by (simp add: False parse_total)
qed

definition tableComputesW where
 "tableComputesW S t \<longleftrightarrow> (\<exists>Q rows p K.
     finite_control Q UNIV UNIV (lookupW rows) \<and>
     (\<forall>xs. set xs \<subseteq> S \<longrightarrow>
       (let bs = sourceBitsL S xs; n = Suc (K * Suc (length xs));
            start = Conf ([p::progS],AtTop) []
              (markFirst True (map bitColumn bs @ replicate (n - length bs) blankColumn)) []
        in length bs < n \<and>
           (\<exists>z. reachL (lookupW rows) start z \<and> stepL (lookupW rows) z = None \<and>
                control z = ([],AtTop) \<and> result z = syntaxBitsL t (parse t xs) \<and>
                (\<forall>d. (set (encodeDoc d) \<subseteq> output_cells t \<and> result z = syntaxBitsL t d) =
                         (evaluate t grammar (SourceD xs) = Some (DocumentD d))) \<and>
                (\<forall>u. reachL (lookupW rows) start u \<longrightarrow>
                    tape_size u = n \<and> alphabet_ok Q UNIV UNIV u \<and>
                    reachL (lookupW rows) u z \<and> (stepL (lookupW rows) u = None \<longrightarrow> u=z))))))"

theorem commonmark_table:
 assumes "finite S"
 shows "tableComputesW S t"
proof -
 obtain p K Q where ctl: "finite_control Q UNIV UNIV machineS"
     and tab: "finite (finite_table Q UNIV machineS)"
     and exec: "\<And>xs. set xs \<subseteq> S \<Longrightarrow> successfulL Q p (K * Suc (length xs))
                         (sourceBitsL S xs) (syntaxBitsL t (parse t xs))"
   using commonmark_LBT[OF assms, where t=t] unfolding wordMachineL_def by blast
 obtain rows where rows: "set rows = finite_table Q UNIV machineS"
   using finite_list[OF tab] by blast
 have control: "finite_control Q UNIV UNIV (lookupW rows)" by (rule lookup_controlW[OF rows ctl])
 show ?thesis
   unfolding tableComputesW_def Let_def
   apply (intro exI[where x=Q] exI[where x=rows] exI[where x=p] exI[where x=K]
                conjI control allI impI)
   subgoal for xs using exec[of xs] unfolding successfulL_def Let_def by simp
   subgoal premises h for xs
   proof -
    let ?k = "K * Suc (length xs)"
    let ?n = "Suc ?k"
    let ?bs = "sourceBitsL S xs"
    let ?start = "Conf ([p],AtTop) [] (markFirst True
        (map bitColumn ?bs @ replicate (?n - length ?bs) blankColumn)) ([] :: bool list)"
    obtain z where path: "reachL machineS ?start z" and stop: "stepL machineS z = None"
       and final: "control z = ([],AtTop)" and result: "result z = syntaxBitsL t (parse t xs)"
       and inv: "\<And>u. reachL machineS ?start u \<Longrightarrow> tape_size u = ?n \<and> alphabet_ok Q UNIV UNIV u"
      using successfulL_raw[OF exec[OF h]] by blast
    have ok: "alphabet_ok Q UNIV UNIV ?start" by (rule conjunct2[OF inv[OF reachL.refl]])
    have eq: "reachL (lookupW rows) ?start u = reachL machineS ?start u" for u
      by (rule lookup_reachW[OF rows ctl ok])
    have path': "reachL (lookupW rows) ?start z" using path by (simp only: eq)
    have stop': "stepL (lookupW rows) z = None"
      using stop by (simp only: lookup_stepW[OF rows conjunct2[OF inv[OF path]]])
    show ?thesis
      apply (intro exI[where x=z] conjI path' stop' final result allI impI)
      subgoal by (simp only: result document_bitsW)
      subgoal by (rule conjunct1[OF inv], simp only: eq[symmetric])
      subgoal by (rule conjunct2[OF inv], simp only: eq[symmetric])
      subgoal by (rule reachL_to_halt[OF path' stop'])
      subgoal by (rule reachL_from_halt[OF reachL_to_halt[OF path' stop']])
      done
   qed
   done
qed

theorem unicode_table: "tableComputesW {..1114111} t"
 by (rule commonmark_table[OF finite_atMost])

text \<open>The dependency check covers the entire proof graph, including
auxiliary facts introduced internally by definition packages.\<close>

ML \<open>
  val _ =
    let
      val endpoints = @{thms builds_activeResultL builds_frontTickL unicode_LBT unicode_table}
      fun closed th = Thm.nprems_of th = 0 andalso null (Thm.hyps_of th)
    in
      if not (forall closed endpoints) then error "Open CommonMark proof obligation"
      else if not (null (Thm_Deps.all_oracles endpoints)) then
        error "Unexpected proof oracle in the CommonMark transducer theorems"
      else writeln "CommonMark proof audit passed (4 closed statements, no proof oracles)"
    end
\<close>

end
