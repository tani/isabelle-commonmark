theory CommonMark_Classical
imports Bounded_Stream HTML_Renderer
begin

section \<open>Unconditional refinement of the document grammar\<close>

text \<open>Implement the next block state from its stored fields on the active domain. This
  discharges the block premise of grammar_program_if_ticks.\<close>
theorem builds_activeResultL:
 "(activeBlockL t) \<turnstile>\<^sub>L (blockInputL t) \<longmapsto> (activeResultL t)"
 by (rule builds_activeW[OF C_block_step])

text \<open>Discharge the two local implementation obligations for block and scanner steps. The
  resulting program computes the encoded document on any fixed finite source
  alphabet. Used in commonmark_LBT.\<close>
theorem grammar_program:
 "finite S \<Longrightarrow> (\<lambda>xs. set xs \<subseteq> S) \<turnstile>\<^sub>L (sourceL S) \<longmapsto> (\<lambda>xs. outL t (encodeDoc (parse t xs)))"
 by (rule grammar_program_if_ticks[OF _ builds_activeResultL builds_frontTickL])

text \<open>Compile the document program to a local machine for a finite input alphabet, before
  reference expansion. Used in unicode_LBT.\<close>
theorem commonmark_LBT:
 "finite S \<Longrightarrow> wordMachineL S (\<lambda>xs. syntaxBitsL t (parse t xs))"
 by (rule build_word_machine[OF _ grammar_program])

text \<open>Fix the source alphabet to the Unicode range so the parser theorem applies to all
  code point sequences in that range. Used in unicode_table.\<close>
theorem unicode_LBT:
 "wordMachineL {..1114111} (\<lambda>xs. syntaxBitsL t (parse t xs))"
 by (rule commonmark_LBT[OF finite_atMost])

section \<open>A finite list of instructions for the whole grammar\<close>

text \<open>Fix the dictionaries once. The list of rows, the start state and
the coefficient are chosen before quantifying over inputs. The reference
table and the syntax forest are the two components of a document.
A candidate document with an out-of-alphabet symbol is never a result.\<close>

text \<open>Connect equality of document codes with the successful result of grammar
  evaluation. This identifies the syntax computed by the machine.\<close>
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

text \<open>Give the Unicode parser a finite transition table. Its output still contains
  unresolved references.\<close>
theorem unicode_table:
 "tableComputesW {..1114111} (\<lambda>xs. syntaxBitsL t (parse t xs))"
 by (rule machine_table[OF unicode_LBT])

section \<open>CommonMark to HTML\<close>

text \<open>Identify the output word as the prefix code of the entire HTML character list.\<close>
abbreviation htmlBitsW :: "glyphs \<Rightarrow> bool list" where "htmlBitsW xs \<equiv> bitsL (wire xs)"

text \<open>Show that distinct HTML strings cannot share an output code. Equality of machine
  outputs therefore determines the actual HTML.\<close>
lemma htmlBitsW_inj: "inj htmlBitsW"
 unfolding wire_list_def by (rule injI, rule listL_inj[OF inj_wire_nat _ _ bitsL_inj]) auto

text \<open>The dependency check covers the entire proof graph, including
auxiliary facts introduced internally by definition packages.\<close>

text \<open>Audit the exported results for premises, hypotheses and proof oracles so the build
  fails if a dependency weakens the main claims.\<close>
ML \<open>
  val _ =
    let
      val endpoints = @{thms builds_activeResultL builds_frontTickL unicode_LBT unicode_table
                             document_bitsW htmlBitsW_inj}
      fun closed th = Thm.nprems_of th = 0 andalso null (Thm.hyps_of th)
    in
      if not (forall closed endpoints) then error "Open CommonMark proof obligation"
      else if not (null (Thm_Deps.all_oracles endpoints)) then
        error "Unexpected proof oracle in the CommonMark transducer theorems"
      else writeln "CommonMark proof audit passed (6 unconditional statements, no proof oracles)"
    end
\<close>

end
