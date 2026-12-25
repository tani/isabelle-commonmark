theory Article
  imports Typst LBT.Crossing_Counting LBT.Splicing RTG.Grammar_Resources RTG.RTG RTG.Grammar_Contracts
    RTG_Examples.Squaring CommonMark.Examples CommonMark.CommonMark CommonMark.Agreement
    CommonMark.Markdown_Certification CommonMark_Upper.Upper_Bounds
    CommonMark_Classification.Classification
begin

lemmas spaceL_cells = reachL_space(1)
lemmas certified_compilation_relation = certified_compilation(2)
lemmas evaluate_sound_derivation = evaluate_sound(1)
lemmas evaluate_sound_capacity = evaluate_sound(2)
lemmas commonmark_agreement_lbt = commonmark_agreement(2)
lemmas commonmark_equivalence_lbt = commonmark_equivalence(3)
lemmas commonmark_lbt_quadratic = commonmark_lbt_lower(1)
lemmas commonmark_lbt_linear_output = commonmark_lbt_lower(2)

typst \<open>
@{theorem tape_invariant}

@{theorem computesL_unique}

@{theorem spaceL_cells}

@{theorem output_timeL}

@{theorem passes_splice}

@{theorem crossing_lower_bound}

@{thm commonmark_def}

@{thm convert_def}

@{thm computes_def}

@{theorem commonmark_convert}

@{theorem commonmark_agreement_lbt}

@{theorem commonmark_equivalence_lbt}

@{theorem commonmark_unique}

@{theorem commonmark_grammar}

@{theorem commonmark_rules}

@{theorem commonmark_derives_iff}

@{theorem certified_compilation_relation}

@{theorem grammar_resources}

@{theorem grammar_output_bound}

@{theorem evaluate_sound_derivation}

@{theorem evaluate_sound_capacity}

@{theorem evaluate_complete}

@{theorem execute_correct}

@{theorem execute_total}

@{theorem optimized_execute_correct}

@{theorem interpreter_compiler_agreement}

@{theorem quadratic_depth}

@{theorem squaring_output}

@{theorem squaring_length}

@{theorem squaring_depth}

@{theorem squaring_minimal}

@{theorem rendering_depth_spec}

@{theorem commonmark_lbt_quadratic}

@{theorem commonmark_lbt_linear_output}

@{theorem commonmark_classification}

@{theorem no_input_dfa_spec}

@{theorem commonmark_machine}

@{theorem commonmark_three_way}

@{theorem markdown_derives}

@{theorem markdown_derivation}

@{theorem markdown_certified}

@{theorem commonmark_valid_run}

@{theorem check_derivation_iff}

@{theorem reference_example_tape_size}
\<close>

end
