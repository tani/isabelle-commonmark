theory Article
  imports Typst LBT.Averaging LBT.Splicing RTG.Grammar_Resources RTG_Examples.Squaring
    CommonMark.Examples CommonMark.CommonMark CommonMark_Upper.Upper_Bounds
    CommonMark_Classification.Classification
begin

lemmas spaceL_cells = spaceL(1)
lemmas certified_compilation_relation = certified_compilation(2)
lemmas commonmark_lbt_quadratic = commonmark_lbt_lower(1)
lemmas commonmark_lbt_linear_output = commonmark_lbt_lower(2)

typst \<open>
@{theorem tape_invariant}

@{theorem computesL_unique}

@{theorem spaceL_cells}

@{theorem output_timeL}

@{theorem splice}

@{theorem sum_cuts}

@{thm commonmark_def}

@{thm convert_def}

@{thm computes_def}

@{theorem commonmark_convert}

@{theorem commonmark_unique}

@{theorem commonmark_grammar}

@{theorem commonmark_rules}

@{theorem commonmark_derives_iff}

@{theorem certified_compilation_relation}

@{theorem grammar_resources}

@{theorem grammar_output_bound}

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

@{theorem check_derivation_iff}

@{theorem reference_work_bound}
\<close>

end
