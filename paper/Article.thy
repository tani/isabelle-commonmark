theory Article
  imports Typst Tape.Squaring CommonMark.Agreement CommonMark.Derivation CommonMark.Examples
    CommonMark_Lower_Bounds.Lower_Bounds
begin

typst \<open>
@{thm commonmark_def}

@{thm convert_def}

@{thm computes_def}

@{theorem commonmark_convert}

@{theorem commonmark_unique}

@{theorem commonmark_grammar}

@{theorem commonmark_rules}

@{theorem commonmark_derives_iff}

@{theorem grammar_resources}

@{theorem grammar_output_bound}

@{theorem quadratic_depth}

@{theorem squaring_output}

@{theorem squaring_length}

@{theorem squaring_depth}

@{theorem squaring_minimal}

@{theorem rendering_depth}

@{theorem no_input_dfa}

@{theorem commonmark_machine}

@{theorem commonmark_three_way}

@{theorem check_derivation_iff}

@{theorem reference_work_bound}
\<close>

end
