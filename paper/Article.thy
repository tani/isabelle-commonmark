theory Article
  imports Typst CommonMark.Agreement CommonMark.Derivation CommonMark.Examples
begin

typst \<open>
@{thm commonmark_def}

@{thm convert_def}

@{thm computes_def}

@{theorem commonmark_convert}

@{theorem commonmark_unique}

@{theorem commonmark_grammar}

@{theorem commonmark_derives_iff}

@{theorem grammar_resources}

@{theorem commonmark_machine}

@{theorem commonmark_three_way}

@{theorem check_derivation_iff}

@{theorem reference_work_bound}
\<close>

end
