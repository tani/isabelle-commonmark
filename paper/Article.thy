theory Article
  imports Typst CommonMark.CM_Agreement CommonMark.CM_Derivation CommonMark.CM_Tape_Examples
begin

typst \<open>
@{thm commonmark_def}

@{thm convert_def}

@{thm computes_def}

@{theorem commonmark_convert}

@{theorem commonmark_unique}

@{theorem commonmark_machine}

@{theorem commonmark_three_way}

@{theorem check_derivation_iff}

@{theorem reference_work_bound}
\<close>

end
