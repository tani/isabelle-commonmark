theory Article
  imports Typst CommonMark_Grammar.CommonMark_LBATG
begin

text \<open>The two document productions and their typing certificates are checked in
the same context as the transducer theorem.\<close>
typst \<open>
@{thm forest_def}

@{thm forest_typed}

@{thm grammar_def}

@{thm grammar_typed}

The following three rules justify composition, shared input and traversal.

@{thm typed.tseq}

@{thm typed.tboth}

@{thm typed.teach}
\<close>

text \<open>The final statement specifies the output and the alphabet of the finite table.\<close>
typst \<open>@{theorem commonmark_to_html}\<close>

text \<open>Check the compilation theorem and its concrete Unicode instance.\<close>
typst \<open>@{theorem requiresG_iff}

@{theorem LBATG_to_LBT}

@{theorem commonmark_LBATG}

@{theorem commonmark_finite_LBT}

@{theorem commonmark_conditions}

@{theorem compileCommonMarkG_correct}

@{theorem lbHtml_table_iff}\<close>

end
