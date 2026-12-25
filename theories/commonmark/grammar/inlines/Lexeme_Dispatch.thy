theory Lexeme_Dispatch
  imports RTG.RTG_Syntax Lexeme_Angles Lexeme_Backticks Lexeme_Runs Lexeme_Literals
begin

section \<open>One lexical step outside the bracket rules\<close>

rtg_fragment lx_pick :: "scalar \<Rightarrow> lx_phrase" where
  "lx_pick c" ::=
    switch_top "c" via "scalar_of"
      on ["`"]     (lx_ticks)
      on ["<"]     (lx_angles)
      on ["*"|"_"] (lx_runs)
      otherwise_top (
        when_top "horizontal c \<or> c = scalar_of 10" (lx_blanks)
        otherwise_top (lx_literals))
rtg_end

rtg_fragment lex_one :: lx_phrase where
  "lex_one" ::=
    inspect "v"
      (case_top "v LSrc"
         on "None" (empty)
         on "Some x" (\<open>lx_pick (lchar x)\<close>))
rtg_end

end
