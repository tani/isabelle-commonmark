theory Lex_Literals
  imports RTG.RTG_Syntax Lex_Bank Short_Lex
begin

rtg_fragment lx_literals :: lx_phrase where
  "lx_literals" ::=
    \<open>clear_stack LPrev\<close>
    \<open>short_lex LSrc LOut LPrev lchar LChar LPiece\<close>
rtg_end

end
