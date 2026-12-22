theory Lex_Literals
  imports Lex_Bank Short_Lex
begin

definition lx_literals :: lx_phrase where
  "lx_literals = clear_stack LPrev ;; short_lex LSrc LOut LPrev lchar LChar LPiece"

end
