theory Tape_Lex_Literals
  imports Tape_Lex_Bank Tape_Short_Lex
begin

definition lx_literals :: lx_script where
  "lx_literals = clear_stack LPrev ;; short_lex LSrc LOut LPrev lchar LChar LPiece"

end
