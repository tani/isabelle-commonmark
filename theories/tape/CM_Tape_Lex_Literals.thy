theory CM_Tape_Lex_Literals
  imports CM_Tape_Lex_Bank CM_Tape_Short_Lex
begin

definition lx_literals :: lx_script where
  "lx_literals = clear_stack LPrev ;; short_lex LSrc LOut LPrev lchar LChar LPiece"

end
