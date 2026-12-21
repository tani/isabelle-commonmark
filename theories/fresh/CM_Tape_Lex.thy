theory CM_Tape_Lex
  imports CM_Tape_Lex_Angles CM_Tape_Lex_Ticks CM_Tape_Lex_Runs CM_Tape_Lex_Literals
begin

section \<open>One lexical step outside the bracket rules\<close>

definition lx_pick :: "scalar \<Rightarrow> lx_script" where
  "lx_pick c = (if c = scalar_of 96 then lx_ticks
    else if c = scalar_of 60 then lx_angles
    else if c = scalar_of 42 \<or> c = scalar_of 95 then lx_runs
    else if horizontal c \<or> c = scalar_of 10 then lx_blanks
    else lx_literals)"

definition lex_one :: lx_script where
  "lex_one = Inspect (\<lambda>v. case v LSrc of None \<Rightarrow> Skip | Some x \<Rightarrow> lx_pick (lchar x))"

end
