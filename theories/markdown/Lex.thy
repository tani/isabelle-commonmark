theory Lex
  imports Lex_Angles Lex_Ticks Lex_Runs Lex_Literals
begin

section \<open>One lexical step outside the bracket rules\<close>

definition lx_pick :: "scalar \<Rightarrow> lx_phrase" where
  "lx_pick c = (if c = scalar_of 96 then lx_ticks
    else if c = scalar_of 60 then lx_angles
    else if c = scalar_of 42 \<or> c = scalar_of 95 then lx_runs
    else if horizontal c \<or> c = scalar_of 10 then lx_blanks
    else lx_literals)"

definition lex_one :: lx_phrase where
  "lex_one = Predict (\<lambda>v. case v LSrc of None \<Rightarrow> Silent | Some x \<Rightarrow> lx_pick (lchar x))"

end
