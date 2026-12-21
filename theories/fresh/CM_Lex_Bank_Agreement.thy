theory CM_Lex_Bank_Agreement
  imports CM_Tape_Lex_Bank CM_EStack_Agreement CM_Convert_Inline
begin

definition lx_correct :: "lx_script \<Rightarrow> nat \<Rightarrow> references \<Rightarrow> scalar option \<Rightarrow> source \<Rightarrow> bool" where
  "lx_correct prog n rs q xs \<longleftrightarrow> (\<forall>ps p rest. cvi_lex q xs = (ps,p,rest) \<longrightarrow>
     (\<exists>w. pieces_on rs ps w \<and> length w \<le> 32 * (length xs - length rest) \<and>
       runs n prog (lx_at xs q []) [] (lx_at rest p w)))"

end
