theory Lexer_Contract
  imports CommonMark_Grammar.Lexeme_Bank Delimiter_Stack_Relation
begin

definition lx_correct :: "lx_phrase \<Rightarrow> nat \<Rightarrow> references \<Rightarrow> scalar option \<Rightarrow> source \<Rightarrow> bool" where
  "lx_correct prog n rs q xs \<longleftrightarrow> (\<forall>ps p rest. cvi_lex q xs = (ps,p,rest) \<longrightarrow>
     (\<exists>w. pieces_on rs ps w \<and> length w \<le> 32 * (length xs - length rest) \<and>
       derives n prog (lx_at xs q []) [] (lx_at rest p w)))"

end
