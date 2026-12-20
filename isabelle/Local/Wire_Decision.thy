theory Wire_Decision
imports Wire_Literal Wire_Paragraph
begin

section \<open>Choosing a block action\<close>

lemma C_leaf [wired]:
 "C A path \<Longrightarrow> C A opn \<Longrightarrow> C A l \<Longrightarrow> C A ds \<Longrightarrow> C A src \<Longrightarrow>
   C A (\<lambda>s. leaf t (path s) (opn s) (l s) (ds s) (src s))"
 unfolding leaf_def by wire

theorem C_decision [wired]:
 "C A path \<Longrightarrow> C A fl \<Longrightarrow> C A e \<Longrightarrow> C A c \<Longrightarrow>
   C A (\<lambda>s. decision t (path s) (fl s) (e s) (c s))"
 unfolding decision_def by wire

end
