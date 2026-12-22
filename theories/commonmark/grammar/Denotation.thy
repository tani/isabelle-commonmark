theory Denotation
  imports Markdown
begin

section \<open>The relation defined by the start production\<close>

definition commonmark :: "source \<Rightarrow> html \<Rightarrow> bool" where
  "commonmark = generates markdown"

lemma commonmark_grammar: "commonmark xs ys \<longleftrightarrow> generates markdown xs ys"
  by (simp only: commonmark_def)

end
