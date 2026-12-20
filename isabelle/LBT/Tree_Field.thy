theory Tree_Field
imports Tree_Mealy
begin

section \<open>Words delimited by a pending argument count\<close>

inductive fieldL for a where
 last: "h + a x = 0 \<Longrightarrow> fieldL a (Suc h) [x]"
| more: "fieldL a (h + a x) xs \<Longrightarrow> fieldL a (Suc h) (x#xs)"

lemma fieldL_nonzero: "fieldL a n xs \<Longrightarrow> 0 < n"
 by (induction rule: fieldL.induct) simp_all

lemma fieldL_bound: "fieldL a n xs \<Longrightarrow> n \<le> length xs"
 by (induction rule: fieldL.induct; simp; arith)
end
