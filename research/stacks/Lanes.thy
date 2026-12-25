theory Lanes imports Stack_Compiler begin

section \<open>Choosing names from a finite index type\<close>
definition name_pairs where
  "name_pairs xs = map (\<lambda>x. ((x,False),(x,True))) xs"

lemma distinct_fresh: "distinct xs \<Longrightarrow> fresh_pairs (name_pairs xs)"
  by (induction xs; auto simp: name_pairs_def)

lemma finite_names:
  assumes "h \<le> card (UNIV :: 'k::finite set)"
  shows "\<exists>l::(('k \<times> bool) \<times> ('k \<times> bool)) list. fresh_pairs l \<and> length l=h"
proof -
  obtain xs :: "'k list" where xs: "set xs = UNIV" "distinct xs"
    using finite_distinct_list[OF finite_UNIV] by blast
  have eq: "length xs = card (UNIV :: 'k set)" using distinct_card[OF xs(2)] xs(1) by simp
  show ?thesis by (rule exI[of _ "name_pairs (take h xs)"], intro conjI, rule distinct_fresh)
    (use xs assms eq in \<open>simp_all add: name_pairs_def min_def\<close>)
qed

theorem stack_program_to_grammar:
  fixes p :: "('q::finite,'i::finite,'a::finite,'o::finite) program"
  assumes K: "3\<le>K" and h: "1\<le>h" "h \<le> card (UNIV :: 'k::finite set)"
    and t: "\<And>xs. budget (K*(length xs+1)-2) ((length xs+1)^h*c) p q (raw i xs) (f xs)"
  shows "\<exists>G::(unit,'i option+('k \<times> bool),'a+'q,'a,'o) grammar.
         certified G \<and> grammar_nesting G=h \<and> multiplier G=K \<and>
         (\<forall>xs ys. generates G xs ys \<longleftrightarrow> ys=f xs)"
proof -
  obtain l :: "(('k \<times> bool) \<times> ('k \<times> bool)) list" where fl: "fresh_pairs l" "length l=h"
    using finite_names[OF h(2)] by blast
  have step: "budget (K*(length xs+1)-2) ((length xs+1)^length l*c) p q (raw i xs) (f xs)" for xs
    by (simp only: fl t)
  note certified_table = bounded_table_compiler[OF K fl(1) step]
  show ?thesis by (intro exI[of _ "clock_grammar K l c i q p"] conjI allI certified_table)
    (subst clock_depth, subst fl(2), rule max_absorb2[OF h(1)], simp add: clock_grammar_def)
qed

end
