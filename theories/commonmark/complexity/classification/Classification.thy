theory Classification
  imports CommonMark_Upper.Upper_Bounds CommonMark_Lower.Lower_Bounds
begin

section \<open>Classification of the specification\<close>

text \<open>The depth obstruction applies to every certified presentation,
  not only to one particular decomposition of the Markdown rules.\<close>

theorem commonmark_classification:
  "certified markdown \<and> 2 \<le> grammar_nesting markdown \<and>
   validL (as_lbt cm_lbt) \<and> generates markdown = commonmark \<and>
   computesL (as_lbt cm_lbt) = commonmark \<and>
   (\<forall>x y. commonmark x y \<longrightarrow> (\<exists>k. timeL (as_lbt cm_lbt) x k y \<and>
      k \<le> grammar_coefficient markdown * (length x + 1) ^ Suc (grammar_nesting markdown))) \<and>
   \<not> semilinear2 spec_profile"
proof -
  have depth: "2 \<le> grammar_nesting markdown"
    by (rule rendering_depth_spec[OF markdown_certified]) (simp only: commonmark_equivalence)
  show ?thesis
    by (intro conjI allI impI markdown_certified depth as_lbt_valid[OF cm_proper]
        commonmark_equivalence commonmark_time length_nonsemilinear_spec)
qed

end
