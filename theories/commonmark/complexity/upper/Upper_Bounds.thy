theory Upper_Bounds
  imports CommonMark.CommonMark
begin

section \<open>Uniform bounds for the CommonMark relation\<close>

theorem commonmark_space:
  assumes "reachL (tableL (as_lbt cm_lbt)) (initialL (as_lbt cm_lbt) x) t"
  shows "tape_size t = 46000000 * (length x + 1)"
  using reachL_space(1)[OF as_lbt_valid[OF cm_proper] assms]
  by (simp only: as_lbt_def lbt.sel cm_lbt_factor)

theorem commonmark_time:
  assumes "commonmark x y"
  shows "\<exists>k. timeL (as_lbt cm_lbt) x k y \<and>
    k \<le> grammar_coefficient markdown * (length x + 1) ^ Suc (grammar_nesting markdown)"
proof -
  have deriv: "generates markdown x y" using assms by (simp only: commonmark_equivalence)
  obtain m z where bound: "m \<le> grammar_coefficient markdown * (length x + 1) ^ grammar_degree markdown"
    and run: "stepsL (local_table cm_lbt) m (initial cm_lbt x) z"
    and final: "control z = Accept" "stepL (local_table cm_lbt) z = None" "result z = y"
    unfolding cm_lbt_def by (rule grammar_time[OF markdown_certified deriv])
  show ?thesis
    unfolding timeL_def acceptingL_def as_lbt_initial[OF cm_proper]
    by (intro exI[of _ m] conjI exI[of _ z]) (use bound run final in \<open>simp_all add: as_lbt_def grammar_degree_def\<close>)
qed

theorem commonmark_output:
  assumes "commonmark x y"
  shows "length y \<le> grammar_work markdown * (2 * 46000000 * (length x + 1)) ^ grammar_nesting markdown"
  using grammar_output_bound[OF markdown_certified assms[unfolded commonmark_grammar]]
  by (simp only: markdown_multiplier)

end
