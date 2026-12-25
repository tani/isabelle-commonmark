theory Certification_By_Execution
  imports Depth_Hierarchy Unary_Automata RTG.Grammar_Execution
begin

section \<open>A finite counterexample criterion for certification\<close>

lemma cap_arithmetic:
  fixes n k c :: nat
  assumes "3*(n+1) \<le> c" "k \<le> c-2"
  shows "max n k + 2 \<le> c"
proof -
  have room: "2 \<le> c" using assms(1) by arith
  have n: "n \<le> c-2" unfolding le_diff_conv2[OF room] using assms(1) by arith
  show ?thesis using max.boundedI[OF n assms(2)] unfolding le_diff_conv2[OF room] .
qed

theorem certification_by_execution:
  fixes G :: "('v,'i,'a,'inp,'out) grammar"
  shows "certified G \<longleftrightarrow> (\<forall>x. execute G x \<noteq> None)"
proof
  show "certified G \<Longrightarrow> \<forall>x. execute G x \<noteq> None" using execute_total by fastforce
next
  assume every: "\<forall>x. execute G x \<noteq> None"
  have wf: "well_formed G" using every[rule_format, of "[]"] by (cases "well_formed G") (simp_all add: execute_def)
  show "certified G" unfolding certified_def
  proof (intro conjI allI wf)
    fix xs :: "'inp list"
    let ?B = "multiplier G * (length xs + 1) - 2"
    obtain y t k where run: "evaluate ?B (start_phrase G) (input_attributes G xs) = Some (y,t,k)"
      using every[rule_format, of xs] by (auto simp: execute_def split: option.splits prod.splits if_splits)
    have size: "3 \<le> multiplier G" using wf by (simp add: well_formed_def)
    have len: "3 * (length xs + 1) \<le> multiplier G * (length xs + 1)"
      by (rule mult_right_mono[OF size]) simp
    have tr: "translates G xs y (max (length xs) k)"
      unfolding translates_def start_expansion using wf evaluate_sound(1)[OF run] by blast
    have bound: "max (length xs) k + 2 \<le> multiplier G * (length xs + 1)"
      by (rule cap_arithmetic[OF len evaluate_sound(2)[OF run]])
    show "\<exists>ys b. translates G xs ys b \<and> b + 2 \<le> multiplier G * (length xs + 1)"
      using tr bound by blast
  qed
qed

ML \<open>
  val checked = @{thms subset_certified subset_function subset_depth subset_minimal
    depth_hierarchy sparse_reflection visible_prefix periodic_dfa factorial_dfa factorial_reflection certification_by_execution}
  val _ = if null (Thm_Deps.all_oracles checked) andalso forall (null o Thm.hyps_of) checked
          then () else error "Unexpected proof dependency"
\<close>
end
