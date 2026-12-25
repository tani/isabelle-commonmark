theory LBT_Resources
  imports Transduction
begin

lemma output_step: assumes "stepL d s = Some t" shows "length (result t) \<le> Suc (length (result s))"
 proof (cases s)
 case (Conf q l r ys)
 then show ?thesis using assms by (cases r) (auto simp: Let_def split: list.splits option.splits instruction.splits motion.splits if_splits)
qed

text \<open>The cost at issue is the number of original local transitions.
No cost is charged for the externally recorded crossing sequences.\<close>
lemma output_steps: "stepsL d k s t \<Longrightarrow> length (result t) \<le> length (result s) + k"
 by (induction rule: stepsL.induct) (auto dest: output_step)

section \<open>Space, elapsed transitions and output\<close>

theorem reachL_space:
  assumes valid: "validL M" and run: "reachL (tableL M) (initialL M x) t"
  shows "tape_size t = widthL M * (length x + 1)"
    and "alphabet_ok (statesL M) UNIV UNIV t"
proof -
  have "2 * (length x + 1) \<le> widthL M * (length x + 1)"
    by (rule mult_right_mono) (use valid in \<open>simp_all add: validL_def\<close>)
  then show "tape_size t = widthL M * (length x + 1)"
    unfolding tape_invariant[OF run] initialL_def raw_def paddingL_def
    by (simp; linarith)
  show "alphabet_ok (statesL M) UNIV UNIV t"
    by (rule local_alphabet_invariant[OF run _ initialL_alphabet[OF valid]])
      (use valid in \<open>simp add: validL_def\<close>)
qed

definition timeL where
  "timeL M x k y \<longleftrightarrow> (\<exists>t. stepsL (tableL M) k (initialL M x) t \<and>
    acceptingL M t \<and> result t = y)"

theorem computesL_time: "computesL M x y \<longleftrightarrow> (\<exists>k. timeL M x k y)"
  unfolding computesL_def timeL_def by (blast dest: reachL_stepsL stepsL_reachL)

theorem output_timeL: "timeL M x k y \<Longrightarrow> length y \<le> k"
  unfolding timeL_def by (auto dest: output_steps simp: initialL_def raw_def)

end
