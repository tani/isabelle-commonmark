theory Resource_Bounds
  imports Output_Length Single_Pass_Memory
    CommonMark_Lower.Inverse_Image
    CommonMark_Emphasis.Emphasis_CommonMark_Bound
    CommonMark_Depth.Markdown_Depth
begin

section \<open>Upper and lower bounds for CommonMark side by side\<close>

text \<open>Two resources are settled up to constants: output length has order two
  and the memory of a single pass has order one. On one tape, the time of
  the same machine model lies between order two and order five; the lower
  bound already holds for outputs of length at most 3N. Nothing here bounds
  the workspace of a machine that may reread its input.\<close>

theorem one_tape_time_window:
  "(\<forall>x. \<exists>k. timeL (as_lbt cm_lbt) x k (convert x) \<and>
      k \<le> grammar_coefficient markdown * (length x + 1)^5) \<and>
   (\<forall>M::('q,'t,scalar,scalar) lbt. validL M \<longrightarrow> (\<forall>x y. computesL M x y \<longleftrightarrow> commonmark x y) \<longrightarrow>
      (\<exists>C K. \<forall>N\<ge>K. \<exists>x t. length x = N \<and> length (convert x) \<le> 3*N \<and>
         timeL M x t (convert x) \<and> N^2 \<le> C*t))"
proof (intro conjI allI impI)
  fix x show "\<exists>k. timeL (as_lbt cm_lbt) x k (convert x) \<and>
      k \<le> grammar_coefficient markdown * (length x + 1)^5"
    using commonmark_one_tape_time by blast
next
  fix M :: "('q,'t,scalar,scalar) lbt"
  assume v: "validL M" and spec: "\<forall>x y. computesL M x y \<longleftrightarrow> commonmark x y"
  show "\<exists>C K. \<forall>N\<ge>K. \<exists>x t. length x = N \<and> length (convert x) \<le> 3*N \<and>
      timeL M x t (convert x) \<and> N^2 \<le> C*t"
    using commonmark_quadratic[OF v spec[rule_format]] by blast
qed

ML \<open>
  val verified = @{thms output_quadratic_upper output_length_tight single_pass_lower
    single_pass_upper one_tape_time_window inverse_separation_spec regular_observation_spec}
  val _ = if null (Thm_Deps.all_oracles verified) andalso forall (null o Thm.hyps_of) verified
          then () else error "Unexpected proof dependency"
\<close>
end
