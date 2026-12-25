theory Inline_Output_Bound
  imports Bracket_Budget Emphasis_Budget CommonMark_Lexical.Lexeme_Weight_Bound Link_Budget
begin

section \<open>The complete inline scan\<close>

lemma all_step_potential:
  "cvi_move rs q (c # cs) acc st (q',r,ps,st') \<Longrightarrow>
    bracket_load rs r ps st' \<le> bracket_load rs (c # cs) acc st"
  by (rule step_potential[OF cvi_lex_bound close_potential[OF resolve_runs_bound read_tail_bound]])

theorem cvi_field_bound:
  assumes "cvi_field rs s out"
  shows "iw_list rs out \<le> 16 * length s"
proof -
  obtain ps where run: "cvi_runs rs None s [] [] ps" and out: "out = cvi_merges (resolve_runs (rev ps))"
    using assms unfolding cvi_field_def by blast
  have "iw_list rs out = iw_list rs (resolve_runs (rev ps))"
    by (simp only: out cvi_merges_weight)
  also have "... \<le> pw_list rs (rev ps)" by (rule resolve_runs_bound)
  also have "... = pw_list rs ps" by simp
  also have "... \<le> bracket_load rs s [] []" by (rule scan_potential[OF all_step_potential run])
  finally show ?thesis by (simp add: bracket_load_def)
qed

end
