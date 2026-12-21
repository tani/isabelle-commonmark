theory CM_Inline_Budget
  imports CM_Bracket_Budget CM_Emphasis_Budget CM_Lex_Budget CM_Link_Budget
begin

section \<open>The complete inline scan\<close>

lemma all_step_potential:
  "cvi_step rs q (c # cs) acc st = (q',r,ps,st') \<Longrightarrow>
    bracket_load rs r ps st' \<le> bracket_load rs (c # cs) acc st"
  by (rule step_potential[OF cvi_lex_bound close_potential[OF resolve_runs_bound read_tail_bound]])

theorem parse_inlines_bound:
  "iw_list rs (parse_inlines rs s) \<le> 16 * length s"
proof -
  let ?ps = "cvi_run rs None s [] []"
  have "iw_list rs (parse_inlines rs s) = iw_list rs (resolve_runs (rev ?ps))"
    by (simp only: parse_inlines_def cvi_merges_weight)
  also have "... \<le> pw_list rs (rev ?ps)" by (rule resolve_runs_bound)
  also have "... = pw_list rs ?ps" by simp
  also have "... \<le> bracket_load rs s [] []" by (rule scan_potential[OF all_step_potential])
  finally show ?thesis by (simp add: bracket_load_def)
qed

end
