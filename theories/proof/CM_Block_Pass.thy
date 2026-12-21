theory CM_Block_Pass
  imports CM_Block_General CM_Effect_Dispatch CM_Accept_Line_Agreement CM_Block_EOF_Agreement
    CM_Para_Finish_Agreement CM_Literal_Finish_Agreement CM_Terminal_Apply_Agreement
begin

section \<open>Discharging all leaf contracts\<close>

lemma block_machine: "bk_machine n"
  by unfold_locales
    (rule bk_para_finish_runs, assumption+, rule bk_literal_finish_runs, assumption+,
      rule bk_apply_term_runs, assumption+)

section \<open>A whole line from the normalized input stream\<close>

lemma bk_line_runs:
  assumes wf: "bc_wf (bfs c)" and ok: "cfg_ok c" and width: "length (bk_run (blf c)) \<le> n"
    and floor: "2997\<le>n" and cap: "512*(config_weight c + source_capacity line + 1) \<le> n"
  shows "runs n bk_line ((bk_cfg (bk_idle ts) c)(BkLine:=bk_ink line)) [] (bk_cfg (bk_idle ts) (bc_line c line))"
proof -
  obtain fs lf rf where c: "c=BCfg fs lf rf" by (cases c)
  obtain j col xs where parse: "bc_matchl (rev fs) lf (0,line)=(j,(col,xs))"
    by (cases "bc_matchl (rev fs) lf (0,line)") auto
  have wf': "bc_wf fs" using wf by (simp add: c)
  have bounds: "0<j" "j\<le>length fs" using bc_match_bounds[OF wf' parse] by simp_all
  have rem: "source_capacity xs \<le> source_capacity line" using bc_matchl_capacity[OF parse] by simp
  have le: "512*(config_weight c + source_capacity xs + 1) \<le> n" using cap rem by (simp only: distrib_left; linarith)
  have ready: "bk_ready n (bk_idle ts) (BCfg fs lf rf) j xs"
    unfolding c[symmetric] bk_ready_def
    using bounds width le wf ok floor by (simp add: c)
  note d = bk_readyD[OF ready]
  have input: "indent_weight line \<le> n" using cap by (simp add: source_capacity_def indent_weight_def distrib_left; linarith)
  have frames: "list_all bc_frame_ok (bfs c)" using ok by (simp add: cfg_ok_def)
  have dispatch_run: "runs n (bk_dispatch (bk_col col xs) (j=length fs))
      ((bk_split (bk_idle ts) (BCfg fs lf rf) j)(BkLine:=bk_ink xs)) []
      (bk_cfg (bk_idle ts) (bc_line (BCfg fs lf rf) line))"
    by (rule bk_dispatch_runs[OF ready parse bk_machine.general[OF block_machine ready]],
        rule bk_machine.finish[OF block_machine], assumption+)
  show ?thesis unfolding bk_line_def c
    apply (rule bk_accept_line_runs[where j=j and col=col and xs=xs, OF d(1,10,11) frames[unfolded c] input])
    using parse bounds dispatch_run by (simp_all only: bc_cfg.sel)
qed

theorem block_pass_runs:
  assumes budget: "65536*(line_budget ls+1) \<le> n" and result: "read_blocks ls = (bs,rs)"
  shows "runs n (bk_stream ;; bk_eof) ((\<lambda>_.[])(BkStream:=rev (map BkToken (tokens_of_lines ls)))) []
      (bk_result (rev (outline_beams bs)) (rev (ref_tape rs)))"
  by (rule runs_seq0[OF bk_stream_runs[OF budget bk_line_runs] bk_machine.bk_eof_runs[OF block_machine budget result]])

end
