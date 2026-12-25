theory Block_Pass
  imports General_Dispatch Effect_Dispatch Accept_Line Block_EOF_Correct
    Paragraph_Finish_Correct Literal_Finish_Correct Leaf_Tag_Apply_Correct CommonMark_Frames.Block_Value_Ranges
begin

section \<open>Discharging all leaf contracts\<close>

lemma block_machine: "bk_machine n"
  by unfold_locales
    (rule bk_para_finish_derives, assumption+, rule bk_literal_finish_derives, assumption+,
      rule bk_apply_term_derives, assumption+)

section \<open>A whole line from the normalized input stream\<close>

lemma bk_line_derives:
  assumes inv: "line_inv c" and width: "length (bk_run (blf c)) \<le> n"
    and floor: "2997\<le>n" and cap: "512*(config_weight c + source_capacity line + 1) \<le> n"
  shows "\<exists>c'. bc_step c line c' \<and>
    derives n bk_line ((bk_cfg (bk_idle ts) c)(BkLine:=bk_ink line)) [] (bk_cfg (bk_idle ts) c')"
proof -
  obtain fs lf rf where c: "c=BCfg fs lf rf" by (cases c)
  obtain j col xs where parse: "bc_matchl (rev fs) lf (0,line)=(j,(col,xs))"
    by (cases "bc_matchl (rev fs) lf (0,line)") auto
  have wf': "bc_wf fs" using inv by (simp add: c line_inv_def)
  have wf: "bc_wf (bfs c)" and ok: "cfg_ok c" using inv by (simp_all add: line_inv_def)
  have bounds: "0<j" "j\<le>length fs" using bc_match_bounds[OF wf' parse] by simp_all
  have rem: "source_capacity xs \<le> source_capacity line" using bc_matchl_capacity[OF parse] by simp
  have le: "512*(config_weight c + source_capacity xs + 1) \<le> n" using cap rem by (simp only: distrib_left; linarith)
  have ready: "bk_ready n (bk_idle ts) (BCfg fs lf rf) j xs"
    unfolding c[symmetric] bk_ready_def
    using bounds width le wf ok floor by (simp add: c)
  note d = bk_readyD[OF ready]
  have input: "indent_weight line \<le> n" using cap by (simp add: source_capacity_def indent_weight_def distrib_left; linarith)
  have frames: "list_all bc_frame_ok (bfs c)" using ok by (simp add: cfg_ok_def)
  obtain c' where step: "bc_step (BCfg fs lf rf) line c'"
    and dispatch_run: "derives n (bk_dispatch (bk_col col xs) (j=length fs))
      ((bk_split (bk_idle ts) (BCfg fs lf rf) j)(BkLine:=bk_ink xs)) []
      (bk_cfg (bk_idle ts) c')"
    using bk_dispatch_derives[OF ready parse bk_machine.bk_general_derives[OF block_machine ready]
        bk_machine.bk_finish_derives[OF block_machine]] by blast
  have "derives n bk_line ((bk_cfg (bk_idle ts) (BCfg fs lf rf))(BkLine:=bk_ink line)) []
      (bk_cfg (bk_idle ts) c')"
    unfolding bk_line_def
    by (rule bk_accept_line_derives[where j=j and col=col and xs=xs, OF d(1,10,11) frames[unfolded c] input])
       (use parse bounds dispatch_run in \<open>simp_all only: bc_cfg.sel\<close>)
  then show ?thesis using step by (auto simp: c)
qed

lemma block_pass_exists:
  assumes budget: "65536 * (line_budget ls + 1) \<le> n"
  obtains c xb xr where "bc_run bc_init ls c" "line_inv c" "config_weight c \<le> 40 * line_budget ls"
    "bc_close_to 1 c = BCfg [BFDoc xb] BLNone xr"
    "derives n (bk_stream ;; bk_eof) ((\<lambda>_.[])(BkStream:=rev (map BkToken (tokens_of_lines ls)))) []
      (bk_result (rev (outline_beams (rev xb))) (rev (ref_tape (rev xr))))"
proof -
  obtain c where run: "bc_run bc_init ls c" and inv: "line_inv c"
    and weight: "config_weight c \<le> 40 * line_budget ls" and width: "length (bk_run (blf c)) \<le> n"
    and stream: "derives n bk_stream ((\<lambda>_.[])(BkStream:=rev (map BkToken (tokens_of_lines ls)))) []
      (bk_cfg (bk_idle []) c)"
    using bk_stream_derives[OF budget bk_line_derives] by blast
  obtain xb xr where eof: "bc_close_to 1 c = BCfg [BFDoc xb] BLNone xr"
    and der: "derives n bk_eof (bk_cfg (bk_idle []) c) []
      (bk_result (rev (outline_beams (rev xb))) (rev (ref_tape (rev xr))))"
    using bk_machine.bk_eof_derives[OF block_machine budget inv weight width] by blast
  show thesis by (rule that[OF run inv weight eof derives_seq0[OF stream der]])
qed

theorem block_certificate:
  assumes budget: "65536 * (line_budget ls + 1) \<le> n"
  obtains bs rs where
    "derives n (bk_stream ;; bk_eof) ((\<lambda>_.[])(BkStream:=rev (map BkToken (tokens_of_lines ls)))) []
      (bk_result (rev (outline_beams bs)) (rev (ref_tape rs)))"
    "outline_weight bs + reference_weight rs \<le> 40 * line_budget ls"
    "cvr_ok_blocks bs" "list_all ordered_ok bs"
proof -
  obtain c xb xr where inv: "line_inv c" and weight: "config_weight c \<le> 40 * line_budget ls"
    and eof: "bc_close_to 1 c = BCfg [BFDoc xb] BLNone xr"
    and der: "derives n (bk_stream ;; bk_eof) ((\<lambda>_.[])(BkStream:=rev (map BkToken (tokens_of_lines ls)))) []
      (bk_result (rev (outline_beams (rev xb))) (rev (ref_tape (rev xr))))"
    by (rule block_pass_exists[OF budget])
  show thesis
    by (rule that[OF der _ bc_eof_sound(1)[OF eof line_invD(3)[OF inv]]
        bc_eof_sound(2)[OF eof line_invD(3)[OF inv]]])
       (use bc_eof_weight[OF eof] weight in simp)
qed

theorem block_certificate_normalized:
  assumes budget: "65536 * (length xs + 2) \<le> n"
  obtains bs rs where
    "derives n (bk_stream ;; bk_eof) ((\<lambda>_.[])(BkStream:=rev (map BkToken (tokens_of_lines (normalize xs))))) []
      (bk_result (rev (outline_beams bs)) (rev (ref_tape rs)))"
    "outline_weight bs + reference_weight rs \<le> 40 * (length xs + 1)"
    "cvr_ok_blocks bs" "list_all ordered_ok bs"
proof -
  have "65536 * (line_budget (normalize xs) + 1) \<le> n"
    using budget normalize_budget[of xs] by (simp add: algebra_simps; linarith)
  from block_certificate[OF this] obtain bs rs where
    d: "derives n (bk_stream ;; bk_eof) ((\<lambda>_.[])(BkStream:=rev (map BkToken (tokens_of_lines (normalize xs))))) []
      (bk_result (rev (outline_beams bs)) (rev (ref_tape rs)))"
    and w: "outline_weight bs + reference_weight rs \<le> 40 * line_budget (normalize xs)"
    and v1: "cvr_ok_blocks bs" and v2: "list_all ordered_ok bs" by blast
  have "40 * line_budget (normalize xs) \<le> 40 * (length xs + 1)"
    by (rule mult_le_mono2[OF normalize_budget])
  then show thesis by (rule that[OF d order_trans[OF w] v1 v2])
qed

end
