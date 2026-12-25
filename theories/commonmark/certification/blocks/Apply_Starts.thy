theory Apply_Starts
  imports Dispatch_Preconditions
begin

lemma bk_apply_starts:
  assumes free: "bk_free s" and wf: "bc_wf (f#fs)" and floor: "2997\<le>n"
    and cap: "512*(config_weight (BCfg (f#fs) BLNone rf)+a+1)\<le>n"
    and opens: "length os \<le> a" and payload: "length (leaf_payload t l)\<le>a"
    and run: "length (leaf_run t)\<le>a" and valid: "term_valid t"
    and ok: "list_all bc_open_ok os"
    and terminal: "\<And>g gs. length (g#gs)\<le>n \<Longrightarrow>
      64*(config_weight (BCfg (g#gs) BLNone rf)+length (leaf_payload t l)+1)\<le>n \<Longrightarrow>
      derives n (bk_apply_term (leaf_view t))
        ((bk_cfg s (BCfg (g#gs) BLNone rf))(BkLine:=bk_ink (leaf_payload t l),BkTag:=bk_ink (rev (leaf_run t)))) []
        ((bk_cfg s (bc_term_eff t l (BCfg (g#gs) BLNone rf)))(BkLine:=[],BkTag:=[]))"
  shows "derives n (bk_record ;; bk_apply_term (leaf_view t) ;; bk_gap False)
    (bk_new (bk_cfg s (BCfg (f#fs) BLNone rf)) os t l) []
    (bk_cfg s (bc_flag False (bc_term_eff t l (BCfg (bc_push os (bc_mark f#fs)) BLNone rf))))"
proof -
  let ?F = "bc_push os (bc_mark f#fs)"
  let ?c = "BCfg (f#fs) BLNone rf"
  let ?p = "BCfg ?F BLNone rf"
  let ?u = "s(BkLine:=bk_ink (leaf_payload t l), BkTag:=bk_ink (rev (leaf_run t)))"
  have fw: "frames_weight (f#fs) \<le> config_weight ?c" by (simp add: config_weight_def)
  have fl: "length (f#fs) \<le> Suc (frames_weight (f#fs))" by (rule wf_frames_weight[OF wf])
  have size: "length (f#fs) + 2 * length os \<le> n" using cap opens fw fl by (simp add: distrib_left; linarith)
  have bound: "7 * frames_weight (f#fs) + 2 * length os \<le> n" using cap opens fw by (simp add: distrib_left; linarith)
  have pushed: "length ?F \<le> n" using bk_push_size[of "bc_mark f#fs" os] size by simp
  have ne: "?F \<noteq> []" using bk_push_size[of "bc_mark f#fs" os] by auto
  obtain g gs where F: "?F = g#gs" using ne by (cases ?F) auto
  have weight: "config_weight ?p \<le> config_weight ?c + 2 * length os"
    using bc_push_budget[of os "bc_mark f#fs"] by (simp add: config_weight_def; linarith)
  have cap2: "64*(config_weight ?p + length (leaf_payload t l)+1) \<le> n"
    using weight cap opens payload by (simp add: distrib_left; linarith)
  have recorded: "derives n bk_record (bk_new (bk_cfg s ?c) os t l) []
      ((bk_cfg s ?p)(BkLine:=bk_ink (leaf_payload t l),BkTag:=bk_ink (rev (leaf_run t))))"
  proof -
    note r = bk_record_derives[where s="?u" and f=f and fs=fs and rf=rf and os=os and n=n, OF ok size bound]
    have x: "(bk_cfg ?u ?c)(BkOpens := bk_starts os) = bk_new (bk_cfg s ?c) os t l"
      by (rule ext; simp add: bk_cfg_def bk_leaf_def bk_base_def bk_new_def)
    have y: "(bk_cfg ?u ?p)(BkOpens := []) = (bk_cfg s ?p)(BkLine:=bk_ink (leaf_payload t l),BkTag:=bk_ink (rev (leaf_run t)))"
      by (rule ext; use bk_free_rows(7)[OF free] in \<open>simp add: bk_cfg_def bk_leaf_def bk_base_def\<close>)
    show ?thesis using r unfolding x y .
  qed
  have effect: "derives n (bk_apply_term (leaf_view t))
      ((bk_cfg s ?p)(BkLine:=bk_ink (leaf_payload t l),BkTag:=bk_ink (rev (leaf_run t)))) []
      ((bk_cfg s (bc_term_eff t l ?p))(BkLine:=[],BkTag:=[]))"
    using terminal[of g gs] pushed cap2 by (simp only: F)
  have clean: "bk_clean s" by (rule bk_free_rows(1)[OF free])
  have depth: "length (bfs (bc_term_eff t l ?p)) \<le> n" using pushed bk_term_depth[of t l ?p] by simp
  have cleared: "(bk_cfg s (bc_term_eff t l ?p))(BkLine:=[],BkTag:=[]) = bk_cfg s (bc_term_eff t l ?p)"
    by (rule ext; use bk_free_rows(2,3)[OF free] in \<open>simp add: bk_cfg_def bk_leaf_def bk_base_def\<close>)
  have gap: "derives n (bk_gap False) (bk_cfg s (bc_term_eff t l ?p)) []
      (bk_cfg s (bc_flag False (bc_term_eff t l ?p)))" by (rule bk_gap_derives[OF clean depth])
  show ?thesis using derives_seq0[OF recorded derives_seq0[OF effect[unfolded cleared] gap]] .
qed 

end
