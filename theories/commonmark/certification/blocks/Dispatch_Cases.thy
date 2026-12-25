theory Dispatch_Cases
  imports Setext_Dispatch Join_Line Apply_Starts Opening_Bounds Open_Line
begin

lemma bk_top_gap:
  "(peek (bk_cfg s c) BkFrames \<noteq> Some (BkFr FSQuote)) = bc_top_gap c"
  unfolding bc_top_gap_def peek_def bk_cfg_def bk_leaf_def bk_base_def fr_sums_def
  by (cases "bfs c"; simp split: bc_frame.splits)

lemma bk_close_facts:
  assumes wf: "bc_wf (bfs c)" and lo: "0<j" and hi: "j\<le>length (bfs c)"
  shows "bc_wf (bfs (bc_close_to j c))" "length (bfs (bc_close_to j c))=j" "blf (bc_close_to j c)=BLNone"
proof -
  obtain fs lf rf where c: "c=BCfg fs lf rf" by (cases c)
  have a: "bc_wf fs" "1\<le>j" "j\<le>length fs" using wf lo hi by (simp_all add: c)
  show "bc_wf (bfs (bc_close_to j c))" unfolding c by (rule bc_close_wf[OF a])
  show "length (bfs (bc_close_to j c))=j" unfolding c by (rule bc_close_length[OF a])
  show "blf (bc_close_to j c)=BLNone" unfolding c by (rule bc_close_none[OF a])
qed

context bk_machine
begin

lemma bk_blank_derives:
  assumes ready: "bk_ready n s c j xs"
  shows "derives n bk_blank (bk_split s c j) [] (bk_cfg s (bc_flag (bc_top_gap (bc_close_to j c)) (bc_close_to j c)))"
proof -
  note a = bk_readyD[OF ready]
  note rejoin = bk_join_derives[OF a(1,5,11)]
  note shut = bk_close_derives[OF a(9) bk_free_rows(6)[OF a(1)] a(2,4,5,11,7,14,6)]
  have size: "length (bfs (bc_close_to j c)) \<le> n" using bk_close_facts(2)[OF a(2,4,5)] a(5,11) by simp
  show ?thesis unfolding bk_blank_def
    by (rule derives_seq0[OF rejoin derives_seq0[OF shut]], rule derives.inspect, subst bk_top_gap, rule bk_gap_derives[OF a(9) size])
qed

lemma bk_lazy_derives:
  assumes ready: "bk_ready n s (BCfg fs (BLPara ls) rf) j (snd l)"
  shows "derives n bk_lazy ((bk_split s (BCfg fs (BLPara ls) rf) j)(BkLine:=bk_ink (bc_rest l))) []
     (bk_cfg s (bc_flag False (BCfg fs (BLPara (bc_rest l#ls)) rf)))"
proof -
  note a = bk_readyD[OF ready]
  note rejoin = bk_forget_cut_derives[OF a(1,5,11), where xs="bk_ink (bc_rest l)"]
  have len: "length (bc_rest l) \<le> source_capacity (snd l)"
    using source_capacity_length[of "bc_rest l"] bc_rest_capacity[of l] by linarith
  have cap: "64*(leaf_weight (BLPara ls) + length (bc_rest l) + 1) \<le> n"
    using a(8) len by (simp only: config_weight_def bc_cfg.sel distrib_left; linarith)
  have step: "derives n bk_carry ((bk_cfg s (BCfg fs (BLPara ls) rf))(BkLine:=bk_ink (bc_rest l))) []
      (bk_cfg s (BCfg fs (BLPara (bc_rest l#ls)) rf))"
    using bk_carry_derives[OF a(9) _ cap, where fs=fs and rf=rf] by (simp add: bk_cfg_clear_line[OF a(1)])
  show ?thesis unfolding bk_lazy_def by (rule derives_seq0[OF rejoin derives_seq0[OF step]], rule bk_gap_derives[OF a(9)])
    (use a(11) in simp)
qed

lemma bk_start_derives:
  assumes ready: "bk_ready n s c j (snd l)" and chain: "bc_chain [] ip it l = (os,t,z)"
  shows "derives n (bk_start (leaf_view t)) (bk_new (bk_split s c j) (rev os) t z) []
      (bk_cfg s (bc_start c j (rev os) t z))"
proof -
  note a = bk_readyD[OF ready]
  let ?k = "bc_keep (bfs c) j (rev os)"
  let ?d = "bc_close_to ?k c"
  have lo: "0<?k" and hi: "?k\<le>length (bfs c)" using bc_keep_bounds[OF a(2) _ a(5), of "rev os"] a(4) by simp_all
  note join = bk_join_keep_derives[OF a(1,2,4,5,11), where os="rev os" and t=t and l=z]
  let ?s = "bk_new s (rev os) t z"
  have clean: "bk_clean ?s" and debt: "?s BkDebt=[]" using a(1) by (simp_all add: bk_new_def bk_free_def bk_clean_def)
  have eq: "bk_cfg ?s y = bk_new (bk_cfg s y) (rev os) t z" for y
    by (rule ext; simp add: bk_cfg_def bk_base_def bk_leaf_def bk_new_def)
  have cut: "bk_debt ?s c ?k = bk_new (bk_debt s c ?k) (rev os) t z"
    by (rule ext; simp add: bk_debt_def eq bk_new_def bk_cfg_def bk_base_def bk_leaf_def)
  note shut = bk_close_derives[OF clean debt a(2) lo hi a(11,7,14,6), unfolded cut eq]
  note d = bk_close_facts[OF a(2) lo hi]
  obtain f fs rf where form: "?d=BCfg (f#fs) BLNone rf"
    using d(3) bc_wf_nonempty[OF d(1)] by (cases ?d; case_tac x1; auto)
  have wf: "bc_wf (f#fs)" using d(1) by (simp only: form bc_cfg.sel)
  have cap: "512*(config_weight (BCfg (f#fs) BLNone rf)+source_capacity (snd l)+1)\<le>n"
    using a(8) bc_close_to_budget[of ?k c] by (simp only: form distrib_left; linarith)
  have ops: "length (rev os) \<le> source_capacity (snd l)" and p: "length (leaf_payload t z)\<le>source_capacity (snd l)"
    and w: "length (leaf_run t)\<le>source_capacity (snd l)" using bk_chain_sizes[OF chain] by simp_all
  have wt: "length (leaf_run t)\<le>n" using w a(8) by (simp add: distrib_left; linarith)
  obtain ip' where valid: "final_leaf ip' z = t" using chain_terminal[OF chain] by blast
  have tv: "term_valid t" using final_term_valid[of ip' z] by (simp only: valid)
  have endp: "derives n (bk_record ;; bk_apply_term (leaf_view t) ;; bk_gap False) (bk_new (bk_cfg s ?d) (rev os) t z) []
      (bk_cfg s (bc_start c j (rev os) t z))"
    unfolding bc_start_def form bc_cfg.case list.case
    by (rule bk_apply_starts[OF a(1) wf a(7) cap ops p w tv bc_chain_forward_ok[OF chain]],
        rule terminal[OF a(9,7) _ _ wt tv], assumption+)
  show ?thesis unfolding bk_start_def by (rule derives_seq0[OF join derives_seq0[OF shut endp]])
qed

end

end
