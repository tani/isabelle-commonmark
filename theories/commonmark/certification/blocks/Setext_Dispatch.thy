theory Setext_Dispatch
  imports Block_Closing
begin

section \<open>Committing a heading after successful setext lookahead\<close>

lemma bk_cfg_clear_line:
  "bk_free s \<Longrightarrow> (bk_cfg s c)(BkLine:=[]) = bk_cfg s c"
  by (rule ext; simp add: bk_cfg_def bk_leaf_def bk_base_def bk_free_def)

lemma bk_underline_exact:
  assumes ready: "bk_ready n s (BCfg fs lf rf) j xs"
  shows "observes n (if j=length fs \<and> bc_is_para lf then bk_setext (bk_col col xs) else answer None)
    ((bk_split s (BCfg fs lf rf) j)(BkLine:=bk_ink xs))
    (map_option fst (bc_underlined lf (j=length fs) (col,xs)))"
proof (cases "j=length fs \<and> bc_is_para lf")
  case False then show ?thesis by (cases lf; simp add: bc_is_para_def bc_underlined_def immediate)
next
  case True
  obtain ls where ll: "lf=BLPara ls" using True by (cases lf; simp add: bc_is_para_def)
  note a = bk_readyD[OF ready]
  let ?s = "(bk_split s (BCfg fs lf rf) j)(BkLine:=bk_ink xs)"
  have clean: "bk_clean ?s" using a(9) by (simp add: bk_clean_def bk_split_def bk_cfg_def bk_base_def bk_leaf_def)
  have body: "?s BkBody = bk_ink (rev (bc_lines ls))" by (simp add: ll bk_split_def bk_cfg_def bk_leaf_def)
  have size: "line_budget ls \<le> n" using a(14) by (simp add: config_weight_def ll distrib_left; linarith)
  have obs: "observes n (bk_setext (bk_col col xs)) ?s
      (map_option fst (bc_underlined (BLPara ls) True (bk_col col xs,xs)))"
    by (rule bk_setext_observes[OF a(10) size clean body _ a(13)]) simp
  have full: "j=length fs" using True by simp
  show ?thesis
  proof (cases "xs=[]")
    case True then show ?thesis using obs by (simp add: bc_underlined_def bc_blank_def ll full bc_is_para_def)
  next
    case False
    have eq: "bk_setext (bk_col col xs) = bk_setext col"
      by (simp add: False bk_setext_def Setext_Underline.underline_probe_def)
    have other: "observes n (bk_setext col) ?s (map_option fst (bc_underlined (BLPara ls) True (col,xs)))"
      by (rule bk_setext_observes[OF a(10) size clean body _ a(13)]) simp
    show ?thesis using other by (simp add: eq ll full bc_is_para_def)
  qed
qed

context bk_machine
begin

lemma bk_heading_line_derives:
  assumes ready: "bk_ready n s (BCfg fs lf rf) j xs"
    and hit: "bc_underlined lf (j=length fs) (col,xs) = Some (h,r,ds)"
  shows "derives n (bk_heading_line h) ((bk_split s (BCfg fs lf rf) j)(BkLine:=bk_ink xs)) []
    (bk_cfg s (bc_general (BCfg fs lf rf) j (col,xs)))"
proof -
  note a = bk_readyD[OF ready]
  obtain ls where lf: "lf=BLPara ls" using hit by (cases lf; simp add: bc_underlined_def)
  have full: "j=length fs" and defs: "read_defs (bc_ptext ls)=(ds,r)" and body: "r\<noteq>[]"
    using hit unfolding lf by (auto simp: bc_underlined_def split: option.splits if_splits prod.splits)
  obtain f gs where fs: "fs=f#gs" using a(15) by (cases fs; simp)
  let ?c = "BCfg fs lf rf"
  let ?u = "BCfg (bc_add (Heading h r) f # gs) BLNone (rev ds@rf)"
  have split: "bk_split s ?c j = bk_cfg s ?c" using bk_split_full[OF a(1), of ?c] full by simp
  have clear: "derives n (clear_stack BkLine) ((bk_split s ?c j)(BkLine:=bk_ink xs)) [] (bk_cfg s ?c)"
    using clear_stack_derives[where s="(bk_cfg s ?c)(BkLine:=bk_ink xs)" and n=n and i=BkLine]
    by (simp only: split fun_upd_upd bk_cfg_clear_line[OF a(1)])
  have len: "length (f#gs)\<le>n" using a(11) by (simp add: fs)
  have run: "derives n (bk_para_finish (Some (scalar_of h))) (bk_cfg s ?c) [] (bk_cfg s ?u)"
    using para[OF a(9,7) len a(14)[unfolded fs lf] defs, where h="Some h"] by (simp add: body fs lf)
  have last: "derives n (bk_gap False) (bk_cfg s ?u) [] (bk_cfg s (bc_flag False ?u))"
    by (rule bk_gap_derives[OF a(9)]) (use len in simp)
  have eq: "bc_general ?c j (col,xs) = bc_flag False ?u"
    by (simp only: bc_general_def bc_cfg.case Let_def hit option.case prod.case, simp add: fs)
  show ?thesis unfolding eq bk_heading_line_def by (rule derives_seq0[OF clear derives_seq0[OF run last]])
qed

end

end
