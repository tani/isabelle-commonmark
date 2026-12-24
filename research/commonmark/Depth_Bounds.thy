theory Depth_Bounds imports CommonMark.CommonMark begin

section \<open>Syntax-directed upper bounds on loop nesting\<close>

text \<open>A bound predicate on phrases avoids reasoning about the maximum over
  all possible lookahead values: it is definitional on the constructors and
  tracks a decrementing budget through @{const Repeat}.\<close>

primrec nesting_le :: "nat \<Rightarrow> (('i,'a,'out) phrase) \<Rightarrow> bool" where
  "nesting_le k Silent = True"
| "nesting_le k (Store i a) = True"
| "nesting_le k (Discard i) = True"
| "nesting_le k (Yield c) = True"
| "nesting_le k (p ;; q) = (nesting_le k p \<and> nesting_le k q)"
| "nesting_le k (Predict f) = (\<forall>v. nesting_le k (f v))"
| "nesting_le k (Repeat R g p) = (0 < k \<and> nesting_le (k - 1) p)"

lemma nesting_le_follow [simp]: "nesting_le k (p ;; q) = (nesting_le k p \<and> nesting_le k q)" by simp
lemma nesting_le_predict [simp]: "nesting_le k (Predict f) = (\<forall>v. nesting_le k (f v))" by simp
lemma nesting_le_repeat [simp]: "nesting_le k (Repeat R g p) = (0 < k \<and> nesting_le (k - 1) p)" by simp
lemma nesting_le_predI [intro]: "(\<And>v. nesting_le k (f v)) \<Longrightarrow> nesting_le k (Predict f)" by simp

lemma nesting_le_mono: "nesting_le a p \<Longrightarrow> a \<le> b \<Longrightarrow> nesting_le b p"
proof (induction p arbitrary: a b)
  case Silent show ?case by simp
next case (Store i x) show ?case by simp
next case (Discard i) show ?case by simp
next case (Yield c) show ?case by simp
next
  case (Follow p q)
  have "nesting_le b p" using Follow.prems Follow.IH(1)[of a b] by simp
  moreover have "nesting_le b q" using Follow.prems Follow.IH(2)[of a b] by simp
  ultimately show ?case by simp
next
  case (Predict f)
  have hle: "a \<le> b" using Predict.prems by simp
  have hf: "nesting_le b (f v)" for v
    using Predict.prems Predict.IH[of "f v" a b] hle by auto
  show ?case using hf by simp
next
  case (Repeat R g p)
  have pos: "0 < a" and body: "nesting_le (a - 1) p" and le: "a \<le> b"
    using Repeat.prems by simp_all
  have posb: "0 < b" using pos le by simp
  have diff: "a - 1 \<le> b - 1" using pos le by (simp add: le_diff_conv2)
  show ?case using Repeat.IH[of "a - 1" "b - 1"] posb body diff by simp
qed

lemma nesting_le_nesting: "nesting_le k p \<Longrightarrow> phrase_nesting p \<le> k"
proof (induction p arbitrary: k)
  case Silent show ?case by simp
next case (Store i a) show ?case by simp
next case (Discard i) show ?case by simp
next case (Yield c) show ?case by simp
next
  case (Follow p q) then show ?case by simp
next
  case (Predict f)
  have b: "\<And>v. phrase_nesting (f v) \<le> k" using Predict.prems Predict.IH by auto
  have sub: "range (\<lambda>v. phrase_nesting (f v)) \<subseteq> {0..k}" using b by auto
  have fin: "finite (range (\<lambda>v. phrase_nesting (f v)))" using sub by (rule finite_subset) simp
  have ne: "range (\<lambda>v. phrase_nesting (f v)) \<noteq> {}"
    by (auto intro: exI[of _ "\<lambda>_. (None :: 'a list option)"])
  show ?case using fin ne b by (simp add: Max.boundedI)
next
  case (Repeat R g p)
  have pos: "0 < k" and body: "nesting_le (k - 1) p" using Repeat.prems by simp_all
  have ih: "phrase_nesting p \<le> k - 1" using Repeat.IH[of "k - 1"] body by simp
  have "k = Suc (k - 1)" using pos by simp
  then show ?case using ih by simp
qed

lemma nesting_le_relocate:
  "nesting_le k p \<Longrightarrow> nesting_le k (relocate f enc dec p)"
proof (induction p arbitrary: k)
  case Silent show ?case by simp
next case (Store i x) show ?case by simp
next case (Discard i) show ?case by simp
next case (Yield c) show ?case by simp
next case (Follow p q) then show ?case by simp
next case (Predict g) then show ?case by (auto intro: nesting_le_predI)
next case (Repeat R g p) then show ?case by simp
qed

named_theorems nesting_intros
lemmas nesting_relocate [nesting_intros, intro!] = nesting_le_relocate
lemmas cm_splits = option.splits list.splits sum.splits prod.splits if_splits bool.splits nat.splits
  line_token.splits bk_cell.splits page_cell.splits in_cell.splits match_sym.splits fr_sym.splits
  leaf_tag.splits chain_sym.splits open_symbol.splits piece_cell.splits ink.splits desc.splits
  ref_symbol.splits event.splits plank.splits clock_cell.splits b_cell.splits lx_letter.splits
  i_tag.splits continue_decision.splits continue_leaf.splits scan_mode.splits tag.splits gap_kind.splits
  tag_state.splits special_entry.splits special_cnt.splits special_mark.splits special_state.splits
  beam.splits residue.splits space_result.splits cut_lane.splits nesting.splits
  chain_reg.splits page_lane.splits bk_lane.splits match_lane.splits in_lane.splits e_lane.splits
  b_lane.splits lx_lane.splits clock_lane.splits span_lane.splits dd_lane.splits qd_lane.splits
  cl_lane.splits tl_lane.splits email_lane.splits bare_lane.splits lane.splits ft_lane.splits
  wrap_lane.splits rtree.splits target.splits edge.splits

lemma Frames_frame_codec_pop_frame_le [nesting_intros, intro!]: "nesting_le n (bk.pop_frame a0)"
  unfolding Block_Bank.bk.pop_frame_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros)

lemma Close_close_codec_close_frame_le [nesting_intros, intro!]: "nesting_le n (bk.close_frame a0 a1)"
  unfolding Block_Bank.bk.close_frame_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros)

lemma Close_close_codec_pay_frames_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (bk.pay_frames a0 a1 a2)"
  unfolding Block_Bank.bk.pay_frames_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Frame_Turns_bk_pay_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n Frame_Turns.bk_pay"
  unfolding Frame_Turns.bk_pay_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Trim_clear_stack_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Trim.clear_stack a0)"
  unfolding Trim.clear_stack_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Frames_frame_codec_top_update_le [nesting_intros, intro!]: "nesting_le n (bk.top_update a0 a1)"
  unfolding Block_Bank.bk.top_update_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros)

lemma Frames_frame_codec_add_top_le [nesting_intros, intro!]: "nesting_le n (bk.add_top a0)"
  unfolding Block_Bank.bk.add_top_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros)

lemma Words_pushes_le [nesting_intros, intro!]: "nesting_le n (Words.pushes a0 a1)"
  by (induction a1) (auto simp: pushes.simps intro!: nesting_intros split: cm_splits)

lemma Words_route_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Words.route a0 a1 a2)"
  unfolding Words.route_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Words_move1_le [nesting_intros, intro!]: "nesting_le n (Words.move1 a0 a1)"
  unfolding Words.move1_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros)

lemma Words_drain_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Words.drain a0 a1)"
  unfolding Words.drain_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Literal_Finish_bk_literal_body_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Literal_Finish.bk_literal_body a0)"
  unfolding Literal_Finish.bk_literal_body_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Words_scan_while_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Words.scan_while a0 a1 a2)"
  unfolding Words.scan_while_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Literal_Finish_bk_info_word_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n Literal_Finish.bk_info_word"
  unfolding Literal_Finish.bk_info_word_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Literal_Finish_bk_class_decoded_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n Literal_Finish.bk_class_decoded"
  unfolding Literal_Finish.bk_class_decoded_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Window_discard_le [nesting_intros, intro!]: "nesting_le n (Window.discard a0 a1)"
  by (induction a1) (auto simp: discard.simps intro!: nesting_intros split: cm_splits)

lemma Window_window_le [nesting_intros, intro!]: "(\<And>xs. nesting_le n (a2 xs)) \<Longrightarrow> nesting_le n (Window.window a0 a1 a2)"
proof (induction a1 arbitrary: a2)
  case 0 then show ?case by simp
next
  case (Suc m)
  have step: "nesting_le n (Window.window a0 m (\<lambda>xs. Store a0 c ;; a2 (c # xs)))" for c
    by (rule Suc.IH) (auto intro: Suc.prems split: cm_splits)
  show ?case using Suc.prems step
    by (auto simp: window.simps split: cm_splits intro: Suc.prems)
qed

lemma Entity_translate_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Entity.translate a0 a1 a2 a3)"
  unfolding Entity.translate_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Literal_Finish_bk_class_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n Literal_Finish.bk_class"
  unfolding Literal_Finish.bk_class_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Literal_Finish_bk_literal_emit_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Literal_Finish.bk_literal_emit a0 a1)"
  unfolding Literal_Finish.bk_literal_emit_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Literal_Finish_bk_literal_finish_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n Literal_Finish.bk_literal_finish"
  unfolding Literal_Finish.bk_literal_finish_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Destination_dd_undo_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Destination.dd_undo a0)"
  unfolding Destination.dd_undo_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Whitespace_shift_gap_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Whitespace.shift_gap a0 a1 a2)"
  unfolding Whitespace.shift_gap_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Closer_cl_paren_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n Closer.cl_paren"
  unfolding Closer.cl_paren_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Whitespace_eol_move_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Whitespace.eol_move a0 a1 a2)"
  unfolding Whitespace.eol_move_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Whitespace_eol_probe_le [nesting_intros, intro!]: "(\<And>x3_0. nesting_le n (a3 x3_0)) \<Longrightarrow> 1 \<le> n \<Longrightarrow> nesting_le n (Whitespace.eol_probe a0 a1 a2 a3)"
  unfolding Whitespace.eol_probe_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Closer_cl_end_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Closer.cl_end a0)"
  unfolding Closer.cl_end_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Closer_cl_plain_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Closer.cl_plain a0)"
  unfolding Closer.cl_plain_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Closer_cl_retry_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Closer.cl_retry a0)"
  unfolding Closer.cl_retry_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Quoted_qd_clean_undo_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Quoted.qd_clean_undo a0)"
  unfolding Quoted.qd_clean_undo_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Closer_cl_accept_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Closer.cl_accept a0 a1)"
  unfolding Closer.cl_accept_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Quoted_qd_clean_decide_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Quoted.qd_clean_decide a0)"
  unfolding Quoted.qd_clean_decide_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Quoted_qd_blankline_le [nesting_intros, intro!]: "nesting_le n Quoted.qd_blankline"
  unfolding Quoted.qd_blankline_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros)

lemma Quoted_qd_gap_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n Quoted.qd_gap"
  unfolding Quoted.qd_gap_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Quoted_qd_round_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n Quoted.qd_round"
  unfolding Quoted.qd_round_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Quoted_qd_clean_phrase_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n Quoted.qd_clean_phrase"
  unfolding Quoted.qd_clean_phrase_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Quoted_qd_undo_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Quoted.qd_undo a0)"
  unfolding Quoted.qd_undo_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Quoted_qd_titled_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n (Quoted.qd_titled a0)"
  unfolding Quoted.qd_titled_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Quoted_qd_settle_le [nesting_intros, intro!]: "nesting_le n Quoted.qd_settle"
  unfolding Quoted.qd_settle_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros)

lemma Quoted_qd_escape_le [nesting_intros, intro!]: "nesting_le n (Quoted.qd_escape a0)"
  unfolding Quoted.qd_escape_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros)

lemma Quoted_qd_branch_le [nesting_intros, intro!]: "nesting_le n (Quoted.qd_branch a0 a1 a2)"
  unfolding Quoted.qd_branch_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros)

lemma Quoted_qd_step_le [nesting_intros, intro!]: "nesting_le n (Quoted.qd_step a0 a1)"
  unfolding Quoted.qd_step_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros)

lemma Quoted_qd_scan_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Quoted.qd_scan a0 a1)"
  unfolding Quoted.qd_scan_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Quoted_qd_open_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Quoted.qd_open a0 a1)"
  unfolding Quoted.qd_open_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Quoted_qd_title_phrase_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n Quoted.qd_title_phrase"
  unfolding Quoted.qd_title_phrase_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Closer_cl_try_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n (Closer.cl_try a0 a1)"
  unfolding Closer.cl_try_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Closer_cl_after_gap_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n (Closer.cl_after_gap a0)"
  unfolding Closer.cl_after_gap_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Closer_closer_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n (Closer.closer a0)"
  unfolding Closer.closer_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Destination_dd_nonempty_le [nesting_intros, intro!]: "nesting_le n Destination.dd_nonempty"
  unfolding Destination.dd_nonempty_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros)

lemma Bare_bare_tidy_le [nesting_intros, intro!]: "nesting_le n Bare.bare_tidy"
  unfolding Bare.bare_tidy_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros)

lemma Bare_bare_clear_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n Bare.bare_clear"
  unfolding Bare.bare_clear_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Bare_bare_fail_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n Bare.bare_fail"
  unfolding Bare.bare_fail_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Bare_bare_escape_le [nesting_intros, intro!]: "nesting_le n Bare.bare_escape"
  unfolding Bare.bare_escape_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros)

lemma Bare_bare_step_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n Bare.bare_step"
  unfolding Bare.bare_step_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Bare_bare_loop_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n Bare.bare_loop"
  unfolding Bare.bare_loop_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Bare_bare_scan_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n Bare.bare_scan"
  unfolding Bare.bare_scan_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Destination_dd_bare_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n Destination.dd_bare"
  unfolding Destination.dd_bare_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Destination_dd_bare_part_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n (Destination.dd_bare_part a0)"
  unfolding Destination.dd_bare_part_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Quoted_qd_decide_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Quoted.qd_decide a0)"
  unfolding Quoted.qd_decide_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Quoted_qd_angle_phrase_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n Quoted.qd_angle_phrase"
  unfolding Quoted.qd_angle_phrase_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Destination_dd_angle_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n Destination.dd_angle"
  unfolding Destination.dd_angle_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Destination_dd_dest_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n (Destination.dd_dest a0)"
  unfolding Destination.dd_dest_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Tail_tl_core_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n (Tail.tl_core a0 a1)"
  unfolding Tail.tl_core_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Tail_tl_finish_le [nesting_intros, intro!]: "nesting_le n a1 \<Longrightarrow> 2 \<le> n \<Longrightarrow> nesting_le n (Tail.tl_finish a0 a1 a2)"
  unfolding Tail.tl_finish_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Tail_tl_after_gap_le [nesting_intros, intro!]: "nesting_le n a1 \<Longrightarrow> 2 \<le> n \<Longrightarrow> nesting_le n (Tail.tl_after_gap a0 a1)"
  unfolding Tail.tl_after_gap_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Tail_tl_def_body_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n (Tail.tl_def_body a0 a1 a2)"
  unfolding Tail.tl_def_body_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Label_label_probe_le [nesting_intros, intro!]: "(\<And>x2_0. nesting_le n (a2 x2_0)) \<Longrightarrow> nesting_le n (Label.label_probe a0 a1 a2)"
  unfolding Label.label_probe_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros)

lemma Tail_tl_def_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n Tail.tl_def"
  unfolding Tail.tl_def_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Definitions_def_attempt_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n Definitions.def_attempt"
  unfolding Definitions.def_attempt_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Definitions_def_field_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Definitions.def_field a0 a1)"
  unfolding Definitions.def_field_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Definitions_def_key_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n Definitions.def_key"
  unfolding Definitions.def_key_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Definitions_def_commit_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n Definitions.def_commit"
  unfolding Definitions.def_commit_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Definitions_def_loop_le [nesting_intros, intro!]: "3 \<le> n \<Longrightarrow> nesting_le n Definitions.def_loop"
  unfolding Definitions.def_loop_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Definitions_definitions_le [nesting_intros, intro!]: "3 \<le> n \<Longrightarrow> nesting_le n Definitions.definitions"
  unfolding Definitions.definitions_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Compare_toss_while_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Compare.toss_while a0 a1)"
  unfolding Compare.toss_while_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Leaf_Lines_finish_para_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Leaf_Lines.finish_para a0 a1 a2)"
  unfolding Leaf_Lines.finish_para_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Para_Finish_bk_para_finish_le [nesting_intros, intro!]: "3 \<le> n \<Longrightarrow> nesting_le n (Para_Finish.bk_para_finish a0)"
  unfolding Para_Finish.bk_para_finish_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Block_Dispatch_bk_finish_le [nesting_intros, intro!]: "3 \<le> n \<Longrightarrow> nesting_le n Block_Dispatch.bk_finish"
  unfolding Block_Dispatch.bk_finish_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Block_Dispatch_bk_close_le [nesting_intros, intro!]: "3 \<le> n \<Longrightarrow> nesting_le n Block_Dispatch.bk_close"
  unfolding Block_Dispatch.bk_close_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Close_join_frames_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Close.join_frames a0 a1 a2 a3)"
  unfolding Close.join_frames_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Block_Step_bk_join_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n Block_Step.bk_join"
  unfolding Block_Step.bk_join_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Block_EOF_bk_eof_le [nesting_intros, intro!]: "3 \<le> n \<Longrightarrow> nesting_le n Block_EOF.bk_eof"
  unfolding Block_EOF.bk_eof_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Frames_frame_codec_map_frames_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (bk.map_frames a0 a1 a2)"
  unfolding Block_Bank.bk.map_frames_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Frames_frame_codec_map_gap_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (bk.map_gap a0 a1 a2)"
  unfolding Block_Bank.bk.map_gap_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Frame_Turns_bk_gap_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Frame_Turns.bk_gap a0)"
  unfolding Frame_Turns.bk_gap_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Leaf_Lines_add_leaf_line_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Leaf_Lines.add_leaf_line a0 a1 a2)"
  unfolding Leaf_Lines.add_leaf_line_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Leaf_Lines_commit_pending_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Leaf_Lines.commit_pending a0 a1 a2)"
  unfolding Leaf_Lines.commit_pending_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Leaf_Lines_indent_leaf_line_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Leaf_Lines.indent_leaf_line a0 a1 a2 a3 a4 a5)"
  unfolding Leaf_Lines.indent_leaf_line_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Carry_bk_carry_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n Carry.bk_carry"
  unfolding Carry.bk_carry_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Block_Step_bk_forget_cut_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n Block_Step.bk_forget_cut"
  unfolding Block_Step.bk_forget_cut_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Block_Dispatch_bk_lazy_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n Block_Dispatch.bk_lazy"
  unfolding Block_Dispatch.bk_lazy_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Block_Dispatch_bk_blank_le [nesting_intros, intro!]: "3 \<le> n \<Longrightarrow> nesting_le n Block_Dispatch.bk_blank"
  unfolding Block_Dispatch.bk_blank_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Terminal_Apply_bk_discard_top_le [nesting_intros, intro!]: "(\<And>x0_0. nesting_le n (a0 x0_0)) \<Longrightarrow> nesting_le n a1 \<Longrightarrow> nesting_le n (Terminal_Apply.bk_discard_top a0 a1)"
  unfolding Terminal_Apply.bk_discard_top_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros)

lemma Terminal_Apply_bk_thematic_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n Terminal_Apply.bk_thematic"
  unfolding Terminal_Apply.bk_thematic_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Terminal_Apply_bk_raw_line_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n Terminal_Apply.bk_raw_line"
  unfolding Terminal_Apply.bk_raw_line_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma HTML_Stop_fixed_loop_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (HTML_Stop.fixed_loop a0 a1 a2 a3 a4 a5)"
  unfolding HTML_Stop.fixed_loop_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma HTML_Stop_fixed_probe_le [nesting_intros, intro!]: "(\<And>x6_0. nesting_le n (a6 x6_0)) \<Longrightarrow> 1 \<le> n \<Longrightarrow> nesting_le n (HTML_Stop.fixed_probe a0 a1 a2 a3 a4 a5 a6)"
  unfolding HTML_Stop.fixed_probe_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Thematic_scan_probe_le [nesting_intros, intro!]: "(\<And>x3_0. nesting_le n (a3 x3_0)) \<Longrightarrow> 1 \<le> n \<Longrightarrow> nesting_le n (Thematic.scan_probe a0 a1 a2 a3)"
  unfolding Thematic.scan_probe_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma HTML_Stop_html_end_probe_le [nesting_intros, intro!]: "(\<And>x6_0. nesting_le n (a6 x6_0)) \<Longrightarrow> 1 \<le> n \<Longrightarrow> nesting_le n (HTML_Stop.html_end_probe a0 a1 a2 a3 a4 a5 a6)"
  unfolding HTML_Stop.html_end_probe_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Terminal_Apply_bk_heading_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Terminal_Apply.bk_heading a0)"
  unfolding Terminal_Apply.bk_heading_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Terminal_Apply_bk_apply_term_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Terminal_Apply.bk_apply_term a0)"
  unfolding Terminal_Apply.bk_apply_term_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Push_push_codec_push_item_le [nesting_intros, intro!]: "nesting_le n (bk.push_item a0 a1 a2 a3 a4 a5)"
  unfolding Block_Bank.bk.push_item_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros)

lemma Push_push_codec_push_open_le [nesting_intros, intro!]: "nesting_le n (bk.push_open a0 a1)"
  unfolding Block_Bank.bk.push_open_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros)

lemma Record_Chain_record_codec_record_one_le [nesting_intros, intro!]: "nesting_le n (bk.record_one a0 a1 a2)"
  unfolding Block_Bank.bk.record_one_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros)

lemma Record_Chain_record_codec_record_chain_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (bk.record_chain a0 a1 a2)"
  unfolding Block_Bank.bk.record_chain_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Frames_frame_codec_mark_top_le [nesting_intros, intro!]: "nesting_le n (bk.mark_top a0)"
  unfolding Block_Bank.bk.mark_top_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros)

lemma Frame_Turns_bk_record_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n Frame_Turns.bk_record"
  unfolding Frame_Turns.bk_record_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Push_push_codec_keep_probe_le [nesting_intros, intro!]: "(\<And>x2_0. nesting_le n (a2 x2_0)) \<Longrightarrow> nesting_le n (bk.keep_probe a0 a1 a2)"
  unfolding Block_Bank.bk.keep_probe_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros)

lemma Block_Step_bk_join_keep_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n Block_Step.bk_join_keep"
  unfolding Block_Step.bk_join_keep_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Block_Dispatch_bk_start_le [nesting_intros, intro!]: "3 \<le> n \<Longrightarrow> nesting_le n (Block_Dispatch.bk_start a0)"
  unfolding Block_Dispatch.bk_start_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Block_Dispatch_bk_choose_le [nesting_intros, intro!]: "3 \<le> n \<Longrightarrow> nesting_le n (Block_Dispatch.bk_choose a0 a1)"
  unfolding Block_Dispatch.bk_choose_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Spaces_put_spaces_le [nesting_intros, intro!]: "nesting_le n (Spaces.put_spaces a0 a1 a2)"
  by (induction a2) (auto simp: put_spaces.simps intro!: nesting_intros split: cm_splits)

lemma Spaces_skip_indent_le [nesting_intros, intro!]: "nesting_le n (Spaces.skip_indent a0 a1 a2 a3 a4)"
proof (induction a4 arbitrary: a3)
  case 0 show ?case by simp
next
  case (Suc m) show ?case using Suc.IH by (auto simp: skip_indent.simps intro!: nesting_intros split: cm_splits)
qed

lemma Trim_trim_phrase_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Trim.trim_phrase a0 a1 a2)"
  unfolding Trim.trim_phrase_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Trim_atx_phrase_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Trim.atx_phrase a0 a1 a2 a3)"
  unfolding Trim.atx_phrase_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Leaf_Extract_extract_leaf_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Leaf_Extract.extract_leaf a0 a1 a2 a3 a4 a5 a6)"
  unfolding Leaf_Extract.extract_leaf_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Opening_gather_leaf_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n Opening.gather_leaf"
  unfolding Opening.gather_leaf_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Chain_seek_le [nesting_intros, intro!]: "nesting_le n (Chain.seek a0 a1 a2)"
  unfolding Chain.seek_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros)

lemma Chain_record_open_le [nesting_intros, intro!]: "nesting_le n (Chain.record_open a0 a1)"
  unfolding Chain.record_open_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros)

lemma Quote_enter_quote_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Quote.enter_quote a0 a1 a2 a3 a4)"
  unfolding Quote.enter_quote_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Chain_quote_turn_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Chain.quote_turn a0 a1)"
  unfolding Chain.quote_turn_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Item_enter_item_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Item.enter_item a0 a1 a2 a3 a4)"
  unfolding Item.enter_item_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Chain_item_turn_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Chain.item_turn a0 a1)"
  unfolding Chain.item_turn_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Offset_answer_le [nesting_intros, intro!]: "(\<And>x1_0. nesting_le n (a1 x1_0)) \<Longrightarrow> nesting_le n (Offset.answer a0 a1)"
  unfolding Offset.answer_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros)

lemma Thematic_thematic_count_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> (\<And>b. nesting_le n (a5 b)) \<Longrightarrow> nesting_le n (Thematic.thematic_count a0 a1 a2 a3 a4 a5)"
proof (induction a0)
  case 0 then show ?case by (auto simp: thematic_count.simps intro!: nesting_intros split: cm_splits; arith)
next
  case (Suc m) then show ?case by (auto simp: thematic_count.simps intro!: nesting_intros split: cm_splits; arith)
qed

lemma Thematic_thematic_probe_le [nesting_intros, intro!]: "(\<And>x3_0. nesting_le n (a3 x3_0)) \<Longrightarrow> 1 \<le> n \<Longrightarrow> nesting_le n (Thematic.thematic_probe a0 a1 a2 a3)"
  unfolding Thematic.thematic_probe_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Offset_ask_then_le [nesting_intros, intro!]: "(\<And>h. (\<And>x. nesting_le n (h x)) \<Longrightarrow> nesting_le n (a0 h)) \<Longrightarrow> (\<And>x. nesting_le n (a1 x a2)) \<Longrightarrow> nesting_le n (Offset.ask_then a0 a1 a2)"
  unfolding Offset.ask_then_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros)

lemma Fence_all_probe_le [nesting_intros, intro!]: "(\<And>x3_0. nesting_le n (a3 x3_0)) \<Longrightarrow> 1 \<le> n \<Longrightarrow> nesting_le n (Fence.all_probe a0 a1 a2 a3)"
  unfolding Fence.all_probe_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Automaton_transition_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Automaton.transition a0 a1 a2 a3 a4 a5)"
  unfolding Automaton.transition_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Automaton_automaton_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n (Automaton.automaton a0 a1 a2 a3 a4 a5 a6)"
  unfolding Automaton.automaton_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Tag_tag_scan_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n (Tag.tag_scan a0 a1 a2 a3 a4 a5 a6)"
  unfolding Tag.tag_scan_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma HTML_Start_whole_tag_le [nesting_intros, intro!]: "(\<And>x7_0. nesting_le n (a7 x7_0)) \<Longrightarrow> 2 \<le> n \<Longrightarrow> nesting_le n (HTML_Start.whole_tag a0 a1 a2 a3 a4 a5 a6 a7)"
  unfolding HTML_Start.whole_tag_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma HTML_Prefix_html_raw_name_probe_le [nesting_intros, intro!]: "(\<And>x2_0. nesting_le n (a2 x2_0)) \<Longrightarrow> nesting_le n (HTML_Prefix.html_raw_name_probe a0 a1 a2)"
  unfolding HTML_Prefix.html_raw_name_probe_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros)

lemma HTML_Start_type_seven_le [nesting_intros, intro!]: "(\<And>x6_0. nesting_le n (a6 x6_0)) \<Longrightarrow> 2 \<le> n \<Longrightarrow> nesting_le n (HTML_Start.type_seven a0 a1 a2 a3 a4 a5 a6)"
  unfolding HTML_Start.type_seven_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma HTML_Prefix_html_prefix_probe_le [nesting_intros, intro!]: "(\<And>x2_0. nesting_le n (a2 x2_0)) \<Longrightarrow> nesting_le n (HTML_Prefix.html_prefix_probe a0 a1 a2)"
  unfolding HTML_Prefix.html_prefix_probe_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros)

lemma HTML_Start_html_start_probe_le [nesting_intros, intro!]: "(\<And>x6_0. nesting_le n (a6 x6_0)) \<Longrightarrow> 2 \<le> n \<Longrightarrow> nesting_le n (HTML_Start.html_start_probe a0 a1 a2 a3 a4 a5 a6)"
  unfolding HTML_Start.html_start_probe_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Terminal_leaf_tail_le [nesting_intros, intro!]: "(\<And>x7_0. nesting_le n (a7 x7_0)) \<Longrightarrow> 2 \<le> n \<Longrightarrow> nesting_le n (Terminal.leaf_tail a0 a1 a2 a3 a4 a5 a6 a7)"
  unfolding Terminal.leaf_tail_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Fence_two_scan_probe_le [nesting_intros, intro!]: "(\<And>x4_0. nesting_le n (a4 x4_0)) \<Longrightarrow> 1 \<le> n \<Longrightarrow> nesting_le n (Fence.two_scan_probe a0 a1 a2 a3 a4)"
  unfolding Fence.two_scan_probe_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Fence_fence_probe_le [nesting_intros, intro!]: "(\<And>x3_0. nesting_le n (a3 x3_0)) \<Longrightarrow> 1 \<le> n \<Longrightarrow> nesting_le n (Fence.fence_probe a0 a1 a2 a3)"
  unfolding Fence.fence_probe_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Terminal_select_first_le [nesting_intros, intro!]: "(\<And>h'. (\<And>x. nesting_le n (h' x)) \<Longrightarrow> nesting_le n (a0 h')) \<Longrightarrow> (\<And>h'. (\<And>x. nesting_le n (h' x)) \<Longrightarrow> nesting_le n (a2 h')) \<Longrightarrow> (\<And>x. nesting_le n (a3 x)) \<Longrightarrow> nesting_le n (Terminal.select_first a0 a1 a2 a3)"
  unfolding Terminal.select_first_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros)

lemma Fence_atx_probe_le [nesting_intros, intro!]: "(\<And>x2_0. nesting_le n (a2 x2_0)) \<Longrightarrow> nesting_le n (Fence.atx_probe a0 a1 a2)"
  unfolding Fence.atx_probe_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros)

lemma Terminal_leaf_start_le [nesting_intros, intro!]: "(\<And>x8_0. nesting_le n (a8 x8_0)) \<Longrightarrow> 2 \<le> n \<Longrightarrow> nesting_le n (Terminal.leaf_start a0 a1 a2 a3 a4 a5 a6 a7 a8)"
  unfolding Terminal.leaf_start_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Offset_past_run_le [nesting_intros, intro!]: "(\<And>h. (\<And>x. nesting_le n (h x)) \<Longrightarrow> nesting_le n (a3 h)) \<Longrightarrow> (\<And>x. nesting_le n (a4 x)) \<Longrightarrow> 1 \<le> n \<Longrightarrow> nesting_le n (Offset.past_run a0 a1 a2 a3 a4)"
proof -
  assume qbound: "\<And>h. (\<And>x. nesting_le n (h x)) \<Longrightarrow> nesting_le n (a3 h)"
    and kbound: "\<And>x. nesting_le n (a4 x)"
    and le: "1 \<le> n"
  have hb: "nesting_le n ((\<lambda>x. drain a1 a0 ;; a4 x) x)" for x
    using kbound le by (auto intro!: nesting_intros; arith)
  have qh: "nesting_le n (a3 (\<lambda>x. drain a1 a0 ;; a4 x))"
    by (rule qbound) (use hb in auto)
  show ?thesis unfolding Offset.past_run_def using qh le
    by (auto intro!: nesting_intros split: cm_splits; arith)
qed

lemma Spaces_indent_probe_le [nesting_intros, intro!]: "(\<And>x4_0. nesting_le n (a4 x4_0)) \<Longrightarrow> nesting_le n (Spaces.indent_probe a0 a1 a2 a3 a4)"
  unfolding Spaces.indent_probe_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros)

lemma Terminal_leaf_probe_le [nesting_intros, intro!]: "(\<And>x9_0. nesting_le n (a9 x9_0)) \<Longrightarrow> 2 \<le> n \<Longrightarrow> nesting_le n (Terminal.leaf_probe a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)"
  unfolding Terminal.leaf_probe_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Chain_decide_leaf_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n (Chain.decide_leaf a0 a1)"
  unfolding Chain.decide_leaf_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Item_item_padding_le [nesting_intros, intro!]: "(\<And>x10_0. nesting_le n (a10 x10_0)) \<Longrightarrow> 1 \<le> n \<Longrightarrow> nesting_le n (Item.item_padding a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)"
  unfolding Item.item_padding_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Offset_offset_probe_le [nesting_intros, intro!]: "(\<And>h. (\<And>x. nesting_le n (h x)) \<Longrightarrow> nesting_le n (a2 h)) \<Longrightarrow> (\<And>x. nesting_le n (a3 x)) \<Longrightarrow> nesting_le n (Offset.offset_probe a0 a1 a2 a3)"
proof -
  assume qbound: "\<And>h. (\<And>x. nesting_le n (h x)) \<Longrightarrow> nesting_le n (a2 h)"
    and kbound: "\<And>x. nesting_le n (a3 x)"
  have H: "(\<And>x. nesting_le n (kk x)) \<Longrightarrow> nesting_le n (Offset.offset_probe a0 m a2 kk)" for m kk
  proof (induction m arbitrary: kk)
    case 0
    show ?case
    proof -
      have kb0: "\<And>x. nesting_le n (kk x)" using "0.prems" by auto
      have qk: "nesting_le n (a2 kk)" by (rule qbound) (use kb0 in auto)
      show "nesting_le n (Offset.offset_probe a0 0 a2 kk)"
        using qk by (simp add: offset_probe.simps)
    qed
  next
    case (Suc m)
    show ?case
    proof -
      have kb0: "\<And>x. nesting_le n (kk x)" using Suc.prems by auto
      have qk: "nesting_le n (a2 kk)" by (rule qbound) (use kb0 in auto)
      have kb': "\<And>x b. nesting_le n ((\<lambda>b. Store a0 x ;; kk b) b)" for x
        using kb0 by (auto intro!: nesting_intros)
      have ih: "nesting_le n (Offset.offset_probe a0 m a2 (\<lambda>b. Store a0 x ;; kk b))" for x
        using Suc.IH[of "\<lambda>b. Store a0 x ;; kk b"] kb' by auto
      show "nesting_le n (Offset.offset_probe a0 (Suc m) a2 kk)"
        using qk ih by (auto simp: offset_probe.simps intro!: nesting_intros split: cm_splits)
    qed
  qed
  show ?thesis by (rule H[of a3 a1]) (use kbound in auto)
qed

lemma Marker_marker_probe_le [nesting_intros, intro!]: "(\<And>x2_0. nesting_le n (a2 x2_0)) \<Longrightarrow> nesting_le n (Marker.marker_probe a0 a1 a2)"
  unfolding Marker.marker_probe_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros)

lemma Item_item_marker_le [nesting_intros, intro!]: "(\<And>x6_0. nesting_le n (a6 x6_0)) \<Longrightarrow> 1 \<le> n \<Longrightarrow> nesting_le n (Item.item_marker a0 a1 a2 a3 a4 a5 a6)"
  unfolding Item.item_marker_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Item_item_probe_le [nesting_intros, intro!]: "(\<And>x6_0. nesting_le n (a6 x6_0)) \<Longrightarrow> 1 \<le> n \<Longrightarrow> nesting_le n (Item.item_probe a0 a1 a2 a3 a4 a5 a6)"
  unfolding Item.item_probe_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Chain_try_list_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n (Chain.try_list a0 a1 a2)"
  unfolding Chain.try_list_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Quote_quote_probe_le [nesting_intros, intro!]: "(\<And>x3_0. nesting_le n (a3 x3_0)) \<Longrightarrow> nesting_le n (Quote.quote_probe a0 a1 a2 a3)"
  unfolding Quote.quote_probe_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros)

lemma Chain_chain_turn_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n (Chain.chain_turn a0 a1 a2)"
  unfolding Chain.chain_turn_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Chain_chain_body_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n Chain.chain_body"
  unfolding Chain.chain_body_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Chain_chain_loop_le [nesting_intros, intro!]: "3 \<le> n \<Longrightarrow> nesting_le n Chain.chain_loop"
  unfolding Chain.chain_loop_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Chain_scan_chain_le [nesting_intros, intro!]: "3 \<le> n \<Longrightarrow> nesting_le n (Chain.scan_chain a0 a1 a2)"
  unfolding Chain.scan_chain_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Opening_read_opening_le [nesting_intros, intro!]: "3 \<le> n \<Longrightarrow> nesting_le n (Opening.read_opening a0 a1 a2)"
  unfolding Opening.read_opening_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Block_Step_bk_opening_le [nesting_intros, intro!]: "(\<And>x3_0. nesting_le n (a3 x3_0)) \<Longrightarrow> 3 \<le> n \<Longrightarrow> nesting_le n (Block_Step.bk_opening a0 a1 a2 a3)"
  unfolding Block_Step.bk_opening_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Block_Dispatch_bk_chain_le [nesting_intros, intro!]: "3 \<le> n \<Longrightarrow> nesting_le n (Block_Dispatch.bk_chain a0 a1 a2)"
  unfolding Block_Dispatch.bk_chain_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Block_Dispatch_bk_heading_line_le [nesting_intros, intro!]: "3 \<le> n \<Longrightarrow> nesting_le n (Block_Dispatch.bk_heading_line a0)"
  unfolding Block_Dispatch.bk_heading_line_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Cut_Closer_cut_eol_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n Cut_Closer.cut_eol"
  unfolding Cut_Closer.cut_eol_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Cut_Closer_cut_retry_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n Cut_Closer.cut_retry"
  unfolding Cut_Closer.cut_retry_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Cut_Closer_cut_accept_title_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Cut_Closer.cut_accept_title a0)"
  unfolding Cut_Closer.cut_accept_title_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Cut_Closer_cut_after_gap_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n Cut_Closer.cut_after_gap"
  unfolding Cut_Closer.cut_after_gap_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Cut_Closer_cut_closer_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n Cut_Closer.cut_closer"
  unfolding Cut_Closer.cut_closer_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Cut_Dest_cut_dest_finish_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Cut_Dest.cut_dest_finish a0)"
  unfolding Cut_Dest.cut_dest_finish_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Cut_Dest_cut_dest_branch_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n (Cut_Dest.cut_dest_branch a0)"
  unfolding Cut_Dest.cut_dest_branch_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Cut_Dest_cut_dest_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n Cut_Dest.cut_dest"
  unfolding Cut_Dest.cut_dest_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Cut_Bank_then_cut_le [nesting_intros, intro!]: "nesting_le n a0 \<Longrightarrow> nesting_le n a1 \<Longrightarrow> nesting_le n (Cut_Bank.then_cut a0 a1)"
  unfolding Cut_Bank.then_cut_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros)

lemma Cut_Head_cut_move_le [nesting_intros, intro!]: "nesting_le n (Cut_Head.cut_move a0)"
  by (induction a0) (auto simp: cut_move.simps intro!: nesting_intros split: cm_splits)

lemma Cut_Head_cut_head_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n Cut_Head.cut_head"
  unfolding Cut_Head.cut_head_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Setext_cut_definition_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n Setext.cut_definition"
  unfolding Setext.cut_definition_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Cut_cut_loop_le [nesting_intros, intro!]: "nesting_le (n - 1) a0 \<Longrightarrow> 1 \<le> n \<Longrightarrow> nesting_le n (Cut.cut_loop a0)"
  unfolding Cut.cut_loop_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Cut_cut_probe_le [nesting_intros, intro!]: "nesting_le (n - 1) a0 \<Longrightarrow> 1 \<le> n \<Longrightarrow> nesting_le n (Cut.cut_probe a0)"
  unfolding Cut.cut_probe_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Cut_test_para_le [nesting_intros, intro!]: "nesting_le n a0 \<Longrightarrow> 1 \<le> n \<Longrightarrow> nesting_le n (Cut.test_para a0)"
  unfolding Cut.test_para_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Setext_bk_test_text_le [nesting_intros, intro!]: "(\<And>x0_0. nesting_le n (a0 x0_0)) \<Longrightarrow> 3 \<le> n \<Longrightarrow> nesting_le n (Setext.bk_test_text a0)"
  unfolding Setext.bk_test_text_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Thematic_scan2_probe_le [nesting_intros, intro!]: "(\<And>x4_0. nesting_le n (a4 x4_0)) \<Longrightarrow> 1 \<le> n \<Longrightarrow> nesting_le n (Thematic.scan2_probe a0 a1 a2 a3 a4)"
  unfolding Thematic.scan2_probe_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Thematic_underline_probe_le [nesting_intros, intro!]: "(\<And>x3_0. nesting_le n (a3 x3_0)) \<Longrightarrow> 1 \<le> n \<Longrightarrow> nesting_le n (Thematic.underline_probe a0 a1 a2 a3)"
  unfolding Thematic.underline_probe_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Underline_underline_probe_le [nesting_intros, intro!]: "(\<And>x5_0. nesting_le n (a5 x5_0)) \<Longrightarrow> 1 \<le> n \<Longrightarrow> nesting_le n (Underline.underline_probe a0 a1 a2 a3 a4 a5)"
  unfolding Underline.underline_probe_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Setext_bk_setext_le [nesting_intros, intro!]: "(\<And>x1_0. nesting_le n (a1 x1_0)) \<Longrightarrow> 3 \<le> n \<Longrightarrow> nesting_le n (Setext.bk_setext a0 a1)"
  unfolding Setext.bk_setext_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Block_Dispatch_bk_general_le [nesting_intros, intro!]: "3 \<le> n \<Longrightarrow> nesting_le n (Block_Dispatch.bk_general a0 a1 a2)"
  unfolding Block_Dispatch.bk_general_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Block_Dispatch_bk_effect_le [nesting_intros, intro!]: "3 \<le> n \<Longrightarrow> nesting_le n (Block_Dispatch.bk_effect a0 a1)"
  by (cases a1; auto simp: bk_effect.simps intro!: nesting_intros split: cm_splits; arith)

lemma Compare_tandem_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Compare.tandem a0 a1 a2 a3 a4)"
  unfolding Compare.tandem_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Compare_compare_run_le [nesting_intros, intro!]: "(\<And>x5_0 x5_1. nesting_le n (a5 x5_0 x5_1)) \<Longrightarrow> 1 \<le> n \<Longrightarrow> nesting_le n (Compare.compare_run a0 a1 a2 a3 a4 a5)"
  unfolding Compare.compare_run_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Fence_Close_closing_probe_le [nesting_intros, intro!]: "(\<And>x6_0. nesting_le n (a6 x6_0)) \<Longrightarrow> 1 \<le> n \<Longrightarrow> nesting_le n (Fence_Close.closing_probe a0 a1 a2 a3 a4 a5 a6)"
  unfolding Fence_Close.closing_probe_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Continue_continue_line_le [nesting_intros, intro!]: "(\<And>x11_0. nesting_le n (a11 x11_0)) \<Longrightarrow> 1 \<le> n \<Longrightarrow> nesting_le n (Continue.continue_line a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)"
  unfolding Continue.continue_line_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Carry_bk_continue_le [nesting_intros, intro!]: "(\<And>x2_0. nesting_le n (a2 x2_0)) \<Longrightarrow> 1 \<le> n \<Longrightarrow> nesting_le n (Carry.bk_continue a0 a1 a2)"
  unfolding Carry.bk_continue_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Block_Dispatch_bk_dispatch_le [nesting_intros, intro!]: "3 \<le> n \<Longrightarrow> nesting_le n (Block_Dispatch.bk_dispatch a0 a1)"
  unfolding Block_Dispatch.bk_dispatch_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Match_mark_position_le [nesting_intros, intro!]: "nesting_le n (Match.mark_position a0 a1)"
  unfolding Match.mark_position_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros)

lemma Match_reject_match_le [nesting_intros, intro!]: "nesting_le n (Match.reject_match a0)"
  unfolding Match.reject_match_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros)

lemma Match_commit_match_le [nesting_intros, intro!]: "nesting_le n (Match.commit_match a0)"
  unfolding Match.commit_match_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros)

lemma Match_match_quote_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Match.match_quote a0)"
  unfolding Match.match_quote_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Match_match_item_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Match.match_item a0 a1 a2)"
  unfolding Match.match_item_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Match_match_frame_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Match.match_frame a0 a1 a2)"
  by (cases a2; auto simp: match_frame.simps intro!: nesting_intros split: cm_splits; arith)

lemma Match_match_turn_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Match.match_turn a0 a1)"
  unfolding Match.match_turn_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Match_match_body_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Match.match_body a0)"
  unfolding Match.match_body_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Match_match_loop_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n (Match.match_loop a0)"
  unfolding Match.match_loop_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Match_match_containers_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n (Match.match_containers a0)"
  unfolding Match.match_containers_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Block_Step_bk_accept_line_le [nesting_intros, intro!]: "(\<And>x0_0 x0_1. nesting_le n (a0 x0_0 x0_1)) \<Longrightarrow> 2 \<le> n \<Longrightarrow> nesting_le n (Block_Step.bk_accept_line a0)"
  unfolding Block_Step.bk_accept_line_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Block_Dispatch_bk_line_le [nesting_intros, intro!]: "3 \<le> n \<Longrightarrow> nesting_le n Block_Dispatch.bk_line"
  unfolding Block_Dispatch.bk_line_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Lines_end_line_le [nesting_intros, intro!]: "nesting_le n (Lines.end_line a0 a1)"
  unfolding Lines.end_line_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros)

lemma Lines_take_unit_le [nesting_intros, intro!]: "nesting_le n (Lines.take_unit a0 a1 a2 a3)"
  unfolding Lines.take_unit_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros)

lemma Lines_scan_line_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Lines.scan_line a0 a1 a2 a3)"
  unfolding Lines.scan_line_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Lines_read_line_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Lines.read_line a0 a1 a2 a3 a4)"
  unfolding Lines.read_line_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Lines_unwind_lines_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Lines.unwind_lines a0 a1)"
  unfolding Lines.unwind_lines_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Block_Stream_bk_stream_le [nesting_intros, intro!]: "4 \<le> n \<Longrightarrow> nesting_le n Block_Stream.bk_stream"
  unfolding Block_Stream.bk_stream_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Lexical_lexical_end_le [nesting_intros, intro!]: "nesting_le n Lexical.lexical_end"
  unfolding Lexical.lexical_end_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros)

lemma Lexical_lexical_step_le [nesting_intros, intro!]: "nesting_le n Lexical.lexical_step"
  unfolding Lexical.lexical_step_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros)

lemma Lexical_lexical_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n Lexical.lexical"
  unfolding Lexical.lexical_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Composition_say_le [nesting_intros, intro!]: "nesting_le n (Composition.say a0)"
  by (induction a0) (auto simp: say.simps intro!: nesting_intros split: cm_splits)

lemma Emit_emit_one_le [nesting_intros, intro!]: "nesting_le n (Emit.emit_one a0 a1 a2)"
  unfolding Emit.emit_one_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros)

lemma Payload_stream_slice_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Payload.stream_slice a0 a1 a2 a3 a4 a5)"
  unfolding Payload.stream_slice_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Target_stream_title_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Target.stream_title a0 a1 a2 a3 a4)"
  unfolding Target.stream_title_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Packets_gap_output_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n Packets.gap_output"
  unfolding Packets.gap_output_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Target_stream_url_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Target.stream_url a0 a1 a2 a3 a4)"
  unfolding Target.stream_url_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Packets_erase_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Packets.erase a0)"
  unfolding Packets.erase_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Cursor_cursor_move_le [nesting_intros, intro!]: "nesting_le n (Cursor.cursor_move a0 a1)"
  unfolding Cursor.cursor_move_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros)

lemma Cursor_cursor_transfer_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Cursor.cursor_transfer a0 a1)"
  unfolding Cursor.cursor_transfer_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Cursor_ref_compare_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Cursor.ref_compare a0 a1 a2 a3 a4)"
  unfolding Cursor.ref_compare_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Cursor_ref_candidate_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Cursor.ref_candidate a0 a1 a2 a3 a4 a5 a6)"
  unfolding Cursor.ref_candidate_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Cursor_ref_search_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n (Cursor.ref_search a0 a1 a2 a3 a4 a5 a6)"
  unfolding Cursor.ref_search_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Packets_fetch_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n Packets.fetch"
  unfolding Packets.fetch_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Packets_render_cite_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n Packets.render_cite"
  unfolding Packets.render_cite_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Packets_render_direct_le [nesting_intros, intro!]: "nesting_le n Packets.render_direct"
  unfolding Packets.render_direct_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros)

lemma Packets_render_packets_le [nesting_intros, intro!]: "3 \<le> n \<Longrightarrow> nesting_le n Packets.render_packets"
  unfolding Packets.render_packets_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Page_Walk_page_walk_le [nesting_intros, intro!]: "3 \<le> n \<Longrightarrow> nesting_le n Page_Walk.page_walk"
  unfolding Page_Walk.page_walk_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma EShift_e_shelf_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n EShift.e_shelf"
  unfolding EShift.e_shelf_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma EShift_e_shift_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n EShift.e_shift"
  unfolding EShift.e_shift_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma EHit_e_hit_finish_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (EHit.e_hit_finish a0)"
  unfolding EHit.e_hit_finish_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma EHit_e_hit_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n EHit.e_hit"
  unfolding EHit.e_hit_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma EShift_e_miss_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n EShift.e_miss"
  unfolding EShift.e_miss_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Resolve_e_seek_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Resolve.e_seek a0 a1 a2)"
  unfolding Resolve.e_seek_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Resolve_e_turn_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n Resolve.e_turn"
  unfolding Resolve.e_turn_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Resolve_e_resolve_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n Resolve.e_resolve"
  unfolding Resolve.e_resolve_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma BStack_b_finish_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n BStack.b_finish"
  unfolding BStack.b_finish_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Inline_Ops_i_clean_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n Inline_Ops.i_clean"
  unfolding Inline_Ops.i_clean_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Inline_i_finish_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n Inline.i_finish"
  unfolding Inline.i_finish_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma BStack_b_join_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n BStack.b_join"
  unfolding BStack.b_join_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Short_Lex_short_finish_le [nesting_intros, intro!]: "nesting_le n (Short_Lex.short_finish a0 a1 a2 a3 a4 a5)"
  unfolding Short_Lex.short_finish_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros)

lemma Entity_entity_probe_le [nesting_intros, intro!]: "(\<And>x2_0. nesting_le n (a2 x2_0)) \<Longrightarrow> nesting_le n (Entity.entity_probe a0 a1 a2)"
  unfolding Entity.entity_probe_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros)

lemma Short_Lex_short_blanks_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Short_Lex.short_blanks a0 a1)"
  unfolding Short_Lex.short_blanks_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Short_Lex_short_lex_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Short_Lex.short_lex a0 a1 a2 a3 a4 a5)"
  unfolding Short_Lex.short_lex_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Lex_Literals_lx_literals_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n Lex_Literals.lx_literals"
  unfolding Lex_Literals.lx_literals_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Lex_Space_lex_space_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Lex_Space.lex_space a0 a1 a2 a3 a4)"
  unfolding Lex_Space.lex_space_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Lex_Runs_lx_blanks_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n Lex_Runs.lx_blanks"
  unfolding Lex_Runs.lx_blanks_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Lex_Runs_lx_run_finish_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Lex_Runs.lx_run_finish a0)"
  unfolding Lex_Runs.lx_run_finish_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Delimiter_delim_codec_seal_le [nesting_intros, intro!]: "nesting_le n (lx_delim.seal a0 a1 a2 a3)"
  unfolding Lex_Runs.lx_delim.seal_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros)

lemma Delimiter_delim_codec_bump_le [nesting_intros, intro!]: "nesting_le n (lx_delim.bump a0)"
  unfolding Lex_Runs.lx_delim.bump_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros)

lemma Delimiter_delim_codec_run_loop_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (lx_delim.run_loop a0 a1 a2 a3)"
  unfolding Lex_Runs.lx_delim.run_loop_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Delimiter_delim_codec_delim_run_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (lx_delim.delim_run a0 a1 a2 a3)"
  unfolding Lex_Runs.lx_delim.delim_run_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Lex_Runs_lx_runs_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n Lex_Runs.lx_runs"
  unfolding Lex_Runs.lx_runs_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Lex_Angles_lx_url_body_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n Lex_Angles.lx_url_body"
  unfolding Lex_Angles.lx_url_body_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Lex_Angles_lx_autolink_finish_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Lex_Angles.lx_autolink_finish a0)"
  unfolding Lex_Angles.lx_autolink_finish_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Lex_Angles_lx_angle_literal_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n Lex_Angles.lx_angle_literal"
  unfolding Lex_Angles.lx_angle_literal_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Lex_Angles_lx_html_finish_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n Lex_Angles.lx_html_finish"
  unfolding Lex_Angles.lx_html_finish_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma HTML_Special_special_phrase_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n (HTML_Special.special_phrase a0 a1 a2 a3 a4 a5)"
  unfolding HTML_Special.special_phrase_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma HTML_Token_html_token_pick_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n (HTML_Token.html_token_pick a0 a1 a2 a3 a4 a5 a6 a7 a8)"
proof -
  assume le: "2 \<le> n"
  show ?thesis
  proof (cases a8)
    case Nil
    have sp: "nesting_le n (HTML_Special.special_phrase a0 a1 a2 a5 a6 a7)"
      using le by (auto intro!: HTML_Special_special_phrase_le; arith)
    show ?thesis using Nil sp by (simp add: html_token_pick.simps)
  next
    case (Cons c rest)
    have a8eq: "a8 = c # rest" using Cons by simp
    show ?thesis
    proof (cases rest)
      case Nil
      have sp: "nesting_le n (HTML_Special.special_phrase a0 a1 a2 a5 a6 a7)"
        using le by (auto intro!: HTML_Special_special_phrase_le; arith)
      show ?thesis using a8eq Nil sp by (simp add: html_token_pick.simps)
    next
      case (Cons d ds)
      show ?thesis using le a8eq Cons by (auto simp: html_token_pick.simps intro!: nesting_intros split: cm_splits; arith)
    qed
  qed
qed

lemma HTML_Token_html_token_phrase_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n (HTML_Token.html_token_phrase a0 a1 a2 a3 a4 a5 a6 a7)"
  unfolding HTML_Token.html_token_phrase_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Autolink_al_take_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Autolink.al_take a0)"
  unfolding Autolink.al_take_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Email_em_restore_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n Email.em_restore"
  unfolding Email.em_restore_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Email_em_finish_le [nesting_intros, intro!]: "(\<And>x0_0. nesting_le n (a0 x0_0)) \<Longrightarrow> 1 \<le> n \<Longrightarrow> nesting_le n (Email.em_finish a0)"
  unfolding Email.em_finish_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Email_em_step_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n Email.em_step"
  unfolding Email.em_step_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Email_em_labels_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n Email.em_labels"
  unfolding Email.em_labels_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Email_em_local_test_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n Email.em_local_test"
  unfolding Email.em_local_test_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Email_em_local_part_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n Email.em_local_part"
  unfolding Email.em_local_part_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Email_em_probe_le [nesting_intros, intro!]: "(\<And>x0_0. nesting_le n (a0 x0_0)) \<Longrightarrow> 2 \<le> n \<Longrightarrow> nesting_le n (Email.em_probe a0)"
  unfolding Email.em_probe_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma URI_uri_probe_le [nesting_intros, intro!]: "(\<And>x3_0. nesting_le n (a3 x3_0)) \<Longrightarrow> 2 \<le> n \<Longrightarrow> nesting_le n (URI.uri_probe a0 a1 a2 a3)"
  unfolding URI.uri_probe_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Autolink_al_probe_le [nesting_intros, intro!]: "(\<And>x0_0. nesting_le n (a0 x0_0)) \<Longrightarrow> 2 \<le> n \<Longrightarrow> nesting_le n (Autolink.al_probe a0)"
  unfolding Autolink.al_probe_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Autolink_al_scan_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n Autolink.al_scan"
  unfolding Autolink.al_scan_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Lex_Angles_lx_angles_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n Lex_Angles.lx_angles"
  unfolding Lex_Angles.lx_angles_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Code_Trim_code_trim_ends_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Code_Trim.code_trim_ends a0 a1 a2 a3)"
  unfolding Code_Trim.code_trim_ends_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Code_Trim_code_trim_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Code_Trim.code_trim a0 a1 a2 a3 a4)"
  unfolding Code_Trim.code_trim_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Backtick_backtick_search_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n (Backtick.backtick_search a0 a1 a2 a3 a4 a5 a6 a7)"
  unfolding Backtick.backtick_search_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Code_Span_code_span_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n (Code_Span.code_span a0)"
  unfolding Code_Span.code_span_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Lex_Ticks_lx_ticks_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n Lex_Ticks.lx_ticks"
  unfolding Lex_Ticks.lx_ticks_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Lex_lx_pick_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n (Lex.lx_pick a0)"
  unfolding Lex.lx_pick_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Lex_lex_one_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n Lex.lex_one"
  unfolding Lex.lex_one_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Inline_Front_i_lex_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n Inline_Front.i_lex"
  unfolding Inline_Front.i_lex_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Inline_i_ordinary_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n Inline.i_ordinary"
  unfolding Inline.i_ordinary_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma BStack_b_fail_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (BStack.b_fail a0)"
  unfolding BStack.b_fail_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Wrap_wrap_title_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n Wrap.wrap_title"
  unfolding Wrap.wrap_title_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Wrap_wrap_body_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Wrap.wrap_body a0)"
  unfolding Wrap.wrap_body_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Wrap_wrap_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Wrap.wrap a0 a1)"
  unfolding Wrap.wrap_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Inline_Wrap_i_wrap_join_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Inline_Wrap.i_wrap_join a0 a1)"
  unfolding Inline_Wrap.i_wrap_join_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma BStack_b_commit_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (BStack.b_commit a0)"
  unfolding BStack.b_commit_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Inline_i_hit_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n (Inline.i_hit a0 a1)"
  unfolding Inline.i_hit_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Tail_Fields_ft_cite_fields_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n Tail_Fields.ft_cite_fields"
  unfolding Tail_Fields.ft_cite_fields_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Tail_Fields_ft_direct_fields_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n Tail_Fields.ft_direct_fields"
  unfolding Tail_Fields.ft_direct_fields_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Find_Tail_ft_lookup_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n (Find_Tail.ft_lookup a0 a1)"
  unfolding Find_Tail.ft_lookup_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Tail_tl_inline_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n Tail.tl_inline"
  unfolding Tail.tl_inline_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Find_Tail_find_tail_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n (Find_Tail.find_tail a0)"
  unfolding Find_Tail.find_tail_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Inline_Find_i_find_le [nesting_intros, intro!]: "nesting_le n a0 \<Longrightarrow> (\<And>x1_0. nesting_le n (a1 x1_0)) \<Longrightarrow> 2 \<le> n \<Longrightarrow> nesting_le n (Inline_Find.i_find a0 a1)"
  unfolding Inline_Find.i_find_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Inline_Ops_i_eat_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Inline_Ops.i_eat a0 a1)"
  unfolding Inline_Ops.i_eat_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Shortcut_ck_check_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Shortcut.ck_check a0)"
  unfolding Shortcut.ck_check_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Bracket_Clock_ck_align_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n Bracket_Clock.ck_align"
  unfolding Bracket_Clock.ck_align_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Shortcut_ck_close_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n Shortcut.ck_close"
  unfolding Shortcut.ck_close_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Inline_i_close_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n (Inline.i_close a0 a1)"
  unfolding Inline.i_close_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma BStack_b_split_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n BStack.b_split"
  unfolding BStack.b_split_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Inline_i_right_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n Inline.i_right"
  unfolding Inline.i_right_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Shortcut_ck_open_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n Shortcut.ck_open"
  unfolding Shortcut.ck_open_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Inline_i_begin_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (Inline.i_begin a0)"
  unfolding Inline.i_begin_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Inline_i_alt_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n (Inline.i_alt a0)"
  unfolding Inline.i_alt_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Inline_i_pick_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n (Inline.i_pick a0)"
  unfolding Inline.i_pick_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Inline_i_step_le [nesting_intros, intro!]: "2 \<le> n \<Longrightarrow> nesting_le n Inline.i_step"
  unfolding Inline.i_step_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Inline_i_scan_le [nesting_intros, intro!]: "3 \<le> n \<Longrightarrow> nesting_le n Inline.i_scan"
  unfolding Inline.i_scan_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Bracket_Clock_ck_count_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n Bracket_Clock.ck_count"
  unfolding Bracket_Clock.ck_count_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Bracket_Clock_ck_start_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n Bracket_Clock.ck_start"
  unfolding Bracket_Clock.ck_start_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Inline_inline_field_le [nesting_intros, intro!]: "3 \<le> n \<Longrightarrow> nesting_le n Inline.inline_field"
  unfolding Inline.inline_field_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Page_Field_page_field_le [nesting_intros, intro!]: "3 \<le> n \<Longrightarrow> nesting_le n Page_Field.page_field"
  unfolding Page_Field.page_field_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Document_page_emit_le [nesting_intros, intro!]: "nesting_le n (Document.page_emit a0)"
  unfolding Document.page_emit_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros)

lemma Document_fixed_event_le [nesting_intros, intro!]: "nesting_le n Document.fixed_event"
  unfolding Document.fixed_event_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros)

lemma Document_page_step_le [nesting_intros, intro!]: "3 \<le> n \<Longrightarrow> nesting_le n Document.page_step"
  unfolding Document.page_step_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Document_page_pass_le [nesting_intros, intro!]: "4 \<le> n \<Longrightarrow> nesting_le n Document.page_pass"
  unfolding Document.page_pass_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Plan_plan_codec_shift_context_le [nesting_intros, intro!]: "nesting_le n (page_codec.shift_context a0 a1)"
  unfolding Page_Plan.page_codec.shift_context_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros)

lemma Plan_plan_codec_plan_step_le [nesting_intros, intro!]: "nesting_le n (page_codec.plan_step a0 a1 a2)"
  unfolding Page_Plan.page_codec.plan_step_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros)

lemma Plan_plan_codec_make_plan_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n (page_codec.make_plan a0 a1 a2)"
  unfolding Page_Plan.page_codec.make_plan_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Page_Plan_page_plan_le [nesting_intros, intro!]: "1 \<le> n \<Longrightarrow> nesting_le n Page_Plan.page_plan"
  unfolding Page_Plan.page_plan_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)

lemma Document_write_document_le [nesting_intros, intro!]: "4 \<le> n \<Longrightarrow> nesting_le n Document.write_document"
  unfolding Document.write_document_def by (auto simp: Let_def split: cm_splits intro!: nesting_intros; arith)


end
