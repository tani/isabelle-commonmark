theory Outline
  imports CommonMark_Grammar.Block_Skeleton Container_Frames_Correct CommonMark_Cuts.Block_Budget
begin

section \<open>One reversed stream below the stack of finite summaries\<close>

fun open_beams :: "bc_frame \<Rightarrow> beam list" where
  "open_beams (BFDoc ks) = rev (outline_beams (rev ks))"
| "open_beams (BFQuote ks) = rev (outline_beams (rev ks)) @ [BQuoteStart]"
| "open_beams (BFItem n ks g) = rev (outline_beams (rev (map fst ks))) @ [BItemStart]"
| "open_beams (BFList k s its g) = rev (row_beams (rev (map fst its))) @ [b_list_start s]"

definition frame_beams :: "bc_frame list \<Rightarrow> beam list" where
  "frame_beams fs = concat (map open_beams fs)"

lemma frame_beams_simps [simp]: "frame_beams [] = []" "frame_beams (f#fs) = open_beams f @ frame_beams fs"
  by (simp_all add: frame_beams_def)

lemma mark_beams [simp]: "open_beams (bc_mark f) = open_beams f"
  by (cases f; simp split: list.splits prod.splits if_splits)

lemma setgap_beams [simp]: "open_beams (bc_setgap b f) = open_beams f"
  by (cases f; simp)

lemma flag_beams [simp]: "frame_beams (bfs (bc_flag b c)) = frame_beams (bfs c)"
  by (simp add: frame_beams_def bc_flag_def comp_def)

lemma add_beams: "\<not> list_top (stack_tag f # ts) \<Longrightarrow> open_beams (bc_add b f) = rev (beams b) @ open_beams f"
  by (cases f; simp)

lemma frame_end_list: "frame_end (fr_sum (BFList k s its g)) = BListEnd (s \<noteq> None) (bc_tight its)"
  by (subst fr_tight_sum[of k s its g, symmetric], simp)

lemma pop_beams:
  assumes "bc_wf (f#g#fs)"
  shows "frame_beams (bc_pop (f#g#fs)) = frame_end (fr_sum f) # frame_beams (f#g#fs)"
  using assms
  by (cases f; cases g; simp add: bc_wf_def frame_end_list del: fr_sum.simps(4))
section \<open>Charging the record to live frames\<close>

lemma beam_class_budget: "length (class_events xs) \<le> length xs + 2"
  unfolding class_events_def using length_takeWhile_le[of "\<lambda>x. \<not> event_blank x" xs]
  by (cases "takeWhile (\<lambda>x. \<not> event_blank x) xs") auto

lemma beam_budget:
  "length (beams b) \<le> 7 * block_weight b \<and>
   length (outline_beams bs) \<le> 7 * outline_weight bs \<and>
   length (row_beams its) \<le> 7 * sum_list (map (\<lambda>xs. Suc (outline_weight xs)) its)"
proof (rule block_events_block_stream_item_stream.induct, goal_cases)
  case (4 info body)
  show ?case using beam_class_budget[of info] by (simp; arith)
qed (simp_all add: outline_weight_def; arith)+

lemma beam_frame_budget: "length (open_beams f) \<le> 7 * frame_weight f"
proof (cases f)
  case (BFList k s its g)
  have b: "length (row_beams (rev (map fst its))) \<le> 7 * sum_list (map (\<lambda>(bs,i,h). Suc (outline_weight bs)) its)"
  proof -
    have eq: "(\<lambda>(bs,i,h). Suc (outline_weight bs)) = (\<lambda>x::outline \<times> bool \<times> bool. Suc (outline_weight (fst x)))"
      by (rule ext; auto)
    show ?thesis using beam_budget[of ThematicBreak "[]" "rev (map fst its)"]
      by (simp add: eq rev_map comp_def)
  qed
  show ?thesis using b by (simp add: BFList)
next
  case (BFDoc ks) then show ?thesis using beam_budget[THEN conjunct2, THEN conjunct1, of "rev ks"] by simp
next
  case (BFQuote ks) then show ?thesis using beam_budget[THEN conjunct2, THEN conjunct1, of "rev ks"] by simp
next
  case (BFItem k ks g) then show ?thesis using beam_budget[THEN conjunct2, THEN conjunct1, of "rev (map fst ks)"] by simp
qed

lemma frame_beams_budget: "length (frame_beams fs) \<le> 7 * frames_weight fs"
proof (induction fs)
  case Nil then show ?case by simp
next
  case (Cons f fs) then show ?case using beam_frame_budget[of f] by (simp add: distrib_left)
qed

end
