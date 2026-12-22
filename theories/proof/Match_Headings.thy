theory Match_Headings
  imports CommonMark_Spec.Spec_Blocks CommonMark_Convert.Convert_Render
begin

section \<open>Heading levels in reachable outlines\<close>

text \<open>Carry the renderer's domain condition through every open container,
  not only through paragraphs and headings at document level. An open leaf
  cannot already be a heading: headings are committed as soon as recognized.\<close>

lemma cvr_ok_blocks_iff: "cvr_ok_blocks bs \<longleftrightarrow> (\<forall>b \<in> set bs. cvr_ok_block b)"
  by (induction bs) auto

lemma cvr_ok_items_iff: "cvr_ok_items items \<longleftrightarrow> (\<forall>bs \<in> set items. cvr_ok_blocks bs)"
  by (induction items) auto

lemma cvr_ok_map: "cvr_ok_block (map_block f b) = cvr_ok_block b"
  by (induction b) (auto simp: cvr_ok_blocks_iff cvr_ok_items_iff)

lemma cvr_ok_map_blocks:
  "cvr_ok_blocks (map (map_block f) bs) = cvr_ok_blocks bs"
  by (simp add: cvr_ok_blocks_iff cvr_ok_map)

fun frame_ok :: "blk_frame \<Rightarrow> bool" where
  "frame_ok (FDoc bs) = cvr_ok_blocks bs"
| "frame_ok (FQuote bs) = cvr_ok_blocks bs"
| "frame_ok (FItem n children gap) = cvr_ok_blocks (map fst children)"
| "frame_ok (FList key st items gap) = cvr_ok_items (map fst items)"

abbreviation frames_ok :: "blk_frame list \<Rightarrow> bool" where
  "frames_ok fs \<equiv> list_all frame_ok fs"

lemma frame_add_ok:
  "frame_ok f \<Longrightarrow> cvr_ok_block b \<Longrightarrow> frame_ok (blk_add b f)"
  by (cases f) (simp_all add: cvr_ok_blocks_iff)

lemma pop_ok:
  "frames_ok fs \<Longrightarrow> frames_ok (blk_pop fs)"
  by (induction fs rule: blk_pop.induct)
     (auto simp: cvr_ok_items_iff intro: frame_add_ok)

lemma flag_ok [simp]: "frame_ok (blk_setgap b f) = frame_ok f"
  by (cases f) auto

lemma frames_flag_ok [simp]: "frames_ok (cfs (blk_flag b c)) = frames_ok (cfs c)"
  by (simp add: blk_flag_def list_all_iff)

lemma mark_ok: assumes "frame_ok f" shows "frame_ok (blk_mark f)"
  using assms
proof (cases f)
  case (FItem n children gap)
  with assms show ?thesis by (cases children rule: rev_cases) (auto simp: cvr_ok_blocks_iff)
next
  case (FList key st items gap)
  with assms show ?thesis by (cases items rule: rev_cases) (auto simp: cvr_ok_items_iff split: prod.splits)
qed simp_all

lemma push_ok: "frames_ok fs \<Longrightarrow> frames_ok (blk_push os fs)"
proof (induction os arbitrary: fs)
  case Nil
  then show ?case by simp
next
  case (Cons x os)
  show ?case unfolding blk_push.simps
    by (rule Cons.IH) (use Cons.prems in \<open>auto split: blk_open.splits list.splits blk_frame.splits if_splits\<close>)
qed

lemma close_leaf_ok:
  "blk_close_leaf c d \<Longrightarrow> frames_ok (cfs c) \<Longrightarrow> frames_ok (cfs d)"
  by (cases rule: blk_close_leaf.cases) (auto simp: blk_adds_def intro!: frame_add_ok split: if_splits)

lemma close_to_ok:
  "blk_close_to n c d \<Longrightarrow> frames_ok (cfs c) \<Longrightarrow> frames_ok (cfs d)"
  by (induction rule: blk_close_to.induct) (auto dest: close_leaf_ok pop_ok)

lemma chain_heading_ok:
  "blk_chain ipl ipt l os t l' \<Longrightarrow> t = TAtx n body \<Longrightarrow> 1 \<le> n \<and> n \<le> 6"
  by (induction rule: blk_chain.induct) (auto simp: blk_term_start_def blk_atx_def)

lemma term_ok:
  "blk_chain ipl ipt l os t l' \<Longrightarrow> frames_ok fs \<Longrightarrow>
   frames_ok (cfs (blk_term_eff t l' (Cfg fs LNone rf)))"
  by (cases fs; cases t) (auto intro!: frame_add_ok dest: chain_heading_ok split: if_splits)

lemma setext_ok: "blk_setext ls l n rest ds \<Longrightarrow> cvr_ok_block (Heading n rest)"
  by (auto simp: blk_setext_def blk_underline_def)

lemma line_ok:
  assumes "blk_line c l d" "frames_ok (cfs c)"
  shows "frames_ok (cfs d)"
  using assms
proof (cases rule: blk_line.cases)
  case (line_start fs lf k l1 os t l2 rf f1 fs2 rf1)
  have "frames_ok (cfs (Cfg (f1 # fs2) LNone rf1))"
    using line_start assms by (meson close_to_ok)
  then have "frames_ok (blk_push os (blk_mark f1 # fs2))" by (intro push_ok) (auto intro: mark_ok)
  then show ?thesis using line_start by (metis frames_flag_ok term_ok)
qed (auto intro!: frame_add_ok intro: setext_ok
    dest: close_leaf_ok[where c="Cfg _ _ _", simplified] close_to_ok[where c="Cfg _ _ _", simplified])

lemma run_ok:
  "blk_run c ls d \<Longrightarrow> frames_ok (cfs c) \<Longrightarrow> frames_ok (cfs d)"
  by (induction rule: blk_run.induct) (auto intro: line_ok)

theorem headings_in_range:
  assumes "spec_blocks ls bs refs"
  shows "cvr_ok_blocks bs"
proof -
  obtain c where run: "blk_run (Cfg [FDoc []] LNone []) ls c"
    and eof: "blk_close_to 1 c (Cfg [FDoc bs] LNone refs)"
    using assms unfolding spec_blocks_def by blast
  have "frames_ok (cfs (Cfg [FDoc bs] LNone refs))"
    by (rule close_to_ok[OF eof], rule run_ok[OF run]) simp
  then show ?thesis by simp
qed

end
