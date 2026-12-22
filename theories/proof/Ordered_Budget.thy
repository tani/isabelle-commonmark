theory Ordered_Budget
  imports CommonMark_Spec.Spec_Blocks
begin

section \<open>Ordered-list start bounds\<close>

lemma ordered_fold_bound:
  assumes "list_all ascii_digit ds"
  shows "foldl (\<lambda>n c. 10 * n + (point c - 48)) n ds < 10 ^ length ds * (n + 1)"
  using assms
proof (induction ds arbitrary: n)
  case Nil
  then show ?case by simp
next
  case (Cons c ds)
  have digit: "point c - 48 \<le> 9"
    using Cons.prems by (auto simp: ascii_digit_def)
  have bound: "foldl (\<lambda>n c. 10 * n + (point c - 48)) (10 * n + (point c - 48)) ds <
      10 ^ length ds * ((10 * n + (point c - 48)) + 1)"
    by (rule Cons.IH) (use Cons.prems in simp)
  have step: "10 * n + (point c - 48) + 1 \<le> 10 * (n + 1)"
    using digit by (simp add: algebra_simps)
  have scaled: "10 ^ length ds * (10 * n + (point c - 48) + 1) \<le>
      10 ^ length ds * (10 * (n + 1))"
    by (rule mult_left_mono[OF step]) simp
  show ?case using bound scaled
    by (simp only: foldl_Cons length_Cons power_Suc; simp add: mult.assoc mult.commute; linarith)
qed

lemma ordered_digits_bound:
  assumes "list_all ascii_digit ds" "length ds \<le> 9"
  shows "blk_digits_val ds \<le> 999999999"
proof -
  have "blk_digits_val ds < 10 ^ length ds"
    using ordered_fold_bound[OF assms(1), of 0] by (simp add: blk_digits_val_def)
  moreover have "10 ^ length ds \<le> (10::nat) ^ 9"
    using assms(2) by (rule power_increasing) simp
  ultimately show ?thesis by simp
qed


definition ordered_start :: "nat option \<Rightarrow> bool" where
  "ordered_start st = (case st of None \<Rightarrow> True | Some n \<Rightarrow> n \<le> 999999999)"

primrec ordered_ok :: "'a block \<Rightarrow> bool" where
  "ordered_ok (Paragraph x) = True"
| "ordered_ok (Heading n x) = True"
| "ordered_ok ThematicBreak = True"
| "ordered_ok (CodeBlock i b) = True"
| "ordered_ok (RawBlock s) = True"
| "ordered_ok (BlockQuote bs) = list_all ordered_ok bs"
| "ordered_ok (ListBlock st tight items) =
     (ordered_start st \<and> list_all (list_all ordered_ok) items)"

lemma ordered_marker_bound:
  "blk_marker xs key st w after \<Longrightarrow> ordered_start st"
  unfolding blk_marker_def ordered_start_def
  by (auto dest: ordered_digits_bound)

lemma ordered_item_bound:
  "blk_item_start ip l key st need l' \<Longrightarrow> ordered_start st"
  unfolding blk_item_start_def by (auto dest: ordered_marker_bound)

fun ordered_open_ok :: "blk_open \<Rightarrow> bool" where
  "ordered_open_ok OQuote = True"
| "ordered_open_ok (OItem key st need) = ordered_start st"

lemma ordered_chain_ok:
  "blk_chain ipl ipt l os t l' \<Longrightarrow> list_all ordered_open_ok os"
  by (induction rule: blk_chain.induct) (auto dest: ordered_item_bound)

fun ordered_frame_ok :: "blk_frame \<Rightarrow> bool" where
  "ordered_frame_ok (FDoc bs) = list_all ordered_ok bs"
| "ordered_frame_ok (FQuote bs) = list_all ordered_ok bs"
| "ordered_frame_ok (FItem n children gap) = list_all ordered_ok (map fst children)"
| "ordered_frame_ok (FList key st items gap) =
     (ordered_start st \<and> list_all (list_all ordered_ok) (map fst items))"

abbreviation ordered_frames_ok :: "blk_frame list \<Rightarrow> bool" where
  "ordered_frames_ok fs \<equiv> list_all ordered_frame_ok fs"

lemma ordered_frame_add:
  "ordered_frame_ok f \<Longrightarrow> ordered_ok b \<Longrightarrow> ordered_frame_ok (blk_add b f)"
  by (cases f) simp_all

lemma ordered_pop:
  "ordered_frames_ok fs \<Longrightarrow> ordered_frames_ok (blk_pop fs)"
  by (induction fs rule: blk_pop.induct)
     (auto intro: ordered_frame_add)

lemma ordered_flag_frame [simp]: "ordered_frame_ok (blk_setgap b f) = ordered_frame_ok f"
  by (cases f) auto

lemma ordered_flag [simp]:
  "ordered_frames_ok (cfs (blk_flag b c)) = ordered_frames_ok (cfs c)"
  by (simp add: blk_flag_def list_all_iff)

lemma ordered_mark:
  assumes "ordered_frame_ok f" shows "ordered_frame_ok (blk_mark f)"
  using assms
proof (cases f)
  case (FItem n children gap)
  with assms show ?thesis by (cases children rule: rev_cases) auto
next
  case (FList key st items gap)
  with assms show ?thesis by (cases items rule: rev_cases) (auto split: prod.splits)
qed simp_all

lemma ordered_push:
  "list_all ordered_open_ok os \<Longrightarrow> ordered_frames_ok fs \<Longrightarrow>
   ordered_frames_ok (blk_push os fs)"
proof (induction os arbitrary: fs)
  case Nil
  then show ?case by simp
next
  case (Cons x os)
  show ?case unfolding blk_push.simps
    by (rule Cons.IH) (use Cons.prems in \<open>auto split: blk_open.splits list.splits blk_frame.splits if_splits\<close>)
qed


lemma ordered_close_leaf:
  "blk_close_leaf c d \<Longrightarrow> ordered_frames_ok (cfs c) \<Longrightarrow> ordered_frames_ok (cfs d)"
  by (cases rule: blk_close_leaf.cases)
     (auto simp: blk_adds_def intro!: ordered_frame_add split: if_splits)

lemma ordered_close_to:
  "blk_close_to n c d \<Longrightarrow> ordered_frames_ok (cfs c) \<Longrightarrow> ordered_frames_ok (cfs d)"
  by (induction rule: blk_close_to.induct) (auto dest: ordered_close_leaf ordered_pop)

lemma ordered_term:
  "ordered_frames_ok fs \<Longrightarrow> ordered_frames_ok (cfs (blk_term_eff t l (Cfg fs LNone rf)))"
  by (cases fs; cases t) (auto intro!: ordered_frame_add split: if_splits)

lemma ordered_line:
  assumes "blk_line c l d" "ordered_frames_ok (cfs c)"
  shows "ordered_frames_ok (cfs d)"
  using assms
proof (cases rule: blk_line.cases)
  case (line_start fs lf k l1 os t l2 rf f1 fs2 rf1)
  have closed: "ordered_frames_ok (cfs (Cfg (f1 # fs2) LNone rf1))"
    using line_start assms by (meson ordered_close_to)
  have opens: "list_all ordered_open_ok os"
    using line_start by (auto dest: ordered_chain_ok)
  have pushed: "ordered_frames_ok (blk_push os (blk_mark f1 # fs2))"
    by (rule ordered_push[OF opens]) (use closed in \<open>auto intro: ordered_mark\<close>)
  have "ordered_frames_ok (cfs (blk_term_eff t l2
      (Cfg (blk_push os (blk_mark f1 # fs2)) LNone rf1)))"
    by (rule ordered_term[OF pushed])
  then show ?thesis using line_start by simp
qed (auto intro!: ordered_frame_add
    dest: ordered_close_leaf[where c="Cfg _ _ _", simplified]
          ordered_close_to[where c="Cfg _ _ _", simplified])

lemma ordered_run:
  "blk_run c ls d \<Longrightarrow> ordered_frames_ok (cfs c) \<Longrightarrow> ordered_frames_ok (cfs d)"
  by (induction rule: blk_run.induct) (auto intro: ordered_line)

theorem ordered_in_range:
  assumes "spec_blocks ls bs ds"
  shows "list_all ordered_ok bs"
proof -
  obtain c where run: "blk_run (Cfg [FDoc []] LNone []) ls c"
    and eof: "blk_close_to 1 c (Cfg [FDoc bs] LNone ds)"
    using assms unfolding spec_blocks_def by blast
  have "ordered_frames_ok (cfs (Cfg [FDoc bs] LNone ds))"
    by (rule ordered_close_to[OF eof], rule ordered_run[OF run]) simp
  then show ?thesis by simp
qed

end
