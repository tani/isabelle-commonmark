theory Ordered_Start_Bound
  imports CommonMark_Attributes.Block_Attributes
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
  shows "bc_val ds \<le> 999999999"
proof -
  have "bc_val ds < 10 ^ length ds"
    using ordered_fold_bound[OF assms(1), of 0] by (simp add: bc_val_def)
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
  "bc_marker xs = Some (key, st, w, after) \<Longrightarrow> ordered_start st"
  unfolding bc_marker_def ordered_start_def
  by (auto simp: Let_def dest: set_takeWhileD intro!: ordered_digits_bound
      split: list.splits if_splits)
     (auto simp: list_all_iff dest: set_takeWhileD)

lemma ordered_item_bound:
  assumes "bc_item ip l = Some (key, st, need, l')"
  shows "ordered_start st"
proof -
  obtain key0 w after where "bc_marker (bc_rest l) = Some (key0, st, w, after)"
    using assms unfolding bc_item_def by (auto simp: Let_def split: if_splits option.splits)
  then show ?thesis by (rule ordered_marker_bound)
qed

end
