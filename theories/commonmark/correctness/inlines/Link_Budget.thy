theory Link_Budget
  imports Lexing.Inline_Weight
begin

lemma link_dest_space:
  "ref_dest s = Some (d,r) \<Longrightarrow> length d + length r \<le> length s"
  by (cases s) (auto simp: ref_dest_def simp del: ref_bare.simps split: if_splits
      dest: ref_angle_space ref_bare_space)

lemma link_inline_space:
  assumes "ref_inline_tail s = Some (d,t,r)"
  shows "length d + title_cost t + length r \<le> length s"
proof -
  have dest: "ref_dest (ref_ws x) = Some (a,b) \<Longrightarrow> length a + length b \<le> length x" for x a b
    by (drule link_dest_space) (rule order_trans[OF _ ref_ws_length])
  have title: "ref_title (ref_ws x) = Some (a,b) \<Longrightarrow> length a + length b \<le> length x" for x a b
    by (drule ref_title_space) (meson less_le_trans less_imp_le_nat ref_ws_length)
  have ws: "ref_ws x = c # cs \<Longrightarrow> length cs \<le> length x" for x c cs
    using ref_ws_length[of x] by auto
  from assms show ?thesis
    unfolding ref_inline_tail_def Let_def
    by (auto simp: title_cost_def split: list.splits option.splits if_splits
        dest!: dest title ws ref_title_space; linarith)
qed


lemma link_keyed:
  assumes "length lab \<le> 999" "spec_label lab key" "spec_first rs key t"
  shows "target_cost rs t = 0"
proof -
  have "length key \<le> 2997"
    using assms(1,2) label_key_bound[of lab] by (simp add: label_key_iff; linarith)
  moreover have "find_target rs key = Some t"
    using assms(3) by (simp add: find_target_iff)
  ultimately show ?thesis by (auto simp: target_cost_def keyed_def)
qed

lemma link_scan_label_bound:
  "ref_label_scan s = Some (lab,r) \<Longrightarrow> length lab \<le> 999"
  by (auto simp: ref_label_scan_def ref_label_ok_def split: list.splits option.splits if_splits)

lemma link_raw_label_bound:
  "ref_raw_label_ok lab \<Longrightarrow> length lab \<le> 999"
  by (simp add: ref_raw_label_ok_def ref_label_ok_def)

lemma read_tail_bound:
  assumes "read_tail rs raw after = Some (t,r)"
  shows "target_cost rs t + 16 * length r \<le> 16 * length after"
proof -
  have tail: "spec_link_tail rs raw after t r" using assms by (simp add: read_tail_iff)
  have suffix: "length r \<le> length after" by (rule read_tail_suffix[OF assms])
  from tail suffix show ?thesis
  proof (induction rule: spec_link_tail.induct)
    case (tail_inline after d title rest dd tt refs raw)
    have scan: "length d + title_cost title + length rest \<le> length after"
      by (rule link_inline_space[OF tail_inline.hyps(1)])
    have dest: "length dd \<le> 2 * length d"
      using tail_inline.hyps(2) by (simp add: decode_markup_iff decode_markup_bound)
    have title: "title_cost tt \<le> 2 * title_cost title"
      by (rule title_decode_space[OF tail_inline.hyps(3)])
    have "target_cost refs (Target dd tt) \<le> length dd + title_cost tt"
      using target_cost_le[of refs "Target dd tt"] by (simp add: local_cost_def)
    with scan dest title show ?case by linarith
  next
    case (tail_full after lab rest key refs tgt raw)
    have "target_cost refs tgt = 0"
      by (rule link_keyed[OF link_scan_label_bound[OF tail_full.hyps(2)] tail_full.hyps(3,4)])
    with tail_full.prems show ?case by simp
  next
    case (tail_collapsed after rest raw key refs tgt)
    have "target_cost refs tgt = 0"
      by (rule link_keyed[OF link_raw_label_bound[OF tail_collapsed.hyps(3)] tail_collapsed.hyps(4,5)])
    with tail_collapsed.prems show ?case by simp
  next
    case (tail_shortcut after raw key refs tgt)
    have "target_cost refs tgt = 0"
      by (rule link_keyed[OF link_raw_label_bound[OF tail_shortcut.hyps(3)] tail_shortcut.hyps(4,5)])
    then show ?case by simp
  qed
qed

end
