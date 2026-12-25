theory Link_Budget
  imports CommonMark_Lexical.Inline_Weight CommonMark_Lookahead.Reference_Scan_Bounds
begin

lemma link_keyed:
  assumes "length lab \<le> 999" "find_target rs (label_key lab) = Some t"
  shows "target_cost rs t = 0"
proof -
  have "length (label_key lab) \<le> 2997" using assms(1) label_key_bound[of lab] by linarith
  with assms(2) show ?thesis by (auto simp: target_cost_def keyed_def)
qed

lemma rd_lookup_keyed:
  assumes "rd_lookup rs lab rest = Some (t,r)" "length lab \<le> 999"
  shows "target_cost rs t = 0"
  using assms link_keyed by (auto simp: rd_lookup_def)

lemma rd_reference_keyed:
  assumes "rd_reference refs raw after = Some (t,r)"
  shows "target_cost refs t = 0"
proof -
  have L: "rd_label_scan x = Some (lab,rest) \<Longrightarrow> rd_lookup refs lab rest = Some (t,r) \<Longrightarrow>
      target_cost refs t = 0" for x lab rest
    by (rule rd_lookup_keyed[OF _ rd_label_scan_bound])
  have R: "rd_raw_ok raw \<Longrightarrow> rd_lookup refs raw y = Some (t,r) \<Longrightarrow> target_cost refs t = 0" for y
    by (rule rd_lookup_keyed[OF _ rd_raw_label_bound])
  from assms show ?thesis
    unfolding rd_reference_def
    by (fastforce split: list.splits option.splits if_splits intro: L R)
qed

lemma read_tail_bound:
  assumes "read_tail rs raw after = Some (t,r)"
  shows "target_cost rs t + 16 * length r \<le> 16 * length after"
proof (cases "rd_inline_tail after")
  case (Some x)
  obtain d title rest where x: "x = (d,title,rest)" by (cases x) auto
  have scan: "rd_inline_tail after = Some (d,title,rest)" using Some x by simp
  have res: "t = Target (decode_markup d) (map_option decode_markup title)" "r = rest"
    using assms scan by (simp_all add: read_tail_def)
  have space: "length d + title_cost title + length rest \<le> length after"
    by (rule rd_inline_space[OF scan])
  have dest: "length (decode_markup d) \<le> 2 * length d" by (rule decode_markup_bound)
  have ttl: "title_cost (map_option decode_markup title) \<le> 2 * title_cost title"
    by (rule title_decode_space)
  have "target_cost rs t \<le> length (decode_markup d) + title_cost (map_option decode_markup title)"
    using target_cost_le[of rs t] res(1) by (simp add: local_cost_def)
  with space dest ttl show ?thesis unfolding res(2) by linarith
next
  case None
  then have "rd_reference rs raw after = Some (t,r)" using assms by (simp add: read_tail_def)
  then have "target_cost rs t = 0" by (rule rd_reference_keyed)
  moreover have "length r \<le> length after" by (rule read_tail_suffix[OF assms])
  ultimately show ?thesis by simp
qed

end
