theory Inline_Tail_Cost
  imports CommonMark_Tape.Tape_Target Link_Budget
begin

lemma title_text_cost: "length (title_text t) = title_cost t"
  by (cases t) (simp_all add: title_text_def title_cost_def)

lemma rd_inline_cost:
  assumes scan: "rd_inline_tail after = Some (raw_d, raw_t, rest)"
  shows "length (decode_markup raw_d) +
    length (title_text (map_option decode_markup raw_t)) \<le>
    4 * (length after - length rest)"
proof -
  have space: "length raw_d + title_cost raw_t + length rest \<le> length after"
    using scan by (simp add: mr_inline_tail link_inline_space)
  have dest: "length (decode_markup raw_d) \<le> 2 * length raw_d"
    by (rule decode_markup_bound)
  have title: "title_cost (map_option decode_markup raw_t) \<le> 2 * title_cost raw_t"
    by (rule title_decode_space) (simp add: mr_decode_opt)
  from space dest title show ?thesis
    unfolding title_text_cost by linarith
qed


corollary read_tail_inline_cost:
  assumes "rd_inline_tail after \<noteq> None"
    and "read_tail refs raw after = Some (Target d t, rest)"
  shows "length d + length (title_text t) \<le> 4 * (length after - length rest)"
  using assms rd_inline_cost
  by (auto simp: read_tail_def split: option.splits prod.splits)

end
