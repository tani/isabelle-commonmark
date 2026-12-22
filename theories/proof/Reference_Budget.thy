theory Reference_Budget
  imports Correspondence.Reference Decode_Budget
begin

section \<open>Packing definitions without copying targets into their uses\<close>

definition title_cost :: "source option \<Rightarrow> nat" where
  "title_cost t = (case t of None \<Rightarrow> 0 | Some v \<Rightarrow> length v)"

lemma ref_label_space:
  "ref_label_scan s = Some (x,r) \<Longrightarrow> length x + length r < length s"
  by (auto simp: ref_label_scan_def dest: ref_label_extent split: list.splits option.splits if_splits)

lemma ref_title_space:
  "ref_title s = Some (x,r) \<Longrightarrow> length x + length r < length s"
  by (auto simp: ref_title_def dest: ref_title_extent split: list.splits option.splits if_splits)

lemma ref_angle_space: "ref_angle s = Some (x,r) \<Longrightarrow> length x + length r < length s"
  by (drule ref_angle_extent) simp
lemma ref_bare_space: "ref_bare n s = Some (x,r) \<Longrightarrow> length x + length r \<le> length s"
  by (drule ref_bare_extent) simp

lemma ref_scan_space:
  assumes "ref_def_scan s = Some (lab, d, t, r)"
  shows "Suc (length lab + length d + title_cost t + length r) \<le> length s"
proof -
  have ws: "ref_ws x = c # cs \<Longrightarrow> length cs < length x" for x c cs
    using ref_ws_length[of x] by auto
  have title: "ref_title (ref_ws x) = Some (a,b) \<Longrightarrow> length a + length b < length x" for x a b
    by (drule ref_title_space) (rule less_le_trans[OF _ ref_ws_length])
  from assms show ?thesis
    unfolding ref_def_scan_def Let_def
    by (auto simp: title_cost_def simp del: ref_bare.simps split: option.splits prod.splits list.splits if_splits
          dest!: ref_label_space ref_angle_space ref_bare_space title ref_eol_length ws; linarith)
qed

lemma title_decode_space: "ref_decode_opt t tt \<Longrightarrow> title_cost tt \<le> 2 * title_cost t"
  by (cases t) (auto simp: mr_decode_opt title_cost_def decode_markup_bound)

lemma ref_partition:
  assumes "spec_definitions s ds rest"
  shows "4 * length rest + sum_list (map (\<lambda>(k,t). Suc (length k + length (destination t) + (case link_title t of None \<Rightarrow> 0 | Some v \<Rightarrow> length v))) ds) \<le> 4 * length s"
  using assms
proof (induction rule: spec_definitions.induct)
  case def_stop then show ?case by simp
next
  case (def_step x lab d t r k dd tt refs rest)
  have key: "length k \<le> 3 * length lab" using def_step.hyps(2) by (simp add: label_key_iff label_key_bound)
  have dest: "length dd \<le> 2 * length d" using def_step.hyps(3) by (simp add: decode_markup_iff decode_markup_bound)
  have title: "title_cost tt \<le> 2 * title_cost t" by (rule title_decode_space[OF def_step.hyps(4)])
  from ref_scan_space[OF def_step.hyps(1)] key dest title def_step.IH show ?case
    by (simp only: title_cost_def list.map sum_list.Cons prod.case target.sel; linarith)
qed

theorem read_defs_partition:
  "read_defs s = (ds, rest) \<Longrightarrow> 4 * length rest + sum_list (map (\<lambda>(k,t). Suc (length k + length (destination t) + (case link_title t of None \<Rightarrow> 0 | Some v \<Rightarrow> length v))) ds) \<le> 4 * length s"
  by (rule ref_partition) (simp only: read_defs_iff)

theorem read_defs_bound:
  "read_defs s = (ds, rest) \<Longrightarrow> length rest + sum_list (map (\<lambda>(k,t). Suc (length k + length (destination t) + (case link_title t of None \<Rightarrow> 0 | Some v \<Rightarrow> length v))) ds) \<le> 4 * length s"
  by (drule read_defs_partition) linarith

end
