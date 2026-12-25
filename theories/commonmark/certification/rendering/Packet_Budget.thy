theory Packet_Budget
  imports Document_Rendering_Correct CommonMark_Inlines.Inline_Output_Bound
begin

section \<open>Relational field annotations\<close>

text \<open>A document is annotated field by field: every leaf text is related to its
  inline content by the local scan contract. Existence and uniqueness of the
  annotation of each leaf are theorems about that contract.\<close>

lemma rel_block_fun:
  assumes "\<And>x y. R x y \<Longrightarrow> y = g x" "rel_block R b c"
  shows "c = map_block g b"
proof -
  have "rel_block (\<lambda>x y. g x = y) b c"
    by (rule block.rel_mono_strong[OF assms(2)]) (use assms(1) in auto)
  then have "rel_block (=) (map_block g b) c"
    by (simp add: block.rel_map)
  then show ?thesis by (simp add: block.rel_eq)
qed

lemma list_rel_block_fun:
  assumes "\<And>x y. R x y \<Longrightarrow> y = g x" "list_all2 (rel_block R) bs cs"
  shows "cs = map (map_block g) bs"
  using assms(2) by (induction rule: list_all2_induct) (auto simp: rel_block_fun[OF assms(1)])

lemma rel_block_total:
  assumes "\<And>s. R s (g s)"
  shows "rel_block R b (map_block g b)"
proof -
  have "rel_block (\<lambda>x y. R x (g y)) b b"
    by (rule block.rel_refl_strong) (simp add: assms)
  then show ?thesis by (simp add: block.rel_map)
qed

lemma list_rel_block_total:
  assumes "\<And>s. R s (g s)"
  shows "list_all2 (rel_block R) bs (map (map_block g) bs)"
proof (induction bs)
  case Nil show ?case by simp
next
  case (Cons b bs) show ?case using Cons rel_block_total[of R g b, OF assms] by simp
qed

lemma cvi_field_total: "\<exists>out. cvi_field rs s out"
proof -
  let ?n = "max (8192 * (length s + 1)) (length (ref_tape rs))"
  have cap: "8192 * (length s + 1) \<le> ?n" and refs: "length (ref_tape rs) \<le> ?n" by simp_all
  show ?thesis by (rule inline_field_derives[OF cap refs]) blast
qed

lemma field_choice: "\<exists>g. \<forall>s. cvi_field rs s (g s)"
  by (rule choice) (rule allI, rule cvi_field_total)

lemma annotation_function:
  assumes fields: "\<And>s. cvi_field rs s (g s)" and doc: "list_all2 (rel_block (cvi_field rs)) bs doc"
  shows "doc = map (map_block g) bs"
  by (rule list_rel_block_fun[OF _ doc]) (use fields cvi_field_unique in blast)

lemma field_annotations: "\<exists>doc. list_all2 (rel_block (cvi_field rs)) bs doc"
proof -
  obtain g where g: "\<And>s. cvi_field rs s (g s)" using field_choice by blast
  show ?thesis by (rule exI[of _ "map (map_block g) bs"]) (rule list_rel_block_total[of "cvi_field rs" g bs, OF g])
qed

section \<open>Bounds for a document awaiting emission\<close>

lemma inline_output_bound:
  assumes "cvi_field rs x out"
  shows "bounded_events rs (inline_stream False out) (48160 * length x)"
proof -
  have small: "3010 * iw_list rs out \<le> 3010 * (16 * length x)"
    by (intro mult_left_mono cvi_field_bound[OF assms]) simp
  show ?thesis by (rule bounded_mono[OF inline_packing[folded bounded_events_def]])
    (use small in \<open>simp add: mult.assoc[symmetric]\<close>)
qed

lemma stream_map:
  "block_events f tight (map_block g b) = block_events (f \<circ> g) tight b \<and>
   block_stream f tight (map (map_block g) bs) = block_stream (f \<circ> g) tight bs \<and>
   item_stream f tight (map (map (map_block g)) its) = item_stream (f \<circ> g) tight its"
proof -
  have "(\<forall>t. block_events f t (map_block g b) = block_events (f \<circ> g) t b) \<and>
     (\<forall>t. block_stream f t (map (map_block g) bs) = block_stream (f \<circ> g) t bs) \<and>
     (\<forall>t. item_stream f t (map (map (map_block g)) its) = item_stream (f \<circ> g) t its)"
    by (rule block_events_block_stream_item_stream.induct) simp_all
  then show ?thesis by blast
qed

lemma outline_output_bound:
  assumes valid: "cvr_ok_blocks bs" "list_all ordered_ok bs"
    and doc: "list_all2 (rel_block (cvi_field rs)) bs doc"
  shows "bounded_events rs (block_stream (inline_stream False) False doc) (48160 * outline_weight bs)"
proof -
  obtain g where g: "\<And>s. cvi_field rs s (g s)" using field_choice by blast
  let ?f = "inline_stream False \<circ> g"
  have leaf: "\<And>x. bounded_events rs (?f x) (48160 * length x)"
    using inline_output_bound[OF g] by simp
  have bound: "bounded_events rs (block_stream ?f False bs) (48160 * outline_weight bs)"
    using structural_packing[OF leaf, where bs=bs] valid by blast
  show ?thesis
    using bound stream_map[of "inline_stream False" False g _ bs] annotation_function[OF g doc] by simp
qed

text \<open>The constants are intentionally conservative: one reserved key of
  up to 999 three-scalar folds per link, sixteen units per source scalar
  for inline work, and forty per original scalar for block structure.\<close>

theorem packed_document_bound:
  assumes valid: "cvr_ok_blocks bs" "list_all ordered_ok bs"
    and costs: "outline_weight bs + reference_weight rs \<le> 40 * (length xs + 1)"
    and doc: "list_all2 (rel_block (cvi_field rs)) bs doc"
  obtains ps where
    "expands rs ps (block_stream (inline_stream False) False doc)"
    "length (pack ps :: unit symbol list) \<le> 1926400 * (length xs + 1)"
    "length (ref_tape rs) \<le> 80 * (length xs + 1)"
proof -
  obtain ps where good: "expands rs ps (block_stream (inline_stream False) False doc)"
      and size: "length (pack ps :: unit symbol list) \<le> 48160 * outline_weight bs"
    using outline_output_bound[OF valid doc] unfolding bounded_events_def by blast
  have packets: "length (pack ps :: unit symbol list) \<le> 1926400 * (length xs + 1)"
    using costs size by linarith
  have defs: "length (ref_tape rs) \<le> 80 * (length xs + 1)"
    using costs reference_symbols[of rs] by linarith
  show thesis by (rule that[OF good packets defs])
qed

theorem write_document_derives:
  assumes valid: "cvr_ok_blocks bs" "list_all ordered_ok bs" and refs: "length (ref_tape rs) \<le> n"
    and room: "8192 * (140 * outline_weight bs + 1) \<le> n"
    and doc: "list_all2 (rel_block (cvi_field rs)) bs doc"
  shows "\<exists>u. derives n write_document (page_start (rev (outline_beams bs)) (rev (ref_tape rs)))
     (walk True (block_stream (inline_stream False) False doc)) u"
proof -
  obtain g where g: "\<And>s. cvi_field rs s (g s)" using field_choice by blast
  let ?f = "inline_stream False \<circ> g"
  have correct: "reads_fields rs ?f" unfolding reads_fields_def
  proof (intro allI impI)
    fix s a
    assume ann: "cvi_field rs s a"
    show "?f s = inline_stream False a" by (simp only: comp_apply cvi_field_unique[OF g ann])
  qed
  have eq: "block_stream (inline_stream False) False doc = block_stream ?f False bs"
    using stream_map[of "inline_stream False" False g _ bs] annotation_function[OF g doc] by simp
  show ?thesis unfolding eq using page_contract[where f="?f", OF valid refs room] correct by blast
qed

end
