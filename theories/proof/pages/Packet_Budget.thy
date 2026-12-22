theory Packet_Budget
  imports Blocks.Block_Packing Inlines.Inline_Budget
begin

section \<open>Bounds for a document awaiting emission\<close>

lemma inline_output_bound:
  "bounded_events rs (inline_stream False (parse_inlines rs x)) (48160 * length x)"
proof -
  have small: "3010 * iw_list rs (parse_inlines rs x) \<le> 3010 * (16 * length x)"
    by (intro mult_left_mono parse_inlines_bound) simp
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
  assumes good: "spec_blocks ls bs rs"
  shows "bounded_events rs (block_stream (inline_stream False) False (map (map_block (parse_inlines rs)) bs))
       (48160 * outline_weight bs)"
proof -
  let ?f = "inline_stream False \<circ> parse_inlines rs"
  have leaf: "\<And>x. bounded_events rs (?f x) (48160 * length x)" by (simp add: inline_output_bound)
  have bound: "bounded_events rs (block_stream ?f False bs) (48160 * outline_weight bs)"
    using structural_packing[OF leaf, where bs=bs] headings_in_range[OF good] ordered_in_range[OF good] by blast
  show ?thesis using bound stream_map[of "inline_stream False" False "parse_inlines rs" _ bs] by simp
qed

text \<open>The constants are intentionally conservative: one reserved key of
  up to 999 three-scalar folds per link, sixteen units per source scalar
  for inline work, and forty per original scalar for block structure.\<close>

theorem packed_document_bound:
  assumes scan: "read_blocks (normalize xs) = (bs,rs)"
    and shape: "spec_blocks (normalize xs) bs rs"
  obtains ps where
    "expands rs ps (block_stream (inline_stream False) False (map (map_block (parse_inlines rs)) bs))"
    "length (pack ps :: unit symbol list) \<le> 1926400 * (length xs + 1)"
    "length (ref_tape rs) \<le> 80 * (length xs + 1)"
proof -
  have costs: "outline_weight bs + reference_weight rs \<le> 40 * (length xs + 1)"
    using read_blocks_normalized_budget[of xs] by (simp only: scan fst_conv snd_conv)
  obtain ps where good: "expands rs ps (block_stream (inline_stream False) False (map (map_block (parse_inlines rs)) bs))"
      and size: "length (pack ps :: unit symbol list) \<le> 48160 * outline_weight bs"
    using outline_output_bound[OF shape] unfolding bounded_events_def by blast
  have packets: "length (pack ps :: unit symbol list) \<le> 1926400 * (length xs + 1)"
    using costs size by linarith
  have defs: "length (ref_tape rs) \<le> 80 * (length xs + 1)"
    using costs reference_symbols[of rs] by linarith
  show thesis by (rule that[OF good packets defs])
qed

end
