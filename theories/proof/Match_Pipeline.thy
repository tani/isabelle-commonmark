theory Match_Pipeline
  imports CommonMark_Spec.Specification Match_Normalize Match_Headings
begin

section \<open>From local characterizations to a document judgment\<close>

text \<open>The inline judgment is lifted by the datatype relator. A graph on
  leaf contents therefore induces a graph on entire documents, preserving
  order, nesting, and the other fields of every constructor.\<close>

lemma resolve_graph:
  assumes "\<And>s is. spec_inlines defs s is \<longleftrightarrow> f s = is"
  shows "spec_resolve defs bs d \<longleftrightarrow> map (map_block f) bs = d"
proof -
  have graph: "spec_inlines defs = (\<lambda>s is. f s = is)" using assms by auto
  have "map (map_block f) bs = d \<longleftrightarrow> list_all2 (rel_block (=)) (map (map_block f) bs) d"
    by (simp only: block.rel_eq list_all2_eq[symmetric])
  then show ?thesis by (simp only: spec_resolve_def list_all2_map1 block.rel_map graph)
qed

text \<open>Factor out the three remaining stage obligations. The rendering
  characterization is needed only for trees with valid heading levels; this
  is a consequence of block recognition, not a restriction on source text.\<close>

lemma pipeline_composition:
  assumes blocks: "\<And>ls bs defs. spec_blocks ls bs defs \<longleftrightarrow> block_scan ls = (bs,defs)"
    and inlines: "\<And>defs s out. spec_inlines defs s out \<longleftrightarrow> inline_scan defs s = out"
    and render: "\<And>d h. cvr_ok_blocks d \<Longrightarrow> (spec_render d h \<longleftrightarrow> emit_doc d = h)"
  shows "commonmark xs ys \<longleftrightarrow> (case block_scan (normalize xs) of
            (bs,defs) \<Rightarrow> emit_doc (map (map_block (inline_scan defs)) bs) = ys)"
proof -
  obtain bs defs where scan: "block_scan (normalize xs) = (bs,defs)" by (cases "block_scan (normalize xs)")
  have ok: "cvr_ok_blocks (map (map_block (inline_scan defs)) bs)"
    unfolding cvr_ok_map_blocks by (rule headings_in_range[of "normalize xs" bs defs]) (simp add: blocks scan)
  show ?thesis
    by (simp add: commonmark_def normalize_agreement blocks scan resolve_graph[OF inlines] render[OF ok])
qed

end
