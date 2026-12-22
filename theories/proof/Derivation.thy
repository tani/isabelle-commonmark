theory Derivation
  imports Correspondence.Converter_Agreement Blocks.Render_Agreement
begin

section \<open>Checking a supplied document and HTML against the stage judgments\<close>

text \<open>The checker reconstructs the normalized lines and ordered definition
  witnesses from the source. The block relator compares the supplied tree
  constructor by constructor, checking each inline field against its own
  source. For serialization the checker consumes the proposed output one
  event at a time, including the line boundary state. It does not call the
  document parser, converter or serializer.\<close>

fun check_events :: "bool \<Rightarrow> event list \<Rightarrow> html \<Rightarrow> bool" where
  "check_events f [] ys = (ys = [])"
| "check_events f (e#es) ys = (let prefix = event_bytes f e; k = length prefix in
     take k ys = prefix \<and> check_events (event_fresh f e) es (drop k ys))"

lemma check_events_iff: "check_events f es ys \<longleftrightarrow> walk f es = ys"
proof (induction es arbitrary: f ys)
  case Nil then show ?case by auto
next
  case (Cons e es)
  have cut: "(take (length xs) ys = xs \<and> zs = drop (length xs) ys) \<longleftrightarrow> xs@zs = ys" for xs zs :: source
  proof
    assume "take (length xs) ys = xs \<and> zs = drop (length xs) ys"
    then show "xs@zs=ys" using append_take_drop_id[of "length xs" ys] by metis
  next
    assume e: "xs@zs=ys" then show "take (length xs) ys = xs \<and> zs = drop (length xs) ys" by (simp add: e[symmetric])
  qed
  show ?case by (simp only: check_events.simps Let_def Cons.IH cut walk.simps)
qed

definition check_fields :: "references \<Rightarrow> outline \<Rightarrow> document \<Rightarrow> bool" where
  "check_fields rs bs doc = list_all2 (rel_block (\<lambda>s is. parse_inlines rs s = is)) bs doc"

lemma check_fields_iff: "check_fields rs bs doc \<longleftrightarrow> spec_resolve rs bs doc"
  unfolding check_fields_def spec_resolve_def by (simp only: parse_inlines_iff[abs_def])

definition check_derivation :: "source \<Rightarrow> document \<Rightarrow> html \<Rightarrow> bool" where
  "check_derivation xs doc ys = (case read_blocks (normalize xs) of (bs,rs) \<Rightarrow>
    check_fields rs bs doc \<and> check_events True (block_stream (inline_stream False) False doc) ys)"

theorem check_derivation_iff:
  "check_derivation xs doc ys \<longleftrightarrow> (\<exists>ls bs rs. spec_normalize xs ls \<and> spec_blocks ls bs rs \<and>
       spec_resolve rs bs doc \<and> spec_render doc ys)"
proof -
  obtain bs rs where scan: "read_blocks (normalize xs) = (bs,rs)" by (cases "read_blocks (normalize xs)")
  have shape: "spec_blocks (normalize xs) bs rs" by (simp only: read_blocks_iff scan)
  have valid: "spec_resolve rs bs doc \<Longrightarrow> cvr_ok_blocks doc"
  proof -
    assume "spec_resolve rs bs doc"
    then have eq: "map (map_block (parse_inlines rs)) bs = doc" by (simp add: resolve_graph[OF parse_inlines_iff])
    show ?thesis by (simp only: eq[symmetric] cvr_ok_map_blocks headings_in_range[OF shape])
  qed
  have ok: "spec_resolve rs bs doc \<Longrightarrow> (spec_render doc ys \<longleftrightarrow> emit_doc doc = ys)"
    by (rule render_agreement, rule valid)
  show ?thesis by (cases "spec_resolve rs bs doc"; simp add: check_derivation_def scan check_fields_iff check_events_iff render_walk
      normalize_agreement read_blocks_iff ok)
qed

corollary checked_output: "check_derivation xs doc ys \<Longrightarrow> commonmark xs ys"
  unfolding check_derivation_iff commonmark_def by blast

corollary check_complete: "check_derivation xs (parse_doc xs) (convert xs)"
  by (cases "read_blocks (normalize xs)"; simp add: check_derivation_def check_events_iff render_walk
      check_fields_iff resolve_graph[OF parse_inlines_iff] convert_def parse_doc_def)

end
