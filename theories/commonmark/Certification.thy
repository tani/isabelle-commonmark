theory Certification
  imports Markdown.Markdown Correspondence.Equivalence Blocks.Pass Pages.Assembly
begin

section \<open>A uniform bound for the inherited and synthesized attributes\<close>

text \<open>The two endmarkers are inside the fixed factor. Normalization needs
  at most one additional token; the block pass uses at most 65536 times
  the line budget plus its constant reserve. The page pass composes the
  40-unit outline bound, the 140-unit planning bound and the 8192-unit
  inline bound. These are successive uses of the same columns.\<close>

definition markdown_space :: "source \<Rightarrow> nat" where
  "markdown_space xs = multiplier markdown * (length xs + 1) - 2"

lemma markdown_room: "length xs + 1 \<le> markdown_space xs"
  by (simp only: markdown_space_def markdown_multiplier distrib_left; linarith)

lemma cm_capacity_bounds:
  assumes scan: "read_blocks (normalize xs) = (bs,rs)"
  shows "65536 * (line_budget (normalize xs) + 1) \<le> markdown_space xs"
    and "length (ref_tape rs) \<le> markdown_space xs"
    and "8192 * (140 * outline_weight bs + 1) \<le> markdown_space xs"
proof -
  have eq: "markdown_space xs = 46000000 * (length xs + 1) - 2"
    by (simp only: markdown_space_def markdown_multiplier)
  have costs: "outline_weight bs + reference_weight rs \<le> 40 * (length xs + 1)"
    using read_blocks_normalized_budget[of xs] by (simp only: scan fst_conv snd_conv)
  show "65536 * (line_budget (normalize xs) + 1) \<le> markdown_space xs"
    using normalize_budget[of xs] by (simp only: eq distrib_left; linarith)
  show "length (ref_tape rs) \<le> markdown_space xs"
    using costs reference_symbols[of rs] by (simp only: eq distrib_left; linarith)
  show "8192 * (140 * outline_weight bs + 1) \<le> markdown_space xs"
    using costs by (simp only: eq distrib_left; linarith)
qed

section \<open>A derivation from raw scalars to HTML\<close>

text \<open>Compose the lexical, block and document rules before any choice
  of machine representation. The witnesses below are attributes and a
  peak, not a transition trace.\<close>

theorem markdown_derives:
  obtains t where "derives (markdown_space xs) (start_phrase markdown)
    (input_attributes markdown xs) (convert xs) t"
proof -
  let ?n = "markdown_space xs"
  obtain bs rs where scan: "read_blocks (normalize xs) = (bs,rs)"
    by (cases "read_blocks (normalize xs)")
  have shape: "spec_blocks (normalize xs) bs rs" by (simp only: read_blocks_iff scan)
  note cap = cm_capacity_bounds[OF scan]
  note block = block_pass_derives[OF cap(1) scan]
  obtain u where walk: "derives ?n write_document (page_start (rev (outline_beams bs)) (rev (ref_tape rs)))
      (emit_doc (map (map_block (parse_inlines rs)) bs)) u"
    using write_document_derives[OF headings_in_range[OF shape] ordered_in_range[OF shape] cap(2,3)] by blast
  have stream: "derives ?n (bk_stream ;; bk_eof)
      ((\<lambda>_.[])(BkStream:=rev (map BkToken (line_tokens xs)))) []
      (bk_result (rev (outline_beams bs)) (rev (ref_tape rs)))"
    using block by (simp only: line_tokens_normalize)
  show ?thesis
    apply (rule that[of "mount Inl (\<lambda>_. []) u"])
    using document_derives[OF markdown_room stream walk] by (simp only: convert_def parse_doc_def scan prod.case)
qed

theorem markdown_derivation:
  "\<exists>b. translates markdown xs (convert xs) b \<and> b + 2 \<le> multiplier markdown * (length xs + 1)"
proof -
  have room: "length xs \<le> markdown_space xs" using markdown_room[of xs] by simp
  have "\<exists>b. translates markdown xs (convert xs) b \<and> b \<le> markdown_space xs"
    unfolding translates_within[OF markdown_well_formed room] by (rule markdown_derives[of xs]) blast
  then show ?thesis using markdown_room[of xs] unfolding markdown_space_def by (elim exE conjE) (rule exI, intro conjI, assumption, linarith)
qed

theorem markdown_certified: "certified markdown"
  unfolding certified_def using markdown_well_formed markdown_derivation by blast

lemma markdown_result: "generates markdown xs ys \<longleftrightarrow> ys = convert xs"
proof -
  have out: "generates markdown xs (convert xs)"
    using markdown_derivation[of xs] unfolding generates_def by blast
  show ?thesis using out generates_unique by blast
qed

theorem commonmark_grammar: "commonmark xs ys \<longleftrightarrow> generates markdown xs ys"
  by (simp only: commonmark_convert markdown_result eq_commute)

text \<open>The complete specification can also be read as one bounded
  judgement. Its only input attribute is the original scalar word.\<close>

theorem commonmark_derives_iff:
  "commonmark xs ys \<longleftrightarrow> (\<exists>t. derives (markdown_space xs) (start_phrase markdown)
      (input_attributes markdown xs) ys t)"
proof
  assume "commonmark xs ys"
  then have eq: "convert xs = ys" by (simp only: commonmark_convert)
  show "\<exists>t. derives (markdown_space xs) (start_phrase markdown) (input_attributes markdown xs) ys t"
    unfolding eq[symmetric] by (rule markdown_derives[of xs]) blast
next
  assume run: "\<exists>t. derives (markdown_space xs) (start_phrase markdown) (input_attributes markdown xs) ys t"
  have room: "length xs \<le> markdown_space xs" using markdown_room[of xs] by simp
  show "commonmark xs ys" unfolding commonmark_grammar generates_def
    using run translates_within[OF markdown_well_formed room, of ys] by blast
qed

text \<open>A solution of the production equations suffices. In particular,
  the statement mentions neither expanded phrases nor machine steps.\<close>

theorem commonmark_rules:
  "commonmark xs ys \<longleftrightarrow> (\<exists>E t k. satisfies E markdown_rules \<and>
     E Document (input_attributes markdown xs) ys t k \<and> k \<le> markdown_space xs)"
  unfolding commonmark_derives_iff bounded_rules[OF markdown_well_formed]
  by (simp only: markdown_def grammar.sel)

end
