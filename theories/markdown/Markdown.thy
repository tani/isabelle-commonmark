theory Markdown
  imports Grammar.Input Block_EOF Block_Code Document Render
begin

section \<open>The CommonMark transducer grammar\<close>

text \<open>The raw lexical production supplies the line stream. Every production
  below, down to individual lookahead decisions and output scalars, has
  the same phrase type. The two families share the outline and definition
  attributes: the document walk reads those synthesized by the block scan.
  Other attributes are private to their respective productions.\<close>

type_synonym cm_lane = "page_lane + bk_lane"
type_synonym cm_cell = "page_cell + bk_cell"
type_synonym cm_store = "(cm_lane,cm_cell) store"

fun block_lane :: "bk_lane \<Rightarrow> cm_lane" where
  "block_lane BkTree = Inl PgTree" | "block_lane BkDefs = Inl PgRefs" | "block_lane i = Inr i"
fun block_cell :: "bk_cell \<Rightarrow> cm_cell" where
  "block_cell (BkBeam b) = Inl (PgBeam b)" | "block_cell (BkRef r) = Inl (pg_ref r)"
| "block_cell x = Inr x"
fun get_block_cell :: "cm_cell \<Rightarrow> bk_cell" where
  "get_block_cell (Inl (PgBeam b)) = BkBeam b" | "get_block_cell (Inl (PgInner (IRef r))) = BkRef r"
| "get_block_cell (Inr x) = x" | "get_block_cell _ = bk_tick"
fun get_page_cell :: "cm_cell \<Rightarrow> page_cell" where
  "get_page_cell (Inl x) = x" | "get_page_cell _ = PgFlag False"

lemma block_lane_inj: "inj block_lane"
proof -
  let ?back = "case_sum (\<lambda>i. if i=PgTree then BkTree else BkDefs) id"
  have eq: "?back (block_lane i) = i" for i by (cases i; simp)
  show ?thesis by (rule injI) (metis eq)
qed
lemma block_inverse [simp]: "get_block_cell (block_cell x) = x" by (cases x; simp)

subsection \<open>Entry productions\<close>

text \<open>Names are typed by their bank. For example, the line production
  @{const bk_line} uses the block attributes and @{const inline_field}
  uses the inline attributes. Only the three productions below need the
  combined alphabet. The entry depends on the other two, never conversely.\<close>

datatype md = Document | Blocks | Page

function markdown_rules :: "md \<Rightarrow> (cm_lane,cm_cell) phrase" where
  "markdown_rules Document = (markdown_rules Blocks ;; markdown_rules Page)"
| "markdown_rules Blocks = relocate block_lane block_cell get_block_cell (bk_stream ;; bk_eof)"
| "markdown_rules Page = relocate Inl Inl get_page_cell write_document"
  by pat_completeness auto
termination by (relation "measure (\<lambda>x. if x = Document then 1 else 0)") auto

definition cm_factor :: nat where "cm_factor = 46000000"

definition markdown :: "(md,cm_lane,cm_cell) grammar" where
  "markdown = Grammar cm_factor (Inr BkLine) (Inr BkStream)
    (\<lambda>c. Inr (BkChar c)) (bk_char \<circ> get_block_cell) (\<lambda>t. Inr (BkToken t))
    Document markdown_rules"

theorem markdown_well_formed: "well_formed markdown"
  by (simp add: well_formed_def markdown_def cm_factor_def inj_def)

theorem markdown_multiplier: "multiplier markdown = 46000000"
  by (simp add: markdown_def cm_factor_def)

subsection \<open>Composition of the inherited and synthesized attributes\<close>

lemma document_derives:
  assumes block: "derives n (bk_stream ;; bk_eof) ((\<lambda>_.[])(BkStream:=rev (map BkToken (line_tokens xs)))) [] (bk_result tree ar)"
    and walk: "derives n write_document (page_start tree ar) ys u"
  shows "derives n (start_phrase markdown) (inherited markdown xs) ys (mount Inl (\<lambda>_.[]) u)"
proof -
  let ?s = "mount Inl (\<lambda>_.[]) (page_start tree ar) :: cm_store"
  have a: "derives n (relocate block_lane block_cell get_block_cell (bk_stream ;; bk_eof)) (inherited markdown xs) [] ?s"
  proof (rule relocate_shared[where enc=block_cell and dec=get_block_cell, OF block_lane_inj block_inverse block])
    show "\<And>i. inherited markdown xs (block_lane i) = map block_cell (((\<lambda>_.[])(BkStream:=rev (map BkToken (line_tokens xs)))) i)"
      by (case_tac i; simp add: inherited_def markdown_def rev_map comp_def)
    show "\<And>i. ?s (block_lane i) = map block_cell (bk_result tree ar i)"
      by (case_tac i; simp add: mount_def bk_result_def page_start_def comp_def)
    fix j assume h: "\<And>i. j \<noteq> block_lane i"
    have "j \<noteq> Inl PgTree" "j \<noteq> Inl PgRefs" "j \<noteq> Inr BkStream"
      using h[of BkTree] h[of BkDefs] h[of BkStream] by simp_all
    then show "?s j = inherited markdown xs j" by (cases j; simp add: mount_def page_start_def inherited_def markdown_def)
  qed
  have b: "derives n (relocate Inl Inl get_page_cell write_document) ?s ys (mount Inl (\<lambda>_.[]) u)"
    by (rule mount_derives[OF _ walk]) simp
  show ?thesis using derives_seq0[OF a b] by (simp only: markdown_def grammar.sel markdown_rules.simps)
qed

end
