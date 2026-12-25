theory Declarative_CommonMark
  imports Markdown_Certification CommonMark_Blocks.Block_Result CommonMark_Rendering.Packet_Budget
begin

section \<open>Witnesses for individual productions\<close>

text \<open>To determine an actual word, refine the existential certificate
  with the local annotations of the block frames and inline fields. These
  premises are sufficient: there is no need to evaluate the whole grammar
  or to unfold a separate converter in a lower-bound proof.\<close>

lemma commonmark_from_fields:
  assumes blocks: "bc_result (normalize xs) bs rs"
    and fields: "list_all2 (rel_block (cvi_field rs)) bs doc"
  shows "commonmark xs (walk True (block_stream (inline_stream False) False doc))"
proof -
  note shape = bc_result_valid[OF blocks]
  note bounds = page_room[OF bc_result_normalized_budget[OF blocks]]
  note block = block_pass_derives[OF block_room blocks, folded line_tokens_normalize]
  obtain u where page: "derives (markdown_space xs) write_document
     (page_start (rev (outline_beams bs)) (rev (ref_tape rs)))
     (walk True (block_stream (inline_stream False) False doc)) u"
    using write_document_derives[OF shape bounds fields] by blast
  show ?thesis unfolding commonmark_derives_iff
    by (rule exI, rule document_derives[OF markdown_room block page])
qed

section \<open>From source to document to HTML\<close>

text \<open>The intermediate outline and the reference archive are shared witnesses,
  not inputs. Every text field uses the same archive, including references
  defined later in the document. The final premise uses the HTML templates.\<close>

rtg_relation markdown_document :: "source \<Rightarrow> document \<Rightarrow> html \<Rightarrow> bool" where \<open>
  document_rule(input, tree, output) ::=
    bc_result (normalize input) outline refs;
    list_all2 (rel_block (cvi_field refs)) outline tree;
    output = walk True (block_stream (inline_stream False) False tree)
\<close>

theorem declarative_commonmark:
  "commonmark xs ys \<longleftrightarrow> (\<exists>tree. markdown_document xs tree ys)"
proof
  assume cm: "commonmark xs ys"
  obtain bs rs where blocks: "bc_result (normalize xs) bs rs" using bc_result_exists by blast
  obtain tree where fields: "list_all2 (rel_block (cvi_field rs)) bs tree"
    using field_annotations by blast
  have eq: "ys = walk True (block_stream (inline_stream False) False tree)"
    using cm commonmark_from_fields[OF blocks fields] unfolding commonmark_def
    by (rule generates_unique)
  show "\<exists>tree. markdown_document xs tree ys" by (rule exI, rule document_rule[OF blocks fields eq])
next
  assume "\<exists>tree. markdown_document xs tree ys"
  then show "commonmark xs ys"
    by (elim exE markdown_document.cases) (metis commonmark_from_fields)
qed

corollary commonmark_paragraph:
  assumes blocks: "bc_result (normalize xs) [Paragraph s] rs" and field: "cvi_field rs s ins"
  shows "commonmark xs (walk True (block_stream (inline_stream False) False [Paragraph ins]))"
  by (rule commonmark_from_fields[OF blocks]) (simp add: field)

theorem document_packet_budget:
  obtains ps rs doc where
    "commonmark xs (walk True (block_stream (inline_stream False) False doc))"
    "expands rs ps (block_stream (inline_stream False) False doc)"
    "length (pack ps :: unit symbol list) \<le> 1926400 * (length xs + 1)"
    "length (ref_tape rs) \<le> 80 * (length xs + 1)"
proof -
  obtain bs rs where blocks: "bc_result (normalize xs) bs rs" using bc_result_exists by blast
  obtain doc where fields: "list_all2 (rel_block (cvi_field rs)) bs doc" using field_annotations by blast
  note shape = bc_result_valid[OF blocks]
  show thesis
    by (rule packed_document_bound[OF shape bc_result_normalized_budget[OF blocks] fields],
        rule that[OF commonmark_from_fields[OF blocks fields]]) assumption+
qed

end
