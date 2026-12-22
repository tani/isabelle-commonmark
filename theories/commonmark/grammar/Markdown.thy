theory Markdown
  imports Lexical Block_EOF Block_Code Document Render
begin

section \<open>The CommonMark transducer grammar\<close>

text \<open>The nonterminals share an outline and a definition archive. Blocks
  synthesizes these attributes and Page consumes them. The other attributes
  are private to their respective scanners.\<close>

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

subsection \<open>CommonMark productions\<close>

text \<open>These embeddings translate local scanner expressions to call-free
  right-hand sides over the combined alphabet. The only terminals are
  single actions; lookahead and loops remain visible as grammar nodes.\<close>

abbreviation block_rhs where
  "block_rhs p \<equiv> inline_rhs (relocate block_lane block_cell get_block_cell p)"
abbreviation page_rhs where
  "page_rhs p \<equiv> inline_rhs (relocate Inl Inl get_page_cell p)"
abbreviation field_rhs where
  "field_rhs p \<equiv> page_rhs (relocate PgField PgInner pg_inner p)"
abbreviation print_rhs where
  "print_rhs p \<equiv> page_rhs (relocate pg_print_lane pg_put pg_get p)"

abbreviation page_heads where "page_heads \<equiv> subheads Inl get_page_cell"
abbreviation print_heads where "print_heads v \<equiv> subheads pg_print_lane pg_get (page_heads v)"

datatype md = Document | NormalizeInput | Content | Blocks | BlockLine | ReadLine | DispatchLine | EndBlocks
  | Page | PagePlan | PageItem | FixedEvent | InlineField | ScanField | OneInline | FinishInline
  | RenderHTML | PrintPackets | DirectHTML | ReferenceHTML

definition markdown_rules :: "(md,cm_lane,cm_cell,scalar) rulebook" where
  "markdown_rules = [
    (Document, Call NormalizeInput \<cdot> Call Content),
    (NormalizeInput, Many (Consume (Inr BkLine)) (\<lambda>v. v (Inr BkLine) \<noteq> None)
       (inline_rhs lexical_step) \<cdot> inline_rhs lexical_end),
    (Content, Call Blocks \<cdot> Call Page),

    (Blocks, (block_rhs (unwind_lines BkStream BkFeed) \<cdot>
       block_rhs (Store BkFrames (BkFr FSDoc)) \<cdot>
       Many (Consume (Inr BkFeed)) (\<lambda>v. v (Inr BkFeed) \<noteq> None) (Call BlockLine)) \<cdot> Call EndBlocks),
    (BlockLine, Call ReadLine \<cdot> Call DispatchLine),
    (ReadLine, block_rhs (read_line BkFeed BkA BkLine bk_token BkChar)),
    (DispatchLine, block_rhs bk_line),
    (EndBlocks, block_rhs bk_eof),

    (Page, Call PagePlan \<cdot> Many (Consume (Inl PgPlan)) (\<lambda>v. v (Inl PgPlan) \<noteq> None)
       (Call PageItem) \<cdot> Call RenderHTML),
    (PagePlan, page_rhs page_plan),
    (PageItem, Alternative (\<lambda>v. planned_event (page_heads v PgPlan) \<noteq> None)
       (Call FixedEvent) (Call InlineField)),
    (FixedEvent, page_rhs fixed_event),
    (InlineField, page_rhs field_input \<cdot> Call ScanField \<cdot> page_rhs field_output),
    (ScanField, field_rhs (use_ck ck_start) \<cdot>
       Many (Consume (Inl pg_src)) (\<lambda>v. v (Inl pg_src) \<noteq> None) (Call OneInline) \<cdot> Call FinishInline),
    (OneInline, field_rhs i_step),
    (FinishInline, field_rhs i_finish),

    (RenderHTML, page_rhs (drain PgOut (PgPrint (Inl Events))) \<cdot>
       Many (Consume (Inl (PgPrint (Inl Events)))) (\<lambda>v. v (Inl (PgPrint (Inl Events))) \<noteq> None)
         (Call PrintPackets)),
    (PrintPackets, Alternative (\<lambda>v. direct_packet (print_heads v (Inl Events)))
       (Call DirectHTML) (Call ReferenceHTML)),
    (DirectHTML, print_rhs render_direct),
    (ReferenceHTML, print_rhs render_cite)]"

lemma markdown_scoped: "scoped markdown_rules"
  by (simp add: markdown_rules_def)

definition cm_factor :: nat where "cm_factor = 46000000"

definition markdown :: "(md,cm_lane,cm_cell,scalar,scalar) grammar" where
  "markdown = Grammar cm_factor (Inr BkLine) raw_char Document markdown_rules"

theorem markdown_well_formed: "well_formed markdown"
proof -
  have start: "Document \<in> fst ` set markdown_rules" by (simp add: markdown_rules_def)
  show ?thesis by (simp add: well_formed_def markdown_def cm_factor_def inj_def markdown_scoped start)
qed

theorem markdown_multiplier: "multiplier markdown = 46000000"
  by (simp add: markdown_def cm_factor_def)

lemma relocate_if:
  "relocate f enc dec (if g then p else q) =
     (if g then relocate f enc dec p else relocate f enc dec q)"
  by (cases g) simp_all

text \<open>Expansion is used here to reuse the local proofs about each bank.
  This equation is not needed to define the meaning of the rules.\<close>

theorem markdown_expansion:
  "start_phrase markdown = (lexical ;;
     relocate block_lane block_cell get_block_cell (bk_stream ;; bk_eof) ;;
     relocate Inl Inl get_page_cell write_document)"
  apply (simp only: markdown_def grammar.sel markdown_rules_def expand_head expand_tail
      md.distinct expand_rhs.simps expand_inline cong: if_cong)
  by (simp add: lexical_def bk_stream_def write_document_def page_pass_def page_step_def page_field_def
      inline_field_def i_scan_def page_walk_def render_packets_def subheads_def relocate_if cong: if_cong)

subsection \<open>Composition of the inherited and synthesized attributes\<close>

lemma document_derives:
  assumes room: "length xs + 1 \<le> n"
    and block: "derives n (bk_stream ;; bk_eof) ((\<lambda>_.[])(BkStream:=rev (map BkToken (line_tokens xs)))) [] (bk_result tree ar)"
    and walk: "derives n write_document (page_start tree ar) ys u"
  shows "derives n (start_phrase markdown) (input_attributes markdown xs) ys (mount Inl (\<lambda>_.[]) u)"
proof -
  let ?s = "mount Inl (\<lambda>_.[]) (page_start tree ar) :: cm_store"
  have a: "derives n (relocate block_lane block_cell get_block_cell (bk_stream ;; bk_eof)) (inherited xs) [] ?s"
  proof (rule relocate_shared[where enc=block_cell and dec=get_block_cell, OF block_lane_inj block_inverse block])
    show "\<And>i. inherited xs (block_lane i) = map block_cell (((\<lambda>_.[])(BkStream:=rev (map BkToken (line_tokens xs)))) i)"
      by (case_tac i; simp add: inherited_def rev_map comp_def)
    show "\<And>i. ?s (block_lane i) = map block_cell (bk_result tree ar i)"
      by (case_tac i; simp add: mount_def bk_result_def page_start_def comp_def)
    fix j assume h: "\<And>i. j \<noteq> block_lane i"
    have "j \<noteq> Inl PgTree" "j \<noteq> Inl PgRefs" "j \<noteq> Inr BkStream"
      using h[of BkTree] h[of BkDefs] h[of BkStream] by simp_all
    then show "?s j = inherited xs j" by (cases j; simp add: mount_def page_start_def inherited_def)
  qed
  have b: "derives n (relocate Inl Inl get_page_cell write_document) ?s ys (mount Inl (\<lambda>_.[]) u)"
    by (rule mount_derives[OF _ walk]) simp
  have input: "input_attributes markdown xs = reading xs []"
    by (simp add: fun_eq_iff input_attributes_def markdown_def reading_def)
  show ?thesis unfolding markdown_expansion input
    by (rule derives_seq0[OF lexical_derives[OF room] derives_seq0[OF a b]])
qed

end
