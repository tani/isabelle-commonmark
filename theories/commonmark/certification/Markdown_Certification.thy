theory Markdown_Certification
  imports CommonMark_Grammar.Denotation RTG.Grammar_Contracts CommonMark_Blocks.Block_Pass CommonMark_Rendering.Document_Rendering_Correct
begin

section \<open>Space at the boundary between block and page productions\<close>

text \<open>The two endmarkers are inside the fixed factor. Lexing adds at
  most one token. The block and page productions reuse the same columns:
  65536 units per line-budget unit in the former, 140 plan entries per
  unit of outline weight and 8192 cells per entry in the latter.\<close>

definition markdown_space :: "source \<Rightarrow> nat" where
  "markdown_space xs = multiplier markdown * (length xs + 1) - 2"

lemma markdown_room: "length xs + 1 \<le> markdown_space xs"
  by (simp only: markdown_space_def markdown_multiplier distrib_left; linarith)

lemma block_room: "65536 * (line_budget (normalize xs) + 1) \<le> markdown_space xs"
  using normalize_budget[of xs]
  by (simp only: markdown_space_def markdown_multiplier distrib_left; linarith)

lemma page_room:
  assumes costs: "outline_weight bs + reference_weight rs \<le> 40 * (length xs + 1)"
  shows "length (ref_tape rs) \<le> markdown_space xs"
    and "8192 * (140 * outline_weight bs + 1) \<le> markdown_space xs"
proof -
  show "length (ref_tape rs) \<le> markdown_space xs"
    using costs reference_symbols[of rs] by (simp only: markdown_space_def markdown_multiplier distrib_left; linarith)
  show "8192 * (140 * outline_weight bs + 1) \<le> markdown_space xs"
    using costs by (simp only: markdown_space_def markdown_multiplier distrib_left; linarith)
qed

section \<open>Output-independent start contract\<close>

text \<open>The block postcondition supplies a bounded outline and an archive.
  No document parser, chosen HTML word, or interpreter result occurs in
  the precondition or postcondition of the start production.\<close>

theorem document_contract:
  "valid_phrase (\<lambda>s. s = input_attributes markdown xs) (start_phrase markdown)
    (\<lambda>_ _ t. \<exists>u. t = mount Inl (\<lambda>_. []) u) (\<lambda>_. markdown_space xs)"
proof -
  let ?n = "markdown_space xs"
  obtain bs rs where block: "derives ?n (bk_stream ;; bk_eof)
       ((\<lambda>_.[])(BkStream:=rev (map BkToken (tokens_of_lines (normalize xs))))) []
       (bk_result (rev (outline_beams bs)) (rev (ref_tape rs)))"
    and costs: "outline_weight bs + reference_weight rs \<le> 40 * line_budget (normalize xs)"
    and shape: "cvr_ok_blocks bs" "list_all ordered_ok bs"
    by (rule block_certificate[OF block_room])
  have bound: "outline_weight bs + reference_weight rs \<le> 40 * (length xs + 1)"
    by (rule order_trans[OF costs mult_le_mono2[OF normalize_budget]])
  obtain ys u where page: "derives ?n write_document
     (page_start (rev (outline_beams bs)) (rev (ref_tape rs))) ys u"
    using page_certificate[OF shape page_room[OF bound]] by blast
  note stream = block[folded line_tokens_normalize]
  note doc = document_derives[OF markdown_room stream page]
  show ?thesis unfolding valid_phrase_derives_iff using doc by blast
qed

theorem markdown_derives:
  "total_within (markdown_space xs) (start_phrase markdown) (input_attributes markdown xs)"
  by (rule valid_phrase_total[OF document_contract refl])

theorem markdown_derivation:
  "\<exists>ys b. translates markdown xs ys b \<and> b + 2 \<le> multiplier markdown * (length xs + 1)"
proof -
  have room: "length xs \<le> markdown_space xs" using markdown_room[of xs] by simp
  have "\<exists>ys b. translates markdown xs ys b \<and> b \<le> markdown_space xs"
    by (rule translates_within_total[OF markdown_well_formed room, THEN iffD1, OF markdown_derives])
  then show ?thesis using markdown_room[of xs] unfolding markdown_space_def
    by (elim exE conjE) (intro exI conjI, assumption, linarith)
qed

theorem markdown_certified: "certified markdown"
  unfolding certified_def using markdown_well_formed markdown_derivation by blast

section \<open>Reading the start production as a bounded judgement\<close>

theorem commonmark_derives_iff:
  "commonmark xs ys \<longleftrightarrow> (\<exists>t. derives (markdown_space xs) (start_phrase markdown)
      (input_attributes markdown xs) ys t)"
proof -
  have room: "length xs \<le> markdown_space xs" using markdown_room[of xs] by simp
  obtain zs c where tr: "translates markdown xs zs c" and cap: "c \<le> markdown_space xs"
    using markdown_derivation[of xs] unfolding markdown_space_def by auto
  show ?thesis unfolding commonmark_def generates_def translates_within[OF markdown_well_formed room, symmetric]
    using translates_unique tr cap by blast
qed

theorem commonmark_rules:
  "commonmark xs ys \<longleftrightarrow> (\<exists>E t k. satisfies E markdown_rules \<and>
     E Document (input_attributes markdown xs) ys t k \<and> k \<le> markdown_space xs)"
  unfolding commonmark_derives_iff derives_start_iff_solution[OF markdown_well_formed]
  by (simp only: markdown_def grammar.sel)

end
