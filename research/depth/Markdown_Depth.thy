theory Markdown_Depth
  imports Markdown_Depth_Bounds CommonMark_Lower.Reference_Growth RTG_Stacks.Grammar_Stack_Equivalence
begin

section \<open>The repetition-nesting depth of the CommonMark grammar\<close>

text \<open>The syntactic depth computed from the expanded start phrase is four.
  The block stream contributes one loop around a line dispatch that reaches
  the definition and list loops; the page stream contributes two nested
  loops in optional backtick handling.  The upper bound is proved by a
  budget-indexed predicate on phrases whose induction follows the phrase
  constructors; the lower bound is the standard reference-growth argument,
  now stated for this particular certified grammar.\<close>

lemma markdown_nesting_upper: "grammar_nesting markdown \<le> 4"
proof -
  have l: "nesting_le 4 Lexical_Pass.lexical" using Lexical_Pass_lexical_le[of 4] by simp
  have b: "nesting_le 4 (relocate block_lane block_cell get_block_cell (Block_Stream.bk_stream ;; Block_EOF.bk_eof))"
  proof (rule nesting_le_relocate)
    show "nesting_le 4 (Block_Stream.bk_stream ;; Block_EOF.bk_eof)"
      using Block_Stream_bk_stream_le[of 4] Block_EOF_bk_eof_le[of 4]
      by (auto simp: nesting_le_follow)
  qed
  have p: "nesting_le 4 (relocate Inl Inl get_page_cell Document_Rendering.write_document)"
    using nesting_le_relocate[OF Document_Rendering_write_document_le[of 4]] by simp
  have s: "nesting_le 4 (start_phrase markdown)"
    unfolding markdown_expansion
    using l b p by (auto simp: nesting_le_follow)
  from nesting_le_nesting[OF s] show ?thesis by (simp add: grammar_nesting_def)
qed

lemma markdown_depth_lower: "2 \<le> grammar_nesting markdown"
proof (rule quadratic_depth[OF markdown_certified, where a=14])
  fix m :: nat assume m: "0 < m"
  let ?xs = "links m" and ?ys = "convert (links m)"
  have gen: "generates markdown ?xs ?ys" by (simp add: markdown_result)
  have len: "length ?xs + 1 \<le> 14 * m"
    using quadratic_output(1)[of m] m by linarith
  have out: "m * m \<le> length ?ys" using quadratic_output(2)[of m] .
  show "\<exists>xs ys. generates markdown xs ys \<and> length xs + 1 \<le> 14 * m \<and> m * m \<le> length ys"
    by (intro exI[of _ ?xs] exI[of _ ?ys] conjI gen len out)
qed

theorem commonmark_depth_window:
  "2 \<le> grammar_nesting markdown \<and> grammar_nesting markdown \<le> 4"
  using markdown_depth_lower markdown_nesting_upper by blast

section \<open>Resource corollaries\<close>

theorem commonmark_stack_time:
  "\<exists>(Q::nat set) (p::(nat,cm_lane,cm_cell,scalar) program) q0.
     finite Q \<and> q0 \<in> Q \<and> (\<forall>q\<in>Q. \<forall>v. next_pc (p q v) \<subseteq> Q) \<and>
     stack_computes 46000000 4
       (grammar_work markdown * (2 * 46000000) ^ 4)
       raw_char (Inr BkLine) p q0 convert"
proof -
  obtain g :: "(cm_lane,cm_cell,scalar) pc \<Rightarrow> nat"
    where inj: "inj_on g (addresses (body (compile_grammar markdown)))"
    using finite_imp_inj_to_nat_seg[OF addresses_finite] by blast
  note res = grammar_to_stack_embed[OF markdown_certified markdown_nesting_upper markdown_result inj]
  let ?A = "addresses (body (compile_grammar markdown))"
  let ?p = "\<lambda>n v. map_action g (dispatch (inv_into ?A g n) v)"
  let ?q0 = "g [body (compile_grammar markdown)]"
  have raw1: "raw_code markdown = raw_char" by (simp add: markdown_def)
  have raw2: "raw_lane markdown = Inr BkLine" by (simp add: markdown_def)
  have mult: "multiplier markdown = 46000000" by (rule markdown_multiplier)
  have run: "stack_computes (multiplier markdown) 4
       (grammar_work markdown * (2 * multiplier markdown) ^ 4)
       (raw_code markdown) (raw_lane markdown) ?p ?q0 convert"
    using res(4) by simp
  show ?thesis
    apply (rule exI[of _ "g ` ?A"], rule exI[of _ ?p], rule exI[of _ ?q0])
    using res(1,2,3) run raw1 raw2 mult by (auto simp: image_def)
qed

theorem commonmark_one_tape_time:
  "\<forall>x. \<exists>k. timeL (as_lbt cm_lbt) x k (convert x) \<and>
     k \<le> grammar_coefficient markdown * (length x + 1) ^ 5"
proof
  fix x :: source
  have deriv: "generates markdown x (convert x)" by (simp add: markdown_result)
  obtain m z where bound: "m \<le> grammar_coefficient markdown * (length x + 1) ^ grammar_degree markdown"
    and run: "stepsL (local_table cm_lbt) m (initial cm_lbt x) z"
    and final: "control z = Accept" "stepL (local_table cm_lbt) z = None" "result z = convert x"
    unfolding cm_lbt_def by (rule grammar_time[OF markdown_certified deriv])
  have deg: "grammar_degree markdown \<le> 5"
    by (simp add: grammar_degree_def markdown_nesting_upper)
  have base: "1 \<le> length x + 1" by simp
  have pow: "(length x + 1) ^ grammar_degree markdown \<le> (length x + 1) ^ 5"
    using power_increasing[OF deg base] .
  have bound5: "m \<le> grammar_coefficient markdown * (length x + 1) ^ 5"
    using bound mult_le_mono2[OF pow, of "grammar_coefficient markdown"] by linarith
  have tl: "timeL (as_lbt cm_lbt) x m (convert x)"
    unfolding timeL_def acceptingL_def as_lbt_initial[OF cm_proper]
    using run final by (auto intro!: exI[of _ z] simp: as_lbt_def)
  show "\<exists>k. timeL (as_lbt cm_lbt) x k (convert x) \<and>
     k \<le> grammar_coefficient markdown * (length x + 1) ^ 5"
    by (intro exI[of _ m] conjI tl bound5)
qed

ML \<open>
  val endpoints = @{thms markdown_nesting_upper markdown_depth_lower commonmark_depth_window
    commonmark_stack_time commonmark_one_tape_time}
  val _ = if null (Thm_Deps.all_oracles endpoints) andalso forall (null o Thm.hyps_of) endpoints
          then () else error "Unexpected proof dependency"
\<close>

end
