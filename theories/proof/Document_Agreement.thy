theory Document_Agreement
  imports CommonMark_Tape.Tape_Document Page_Plan_Agreement Page_Field_Agreement
    Page_Walk_Agreement Packet_Budget
begin

section \<open>Space for the unfinished plan plus the reverse packet prefix\<close>

lemma page_pass_runs:
  assumes plan: "planned (inline_stream False \<circ> parse_inlines rs) ps es"
    and refs: "length (ref_tape rs) \<le> n" and cap: "length out + 8192 * length ps \<le> n"
  obtains ks where "expands rs ks es" "length (pack ks :: unit symbol list) \<le> 6200 * length ps"
    "runs n page_pass (page_live ps (ref_tape rs) out) [] (page_live [] (ref_tape rs) (rev (pack ks) @ out))"
  using plan cap
proof (induction arbitrary: out thesis rule: planned.induct)
  case nil
  show ?case by (rule nil.prems(1)[OF expands.nil]) (simp, simp add: page_pass_def runs.stop peek_def)
next
  case (event ps es e)
  have r: "length out < n" and cap: "length (ev e # out) + 8192 * length ps \<le> n"
    using event.prems(2) by simp_all
  obtain ks where x: "expands rs ks es" and size: "length (pack ks :: unit symbol list) \<le> 6200 * length ps"
    and run: "runs n page_pass (page_live ps (ref_tape rs) (ev e # out)) []
      (page_live [] (ref_tape rs) (rev (pack ks) @ ev e # out))" by (rule event.IH[OF _ cap])
  have progress: "length (page_live ps (ref_tape rs) (ev e # out) PgPlan) < length (PEvent e # ps)" by simp
  have a: "runs n page_pass (page_live (PEvent e # ps) (ref_tape rs) out) []
      (page_live [] (ref_tape rs) (rev (pack (Direct e#ks)) @ out))"
    using page_more[OF list.distinct(2) page_emit_runs[OF r] run progress] by simp
  show ?case by (rule event.prems(1)[OF expands.direct[OF x] _ a]) (use size in simp)
next
  case (field ps es xs)
  have cap: "length (feed xs @ ps) \<le> n" using field.prems(2) by (simp add: distrib_left; linarith)
  have field_space: "8192 * (length xs + 1) \<le> n" using field.prems(2) by (simp add: distrib_left; linarith)
  have output_space: "length out + 6200 * length xs \<le> n" using field.prems(2) by (simp add: distrib_left; linarith)
  obtain us where u: "expands rs us (inline_stream False (parse_inlines rs xs))"
    and l: "length (pack us :: unit symbol list) \<le> 6200 * length xs"
    and head: "runs n page_field (page_live (feed xs @ ps) (ref_tape rs) out) []
      (page_live ps (ref_tape rs) (rev (pack us) @ out))"
    by (rule page_field_runs[OF cap refs field_space output_space])
  have room: "length (rev (pack us) @ out) + 8192 * length ps \<le> n"
    using field.prems(2) l by (simp add: distrib_left; linarith)
  obtain ks where x: "expands rs ks es" and size: "length (pack ks :: unit symbol list) \<le> 6200 * length ps"
    and run: "runs n page_pass (page_live ps (ref_tape rs) (rev (pack us) @ out)) []
      (page_live [] (ref_tape rs) (rev (pack ks) @ rev (pack us) @ out))" by (rule field.IH[OF _ room])
  have progress: "length (page_live ps (ref_tape rs) (rev (pack us) @ out) PgPlan) < length (feed xs @ ps)" by simp
  have a: "runs n page_pass (page_live (feed xs @ ps) (ref_tape rs) out) []
      (page_live [] (ref_tape rs) (rev (pack (us@ks)) @ out))"
    using page_more[OF _ page_field_step[OF head] run progress] by simp
  show ?case by (rule field.prems(1)[of "us@ks", OF _ _ a])
    (simp add: expands_append[OF u x], use size l in \<open>simp add: distrib_left; linarith\<close>)
qed

theorem write_document_runs:
  assumes valid: "cvr_ok_blocks bs" "list_all ordered_ok bs" and refs: "length (ref_tape rs) \<le> n"
    and room: "8192 * (140 * outline_weight bs + 1) \<le> n"
  shows "\<exists>u. runs n write_document (page_start (rev (outline_beams bs)) (rev (ref_tape rs)))
     (emit_doc (map (map_block (parse_inlines rs)) bs)) u"
proof -
  let ?f = "inline_stream False \<circ> parse_inlines rs"
  have cap: "140 * outline_weight bs \<le> n" and pos: "0 < n" using room by simp_all
  obtain ps where plan: "planned ?f ps (block_stream ?f False bs)" and size: "length ps \<le> 140 * outline_weight bs"
    and r: "runs n page_plan (page_start (rev (outline_beams bs)) (rev (ref_tape rs))) [] (page_live ps (ref_tape rs) [])"
    by (rule page_plan_runs[OF valid cap refs])
  have space: "length ([] :: unit symbol list) + 8192 * length ps \<le> n" using room size by (simp add: distrib_left; linarith)
  obtain ks where good: "expands rs ks (block_stream ?f False bs)" and l: "length (pack ks :: unit symbol list) \<le> 6200 * length ps"
    and s: "runs n page_pass (page_live ps (ref_tape rs) []) [] (page_live [] (ref_tape rs) (rev (pack ks) @ []))"
    by (rule page_pass_runs[OF plan refs space])
  have fit: "length (pack ks :: unit symbol list) \<le> n" using l space by (simp; linarith)
  obtain u where t: "runs n page_walk (page_live [] (ref_tape rs) (rev (pack ks))) (walk True (block_stream ?f False bs)) u"
    using page_walk_runs[OF good pos refs fit] by blast
  have eq: "block_stream (inline_stream False) False (map (map_block (parse_inlines rs)) bs) = block_stream ?f False bs"
    using stream_map[of "inline_stream False" False "parse_inlines rs" _ bs] by blast
  show ?thesis unfolding write_document_def render_walk[symmetric] eq
    by (intro exI[of _ u] runs_seq0[OF r runs_seq0[OF s[unfolded append_Nil2] t]])
qed

end
