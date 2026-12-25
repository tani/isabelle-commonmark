theory Document_Rendering_Correct
  imports CommonMark_Grammar.Document_Rendering Page_Plan_Correct Page_Field_Correct
    Page_Walk_Correct
begin

section \<open>Space for the unfinished plan plus the reverse packet prefix\<close>

text \<open>Planning does not inspect the field interpretation. Each field
  derives some output within its allowance. If the interpretation matches
  the annotations produced by those runs, the output is also identified.\<close>

definition reads_fields where
  "reads_fields rs f \<longleftrightarrow> (\<forall>s a. cvi_field rs s a \<longrightarrow> f s = inline_stream False a)"

lemma page_pass_exists:
  assumes plan: "planned f ps es"
    and refs: "length (ref_tape rs) \<le> n" and cap: "length out + 8192 * length ps \<le> n"
  shows "\<exists>ks es'. expands rs ks es' \<and> (reads_fields rs f \<longrightarrow> es' = es) \<and>
    length (pack ks :: unit symbol list) \<le> 6200 * length ps \<and>
    derives n page_pass (page_live ps (ref_tape rs) out) [] (page_live [] (ref_tape rs) (rev (pack ks) @ out))"
  using plan cap
proof (induction arbitrary: out rule: planned.induct)
  case nil
  show ?case
    by (rule exI[of _ "[]"], rule exI[of _ "[]"], intro conjI, rule expands.nil, simp, simp,
        simp add: page_pass_def derives.stop peek_def)
next
  case (event ps es e)
  have r: "length out < n" and cap: "length (ev e # out) + 8192 * length ps \<le> n"
    using event.prems by simp_all
  obtain ks es' where x: "expands rs ks es'" and eq: "reads_fields rs f \<longrightarrow> es' = es"
    and size: "length (pack ks :: unit symbol list) \<le> 6200 * length ps"
    and run: "derives n page_pass (page_live ps (ref_tape rs) (ev e # out)) []
      (page_live [] (ref_tape rs) (rev (pack ks) @ ev e # out))" using event.IH[OF cap] by blast
  have progress: "length (page_live ps (ref_tape rs) (ev e # out) PgPlan) < length (PEvent e # ps)" by simp
  have a: "derives n page_pass (page_live (PEvent e # ps) (ref_tape rs) out) []
      (page_live [] (ref_tape rs) (rev (pack (Direct e#ks)) @ out))"
    using page_more[OF list.distinct(2) page_emit_derives[OF r] run progress] by simp
  show ?case
    by (rule exI[of _ "Direct e # ks"], rule exI[of _ "e # es'"], intro conjI,
        rule expands.direct[OF x], use eq in simp, use size in simp, rule a)
next
  case (field ps es xs)
  have cap: "length (feed xs @ ps) \<le> n" using field.prems by (simp add: distrib_left; linarith)
  have field_space: "8192 * (length xs + 1) \<le> n" using field.prems by (simp add: distrib_left; linarith)
  have output_space: "length out + 6200 * length xs \<le> n" using field.prems by (simp add: distrib_left; linarith)
  obtain ann us where fld: "cvi_field rs xs ann" and u: "expands rs us (inline_stream False ann)"
    and l: "length (pack us :: unit symbol list) \<le> 6200 * length xs"
    and head: "derives n page_field (page_live (feed xs @ ps) (ref_tape rs) out) []
      (page_live ps (ref_tape rs) (rev (pack us) @ out))"
    by (rule page_field_derives[OF cap refs field_space output_space])
  have room: "length (rev (pack us) @ out) + 8192 * length ps \<le> n"
    using field.prems l by (simp add: distrib_left; linarith)
  obtain ks es' where x: "expands rs ks es'" and eq: "reads_fields rs f \<longrightarrow> es' = es"
    and size: "length (pack ks :: unit symbol list) \<le> 6200 * length ps"
    and run: "derives n page_pass (page_live ps (ref_tape rs) (rev (pack us) @ out)) []
      (page_live [] (ref_tape rs) (rev (pack ks) @ rev (pack us) @ out))" using field.IH[OF room] by blast
  have progress: "length (page_live ps (ref_tape rs) (rev (pack us) @ out) PgPlan) < length (feed xs @ ps)" by simp
  have a: "derives n page_pass (page_live (feed xs @ ps) (ref_tape rs) out) []
      (page_live [] (ref_tape rs) (rev (pack (us@ks)) @ out))"
    using page_more[OF _ page_field_step[OF head] run progress] by simp
  have identify: "reads_fields rs f \<longrightarrow> inline_stream False ann @ es' = f xs @ es"
    using fld eq unfolding reads_fields_def by auto
  show ?case
    by (rule exI[of _ "us @ ks"], rule exI[of _ "inline_stream False ann @ es'"], intro conjI,
        rule expands_append[OF u x], rule identify, use size l in \<open>simp add: distrib_left; linarith\<close>, rule a)
qed

lemma page_contract:
  fixes f :: "source \<Rightarrow> event list"
  assumes valid: "cvr_ok_blocks bs" "list_all ordered_ok bs" and refs: "length (ref_tape rs) \<le> n"
    and room: "8192 * (140 * outline_weight bs + 1) \<le> n"
  shows "\<exists>ys u. (reads_fields rs f \<longrightarrow> ys = walk True (block_stream f False bs)) \<and>
      derives n write_document (page_start (rev (outline_beams bs)) (rev (ref_tape rs))) ys u"
proof -
  have cap: "140 * outline_weight bs \<le> n" and pos: "0 < n" using room by simp_all
  obtain ps where plan: "planned f ps (block_stream f False bs)"
    and size: "length ps \<le> 140 * outline_weight bs"
    and r: "derives n page_plan (page_start (rev (outline_beams bs)) (rev (ref_tape rs))) [] (page_live ps (ref_tape rs) [])"
    by (rule page_plan_derives[OF valid cap refs])
  have space: "length ([] :: unit symbol list) + 8192 * length ps \<le> n" using room size by (simp add: distrib_left; linarith)
  obtain ks es where good: "expands rs ks es" and eq: "reads_fields rs f \<longrightarrow> es = block_stream f False bs"
    and l: "length (pack ks :: unit symbol list) \<le> 6200 * length ps"
    and s: "derives n page_pass (page_live ps (ref_tape rs) []) [] (page_live [] (ref_tape rs) (rev (pack ks) @ []))"
    using page_pass_exists[OF plan refs space] by blast
  have fit: "length (pack ks :: unit symbol list) \<le> n" using l space by (simp; linarith)
  obtain u where t: "derives n page_walk (page_live [] (ref_tape rs) (rev (pack ks))) (walk True es) u"
    using page_walk_derives[OF good pos refs fit] by blast
  show ?thesis unfolding write_document_def
    by (rule exI[of _ "walk True es"], rule exI[of _ u], rule conjI, use eq in simp,
        rule derives_seq0[OF r derives_seq0[OF s[unfolded append_Nil2] t]])
qed

theorem page_certificate:
  assumes valid: "cvr_ok_blocks bs" "list_all ordered_ok bs" and refs: "length (ref_tape rs) \<le> n"
    and room: "8192 * (140 * outline_weight bs + 1) \<le> n"
  shows "\<exists>ys u. derives n write_document (page_start (rev (outline_beams bs)) (rev (ref_tape rs))) ys u"
  using page_contract[where f="\<lambda>_. []", OF valid refs room] by blast

end
