theory Page_Plan_Correct
  imports CommonMark_Grammar.Page_Plan Paragraph_Plan_Correct
begin

theorem page_plan_derives:
  assumes valid: "cvr_ok_blocks bs" "list_all ordered_ok bs"
    and room: "140 * outline_weight bs \<le> n" "length ar \<le> n"
  obtains ps where "planned f ps (block_stream f False bs)"
    "length ps \<le> 140 * outline_weight bs"
    "derives n page_plan (page_start (rev (outline_beams bs)) (rev ar)) [] (page_live ps ar [])"
proof -
  have codec: "plan_codec pg_beam PgBeam pg_flag PgFlag" by standard simp_all
  let ?s = "page_start (rev (outline_beams bs)) (rev ar)"
  obtain ps where p: "planned f ps (block_stream f False bs)"
    and size: "length ps \<le> 140 * outline_weight bs"
    and run: "derives n (page_codec.make_plan PgTree PgTight PgPlan) ?s []
      (?s(PgTree := [], PgPlan := map PgWord ps))"
    by (rule plan_codec.plan_doc_derives[OF codec, where i=PgTree and j=PgTight and k=PgPlan, OF _ valid, of ?s n f])
       (simp_all add: page_start_def room)
  let ?t = "?s(PgTree := [], PgPlan := map PgWord ps)"
  have eq: "?t(PgRefs := [], pg_archive := rev (?t PgRefs) @ ?t pg_archive) = page_live ps ar []"
    by (auto simp: page_start_def page_at_def fun_eq_iff rev_map)
  have d: "derives n (drain PgRefs pg_archive) ?t [] (page_live ps ar [])"
    unfolding eq[symmetric] by (rule drain_derives) (use room(2) in \<open>simp_all add: page_start_def\<close>)
  show thesis by (rule that[OF p size])
    (unfold page_plan_def, rule derives_seq0[OF run d])
qed

end
