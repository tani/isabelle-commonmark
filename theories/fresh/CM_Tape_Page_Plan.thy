theory CM_Tape_Page_Plan
  imports CM_Tape_Page
begin

interpretation page_codec: plan_codec pg_beam PgBeam pg_flag PgFlag PgWord
  by standard simp_all

definition page_plan :: page_script where
  "page_plan = page_codec.make_plan PgTree PgTight PgPlan ;; drain PgRefs pg_archive"

end
