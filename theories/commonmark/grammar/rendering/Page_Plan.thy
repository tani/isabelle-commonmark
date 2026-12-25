theory Page_Plan
  imports Page_Bank
begin

interpretation page_codec: plan_codec pg_beam PgBeam pg_flag PgFlag PgWord
  by standard simp_all

rtg_fragment page_plan :: "page_phrase" where
  "page_plan" ::=
    \<open>page_codec.make_plan PgTree PgTight PgPlan\<close>
    \<open>drain PgRefs pg_archive\<close>
rtg_end

end
