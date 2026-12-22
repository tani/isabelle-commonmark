theory Migration
  imports Legacy_CommonMark.Certification RTG.Grammar_Execution
begin

text \<open>Only this session imports the legacy converter. The converter and
  the historical proof are extracted from the pinned revision. Both the
  grammar and its interpreter are read from the current source tree.\<close>

abbreviation old_convert where "old_convert \<equiv> Converter.convert"

theorem migration_compatibility: "execute markdown xs = Some (old_convert xs)"
  by (simp only: execute_correct[OF markdown_certified] markdown_result)

ML \<open>
  val _ = if null (Thm_Deps.all_oracles [@{thm migration_compatibility}])
    then () else error "Untrusted migration proof"
\<close>

end
