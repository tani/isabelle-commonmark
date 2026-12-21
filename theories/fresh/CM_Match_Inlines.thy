theory CM_Match_Inlines
  imports CM_Match_Inline CM_Match_Inline_Stack CM_Match_Inline_Total
begin

section \<open>Equivalence for every leaf, including unmatched syntax\<close>

interpretation scan_lexemes
  by unfold_locales (rule mi_lex_complete)

theorem parse_inlines_iff:
  "spec_inlines defs s out \<longleftrightarrow> parse_inlines defs s = out"
proof
  show "spec_inlines defs s out \<Longrightarrow> parse_inlines defs s = out" by (rule inline_scan_sound)
next
  assume eq: "parse_inlines defs s = out"
  obtain tree where tree: "spec_inlines defs s tree" using spec_inlines_total by blast
  from inline_scan_sound[OF tree] eq tree show "spec_inlines defs s out" by simp
qed

end
