theory Statements_Alg
imports
  RTG.Grammar_Resources
  RTG.RTG
  RTG_Examples.Squaring
  RTG_Clockwork.Equivalence
  RTG_Clockwork.Dispatch_Correct
  RTG_Clockwork.Stack_Compiler
  RTG_Clockwork.Lanes
  RTG_Arithmetic.Depth_Hierarchy
  RTG_Arithmetic.Depth_Audit
  RTG_Indices.Reporter
  RTG_Reductions.Indices
  RTG_Reductions.Audit_Indices
  RTG_Offline.Offline
begin

declare [[show_sorts = true]]
declare [[show_question_marks = false]]

text \<open>\<^latex>\<open>% BEGIN grammar_resources\<close>@{thm [display] Grammar_Resources.grammar_resources}\<^latex>\<open>% END grammar_resources\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN grammar_output_bound\<close>@{thm [display] Grammar_Resources.grammar_output_bound}\<^latex>\<open>% END grammar_output_bound\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN quadratic_depth\<close>@{thm [display] Grammar_Resources.quadratic_depth}\<^latex>\<open>% END quadratic_depth\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN compilation_iff\<close>@{thm [display] Compilation.compilation_iff}\<^latex>\<open>% END compilation_iff\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN compile_correct\<close>@{thm [display] Compilation.compile_correct}\<^latex>\<open>% END compile_correct\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN execute_correct\<close>@{thm [display] Grammar_Execution.execute_correct}\<^latex>\<open>% END execute_correct\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN execute_total\<close>@{thm [display] Grammar_Execution.execute_total}\<^latex>\<open>% END execute_total\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN optimized_execute_correct\<close>@{thm [display] Optimization.optimized_execute_correct}\<^latex>\<open>% END optimized_execute_correct\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN interpreter_compiler_agreement\<close>@{thm [display] RTG.interpreter_compiler_agreement}\<^latex>\<open>% END interpreter_compiler_agreement\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN squaring_output\<close>@{thm [display] Squaring.squaring_output}\<^latex>\<open>% END squaring_output\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN squaring_minimal\<close>@{thm [display] Squaring.squaring_minimal}\<^latex>\<open>% END squaring_minimal\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN grammar_to_stack\<close>@{thm [display] Equivalence.grammar_to_stack}\<^latex>\<open>% END grammar_to_stack\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN stack_to_grammar\<close>@{thm [display] Equivalence.stack_to_grammar}\<^latex>\<open>% END stack_to_grammar\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN grammar_to_offline\<close>@{thm [display] Offline.grammar_to_offline}\<^latex>\<open>% END grammar_to_offline\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN offline_to_grammar\<close>@{thm [display] Backward.offline_to_grammar}\<^latex>\<open>% END offline_to_grammar\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN single_rule_normal_form\<close>@{thm [display] Equivalence.single_rule_normal_form}\<^latex>\<open>% END single_rule_normal_form\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN bounded_table_compiler\<close>@{thm [display] Stack_Compiler.bounded_table_compiler}\<^latex>\<open>% END bounded_table_compiler\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN depth_hierarchy\<close>@{thm [display] Depth_Hierarchy.depth_hierarchy}\<^latex>\<open>% END depth_hierarchy\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN subset_minimal\<close>@{thm [display] Depth_Hierarchy.subset_minimal}\<^latex>\<open>% END subset_minimal\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN certification_by_execution\<close>@{thm [display] Depth_Audit.certification_by_execution}\<^latex>\<open>% END certification_by_execution\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN nonhalting_to_certification\<close>@{thm [display] Indices.nonhalting_to_certification}\<^latex>\<open>% END nonhalting_to_certification\<close>\<close>

end
