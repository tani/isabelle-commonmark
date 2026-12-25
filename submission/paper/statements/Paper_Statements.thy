theory Paper_Statements
imports
  RTG.Grammar_Resources
  RTG.RTG
  RTG_Examples.Squaring
  RTG_Stacks.Grammar_Stack_Equivalence
  RTG_Stacks.Dispatch_Correct
  RTG_Stacks.Stack_Compiler
  RTG_Stacks.Lanes
  RTG_Arithmetic.Depth_Hierarchy
  RTG_Arithmetic.Certification_By_Execution
  RTG_Indices.Counter_Grammar
  RTG_Reductions.Counter_Program_Codes
  RTG_Reductions.Index_Set_Reductions
  RTG_Offline.Grammar_To_Offline
  RTG_One_Tape.One_Tape
  CommonMark_Depth.Markdown_Depth
  CommonMark.CommonMark
  CommonMark_Lower.Lower_Bounds
  CommonMark_Emphasis.Emphasis_CommonMark_Bound
  CommonMark_Emphasis.Emphasis_Lower
  CommonMark_Classification.Classification
  CommonMark_Bounds.Resource_Bounds
begin

declare [[show_sorts = true]]
declare [[show_question_marks = false]]
declare [[names_short = true]]

text \<open>\<^latex>\<open>% BEGIN grammar_resources\<close>@{thm [display] Grammar_Resources.grammar_resources}\<^latex>\<open>% END grammar_resources\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN grammar_output_bound\<close>@{thm [display] Grammar_Resources.grammar_output_bound}\<^latex>\<open>% END grammar_output_bound\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN quadratic_depth\<close>@{thm [display] Grammar_Resources.quadratic_depth}\<^latex>\<open>% END quadratic_depth\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN compilation_iff\<close>@{thm [display] Grammar_Compilation.compilation_iff}\<^latex>\<open>% END compilation_iff\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN compile_correct\<close>@{thm [display] Grammar_Compilation.compile_correct}\<^latex>\<open>% END compile_correct\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN execute_correct\<close>@{thm [display] Grammar_Execution.execute_correct}\<^latex>\<open>% END execute_correct\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN execute_total\<close>@{thm [display] Grammar_Execution.execute_total}\<^latex>\<open>% END execute_total\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN optimized_execute_correct\<close>@{thm [display] Optimized_Evaluation.optimized_execute_correct}\<^latex>\<open>% END optimized_execute_correct\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN interpreter_compiler_agreement\<close>@{thm [display] RTG.interpreter_compiler_agreement}\<^latex>\<open>% END interpreter_compiler_agreement\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN squaring_output\<close>@{thm [display] Squaring.squaring_output}\<^latex>\<open>% END squaring_output\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN squaring_minimal\<close>@{thm [display] Squaring.squaring_minimal}\<^latex>\<open>% END squaring_minimal\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN grammar_to_stack\<close>@{thm [display] Grammar_Stack_Equivalence.grammar_to_stack}\<^latex>\<open>% END grammar_to_stack\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN stack_to_grammar\<close>@{thm [display] Grammar_Stack_Equivalence.stack_to_grammar}\<^latex>\<open>% END stack_to_grammar\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN grammar_to_offline\<close>@{thm [display] Grammar_To_Offline.grammar_to_offline}\<^latex>\<open>% END grammar_to_offline\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN offline_to_grammar\<close>@{thm [display] Offline_To_Grammar.offline_to_grammar}\<^latex>\<open>% END offline_to_grammar\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN single_rule_normal_form\<close>@{thm [display] Grammar_Stack_Equivalence.single_rule_normal_form}\<^latex>\<open>% END single_rule_normal_form\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN bounded_table_compiler\<close>@{thm [display] Stack_Compiler.bounded_table_compiler}\<^latex>\<open>% END bounded_table_compiler\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN depth_hierarchy\<close>@{thm [display] Depth_Hierarchy.depth_hierarchy}\<^latex>\<open>% END depth_hierarchy\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN subset_minimal\<close>@{thm [display] Depth_Hierarchy.subset_minimal}\<^latex>\<open>% END subset_minimal\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN certification_by_execution\<close>@{thm [display] Certification_By_Execution.certification_by_execution}\<^latex>\<open>% END certification_by_execution\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN nonhalting_to_certification\<close>@{thm [display] Counter_Program_Codes.nonhalting_to_certification}\<^latex>\<open>% END nonhalting_to_certification\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN commonmark_three_way\<close>@{thm [display] Agreement.commonmark_three_way}\<^latex>\<open>% END commonmark_three_way\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN commonmark_agreement\<close>@{thm [display] Agreement.commonmark_agreement}\<^latex>\<open>% END commonmark_agreement\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN markdown_certified\<close>@{thm [display] Markdown_Certification.markdown_certified}\<^latex>\<open>% END markdown_certified\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN rendering_depth_spec\<close>@{thm [display] Lower_Bounds.rendering_depth_spec}\<^latex>\<open>% END rendering_depth_spec\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN commonmark_lbt_lower\<close>@{thm [display] Lower_Bounds.commonmark_lbt_lower}\<^latex>\<open>% END commonmark_lbt_lower\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN commonmark_classification\<close>@{thm [display] Classification.commonmark_classification}\<^latex>\<open>% END commonmark_classification\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN commonmark_quadratic\<close>@{thm [display] Emphasis_CommonMark_Bound.commonmark_quadratic}\<^latex>\<open>% END commonmark_quadratic\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN mirror_certified\<close>@{thm [display] One_Tape.mirror_certified}\<^latex>\<open>% END mirror_certified\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN mirror_function\<close>@{thm [display] One_Tape.mirror_function}\<^latex>\<open>% END mirror_function\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN mirror_depth\<close>@{thm [display] One_Tape.mirror_depth}\<^latex>\<open>% END mirror_depth\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN mirror_quadratic\<close>@{thm [display] One_Tape.mirror_quadratic}\<^latex>\<open>% END mirror_quadratic\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN mirror_compiled\<close>@{thm [display] One_Tape.mirror_compiled}\<^latex>\<open>% END mirror_compiled\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN one_tape_loss\<close>@{thm [display] One_Tape.one_tape_loss}\<^latex>\<open>% END one_tape_loss\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN markdown_nesting_upper\<close>@{thm [display] Markdown_Depth.markdown_nesting_upper}\<^latex>\<open>% END markdown_nesting_upper\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN markdown_depth_lower\<close>@{thm [display] Markdown_Depth.markdown_depth_lower}\<^latex>\<open>% END markdown_depth_lower\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN commonmark_depth_window\<close>@{thm [display] Markdown_Depth.commonmark_depth_window}\<^latex>\<open>% END commonmark_depth_window\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN commonmark_stack_time\<close>@{thm [display] Markdown_Depth.commonmark_stack_time}\<^latex>\<open>% END commonmark_stack_time\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN commonmark_one_tape_time\<close>@{thm [display] Markdown_Depth.commonmark_one_tape_time}\<^latex>\<open>% END commonmark_one_tape_time\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN output_length_tight\<close>@{thm [display] Output_Length.output_length_tight}\<^latex>\<open>% END output_length_tight\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN single_pass_lower\<close>@{thm [display] Single_Pass_Memory.single_pass_lower}\<^latex>\<open>% END single_pass_lower\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN single_pass_upper\<close>@{thm [display] Single_Pass_Memory.single_pass_upper}\<^latex>\<open>% END single_pass_upper\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN one_tape_time_window\<close>@{thm [display] Resource_Bounds.one_tape_time_window}\<^latex>\<open>% END one_tape_time_window\<close>\<close>

end
