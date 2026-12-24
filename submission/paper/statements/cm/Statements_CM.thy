theory Statements_CM
imports
  RTG.Grammar_Resources
  RTG_Examples.Squaring
  RTG_Clockwork.Equivalence
  RTG_One_Tape.One_Tape
  CommonMark_Depth.Markdown_Depth
  CommonMark.CommonMark
  CommonMark_Lower.Lower_Bounds
  CommonMark_Emphasis.Paragraph
  CommonMark_Emphasis.Emphasis_Lower
  CommonMark_Classification.Classification
begin

declare [[show_sorts = true]]
declare [[show_question_marks = false]]

text \<open>\<^latex>\<open>% BEGIN commonmark_three_way\<close>@{thm [display] Agreement.commonmark_three_way}\<^latex>\<open>% END commonmark_three_way\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN commonmark_agreement\<close>@{thm [display] Agreement.commonmark_agreement}\<^latex>\<open>% END commonmark_agreement\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN markdown_certified\<close>@{thm [display] Certification.markdown_certified}\<^latex>\<open>% END markdown_certified\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN rendering_depth_spec\<close>@{thm [display] Lower_Bounds.rendering_depth_spec}\<^latex>\<open>% END rendering_depth_spec\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN commonmark_lbt_lower\<close>@{thm [display] Lower_Bounds.commonmark_lbt_lower}\<^latex>\<open>% END commonmark_lbt_lower\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN commonmark_classification\<close>@{thm [display] Classification.commonmark_classification}\<^latex>\<open>% END commonmark_classification\<close>\<close>
text \<open>\<^latex>\<open>% BEGIN commonmark_quadratic\<close>@{thm [display] Paragraph.commonmark_quadratic}\<^latex>\<open>% END commonmark_quadratic\<close>\<close>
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

end
