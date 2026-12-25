theory Heading_Range
  imports CommonMark_Syntax.Character_Attributes
begin

section \<open>Heading levels\<close>

text \<open>The grammar admits only heading levels 1 to 6. Both block recognition
  and the inline stage preserve levels read from a line, which are the only
  headings generated. This predicate selects the block trees with admissible
  levels.\<close>

primrec
  cvr_ok_block :: "'a block \<Rightarrow> bool" and
  cvr_ok_blocks :: "'a block list \<Rightarrow> bool" and
  cvr_ok_items :: "'a block list list \<Rightarrow> bool"
where
  "cvr_ok_block (Paragraph x) = True"
| "cvr_ok_block (Heading n x) = (1 \<le> n \<and> n \<le> 6)"
| "cvr_ok_block ThematicBreak = True"
| "cvr_ok_block (CodeBlock i b) = True"
| "cvr_ok_block (RawBlock s) = True"
| "cvr_ok_block (BlockQuote bs) = cvr_ok_blocks bs"
| "cvr_ok_block (ListBlock st tg its) = cvr_ok_items its"
| "cvr_ok_blocks [] = True"
| "cvr_ok_blocks (b # bs) = (cvr_ok_block b \<and> cvr_ok_blocks bs)"
| "cvr_ok_items [] = True"
| "cvr_ok_items (bs # its) = (cvr_ok_blocks bs \<and> cvr_ok_items its)"

end
