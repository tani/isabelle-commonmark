theory Converter
  imports Convert_Lists Convert_Normalize Convert_Blocks Convert_Inline Convert_Render
begin

text \<open>The entire definition list is available before the first inline is
  resolved. The traversal changes only the inline fields of the block tree.\<close>

definition parse_doc :: "source \<Rightarrow> document" where
  "parse_doc xs = (case read_blocks (normalize xs) of
     (bs, defs) \<Rightarrow> map (map_block (parse_inlines defs)) bs)"

definition convert :: "source \<Rightarrow> html" where
  "convert xs = emit_doc (parse_doc xs)"

end
