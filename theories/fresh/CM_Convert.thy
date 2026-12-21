theory CM_Convert
  imports CM_Convert_Lists CM_Convert_Normalize CM_Convert_Blocks CM_Convert_Inline CM_Convert_Render
begin

text \<open>The entire definition list is available before the first inline is
  resolved. The traversal changes only the inline fields of the block tree.\<close>

definition parse_doc :: "source \<Rightarrow> document" where
  "parse_doc xs = (case read_blocks (normalize xs) of
     (bs, defs) \<Rightarrow> map (map_block (parse_inlines defs)) bs)"

definition convert :: "source \<Rightarrow> html" where
  "convert xs = emit_doc (parse_doc xs)"

end
