theory CM_Tape_Carry
  imports CM_Tape_Block_Bank
begin

definition bk_continue :: "nat \<Rightarrow> continue_leaf \<Rightarrow> (continue_decision \<Rightarrow> bk_script) \<Rightarrow> bk_script" where
  "bk_continue col tag k = continue_line BkLine BkA BkRun BkB BkC BkD bk_tick BkChar bk_char col tag k"

definition bk_carry :: bk_script where
  "bk_carry = Inspect (\<lambda>v. case v BkKind of
      Some (BkLeaf IndentLine) \<Rightarrow> indent_leaf_line BkLine BkWait BkA BkBody (\<lambda>x. horizontal (bk_char x)) BkChar
    | Some (BkLeaf PlainLine) \<Rightarrow> add_leaf_line BkLine BkBody BkChar
    | Some (BkLeaf (FenceLine c a)) \<Rightarrow> add_leaf_line BkLine BkBody BkChar
    | Some (BkLeaf (HtmlLine ty)) \<Rightarrow> add_leaf_line BkLine BkBody BkChar
    | _ \<Rightarrow> Skip)"

end