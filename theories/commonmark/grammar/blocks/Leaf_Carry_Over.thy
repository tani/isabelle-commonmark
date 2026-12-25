theory Leaf_Carry_Over
  imports RTG.RTG_Syntax Block_Bank
begin

rtg_fragment bk_continue :: "nat \<Rightarrow> continue_leaf \<Rightarrow> (continue_decision \<Rightarrow> bk_phrase) \<Rightarrow> bk_phrase" where
  "bk_continue col tag k" ::=
    \<open>continue_line BkLine BkA BkRun BkB BkC BkD bk_tick BkChar bk_char col tag k\<close>
  rtg_end

rtg_fragment bk_carry :: bk_phrase where
  "bk_carry" ::=
    inspect "v" (
      case_top "v BkKind"
        on "Some (BkLeaf IndentLine)" (
          \<open>indent_leaf_line BkLine BkWait BkA BkBody
             (\<lambda>x. horizontal (bk_char x)) BkChar\<close>)
        on "Some (BkLeaf PlainLine)" (\<open>add_leaf_line BkLine BkBody BkChar\<close>)
        on "Some (BkLeaf (FenceLine c a))" (\<open>add_leaf_line BkLine BkBody BkChar\<close>)
        on "Some (BkLeaf (HtmlLine ty))" (\<open>add_leaf_line BkLine BkBody BkChar\<close>)
        on "_" (empty))
  rtg_end

end