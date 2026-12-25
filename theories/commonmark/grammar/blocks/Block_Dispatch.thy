theory Block_Dispatch
  imports RTG.RTG_Syntax Block_Step Setext Leaf_Carry_Over Block_Frame_Operations
    Literal_Finish Paragraph_Finish Leaf_Tag_Apply
begin

section \<open>Completing a leaf and paying the unmatched depth\<close>

rtg_fragment bk_finish :: bk_phrase where
  "bk_finish" ::=
    inspect "v" (
      case_top "v BkKind"
        on "None" (empty)
        on "Some (BkLeaf PlainLine)" (\<open>bk_para_finish None\<close>)
        on "_" (bk_literal_finish))
  rtg_end

rtg_fragment bk_close :: bk_phrase where
  "bk_close" ::= bk_finish bk_pay
  rtg_end

rtg_fragment bk_blank :: bk_phrase where
  "bk_blank" ::=
    bk_join bk_close
    inspect "v" (\<open>bk_gap (v BkFrames \<noteq> Some (BkFr FSQuote))\<close>)
  rtg_end

rtg_fragment bk_start :: "leaf_tag \<Rightarrow> bk_phrase" where
  "bk_start tag" ::=
    bk_join_keep bk_close bk_record
    \<open>bk_apply_term tag\<close>
    \<open>bk_gap False\<close>
  rtg_end

section \<open>Lazy continuation and setext priority\<close>

rtg_fragment bk_lazy :: bk_phrase where
  "bk_lazy" ::= bk_forget_cut bk_carry \<open>bk_gap False\<close>
  rtg_end

rtg_fragment bk_choose :: "bool \<Rightarrow> leaf_tag \<Rightarrow> bk_phrase" where
  "bk_choose para tag" ::=
    if_top "\<lambda>v. v BkOpens \<noteq> None \<or> (tag \<noteq> EmptyLine \<and> (tag = PlainLine \<longrightarrow> \<not> para))"
      (\<open>bk_start tag\<close>)
    else_top (
      when_top "tag = EmptyLine" (bk_blank) otherwise_top (bk_lazy))
  rtg_end

rtg_fragment bk_chain :: "nat \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bk_phrase" where
  "bk_chain col full para" ::=
    \<open>bk_opening col (para \<and> full) para (bk_choose para)\<close>
  rtg_end

rtg_fragment bk_heading_line :: "nat \<Rightarrow> bk_phrase" where
  "bk_heading_line h" ::=
    \<open>clear_stack BkLine\<close>
    \<open>bk_para_finish (Some (scalar_of h))\<close>
    \<open>bk_gap False\<close>
  rtg_end

rtg_fragment bk_general :: "nat \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bk_phrase" where
  "bk_general col full para" ::=
    when_top "full \<and> para" (
      \<open>bk_setext col (\<lambda>x. case x of
         Some h \<Rightarrow> bk_heading_line h
       | None \<Rightarrow> bk_chain col full para)\<close>)
    otherwise_top (\<open>bk_chain col full para\<close>)
  rtg_end

section \<open>Literal continuations precede ordinary starts\<close>

fun bk_effect :: "nat \<Rightarrow> continue_decision \<Rightarrow> bk_phrase" where
  "bk_effect col General = bk_general col True False"
| "bk_effect col FenceEnd = (clear_stack BkLine ;; bk_finish ;; bk_gap False)"
| "bk_effect col (Extend b) = (bk_carry ;; bk_gap b)"
| "bk_effect col ExtendAndClose = (bk_carry ;; bk_finish ;; bk_gap False)"

fun bk_literal :: "leaf_tag \<Rightarrow> continue_leaf option" where
  "bk_literal (FenceLine c i) = Some (ContinueFence c i)"
| "bk_literal (HtmlLine t) = Some (ContinueHtml t)"
| "bk_literal IndentLine = Some ContinueIndent"
| "bk_literal _ = None"

rtg_fragment bk_dispatch :: "nat \<Rightarrow> bool \<Rightarrow> bk_phrase" where
  "bk_dispatch col full" ::=
    inspect "v" (
      let_top "tag" "case v BkKind of None \<Rightarrow> EmptyLine | Some x \<Rightarrow> bk_leaf_tag x" (
        case_top "if full then bk_literal tag else None"
          on "Some a" (\<open>bk_continue col a (bk_effect col)\<close>)
          on "None" (\<open>bk_general col full (tag = PlainLine)\<close>)))
  rtg_end

rtg_fragment bk_line :: bk_phrase where
  "bk_line" ::= \<open>bk_accept_line bk_dispatch\<close>
  rtg_end

end
