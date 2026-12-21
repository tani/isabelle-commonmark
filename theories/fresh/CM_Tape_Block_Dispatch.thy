theory CM_Tape_Block_Dispatch
  imports CM_Tape_Block_Step CM_Tape_Setext CM_Tape_Carry CM_Tape_Frame_Turns
    CM_Tape_Literal_Finish CM_Tape_Para_Finish CM_Tape_Terminal_Apply
begin

section \<open>Completing a leaf and paying the unmatched depth\<close>

definition bk_finish :: bk_script where
  "bk_finish = Inspect (\<lambda>v. case v BkKind of None \<Rightarrow> Skip
      | Some (BkLeaf PlainLine) \<Rightarrow> bk_para_finish None | _ \<Rightarrow> bk_literal_finish)"

definition bk_close :: bk_script where "bk_close = bk_finish ;; bk_pay"

definition bk_blank :: bk_script where
  "bk_blank = (bk_join ;; bk_close ;; Inspect (\<lambda>v. bk_gap (v BkFrames \<noteq> Some (BkFr FSQuote))))"

definition bk_start :: "leaf_tag \<Rightarrow> bk_script" where
  "bk_start tag = (bk_join_keep ;; bk_close ;; bk_record ;; bk_apply_term tag ;; bk_gap False)"

section \<open>Lazy continuation and setext priority\<close>

definition bk_lazy :: bk_script where
  "bk_lazy = (bk_forget_cut ;; bk_carry ;; bk_gap False)"

definition bk_choose :: "bool \<Rightarrow> leaf_tag \<Rightarrow> bk_script" where
  "bk_choose para tag = Inspect (\<lambda>v.
     if v BkOpens \<noteq> None \<or> (tag \<noteq> EmptyLine \<and> (tag = PlainLine \<longrightarrow> \<not> para)) then bk_start tag
     else if tag = EmptyLine then bk_blank else bk_lazy)"

definition bk_chain :: "nat \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bk_script" where
  "bk_chain col full para = bk_opening col (para \<and> full) para (bk_choose para)"

definition bk_heading_line :: "nat \<Rightarrow> bk_script" where
  "bk_heading_line h = (clear_stack BkLine ;; bk_para_finish (Some (scalar_of h)) ;; bk_gap False)"

definition bk_general :: "nat \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bk_script" where
  "bk_general col full para = (if full \<and> para then bk_setext col (\<lambda>x. case x of
       Some h \<Rightarrow> bk_heading_line h | None \<Rightarrow> bk_chain col full para)
     else bk_chain col full para)"

section \<open>Literal continuations precede ordinary starts\<close>

fun bk_effect :: "nat \<Rightarrow> continue_decision \<Rightarrow> bk_script" where
  "bk_effect col General = bk_general col True False"
| "bk_effect col FenceEnd = (clear_stack BkLine ;; bk_finish ;; bk_gap False)"
| "bk_effect col (Extend b) = (bk_carry ;; bk_gap b)"
| "bk_effect col ExtendAndClose = (bk_carry ;; bk_finish ;; bk_gap False)"

fun bk_literal :: "leaf_tag \<Rightarrow> continue_leaf option" where
  "bk_literal (FenceLine c i) = Some (ContinueFence c i)"
| "bk_literal (HtmlLine t) = Some (ContinueHtml t)"
| "bk_literal IndentLine = Some ContinueIndent"
| "bk_literal _ = None"

definition bk_dispatch :: "nat \<Rightarrow> bool \<Rightarrow> bk_script" where
  "bk_dispatch col full = Inspect (\<lambda>v.
    let tag = (case v BkKind of None \<Rightarrow> EmptyLine | Some x \<Rightarrow> bk_leaf_tag x)
    in case (if full then bk_literal tag else None) of
      Some a \<Rightarrow> bk_continue col a (bk_effect col)
    | None \<Rightarrow> bk_general col full (tag = PlainLine))"

definition bk_line :: bk_script where "bk_line = bk_accept_line bk_dispatch"

end
