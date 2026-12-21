theory CM_Tape_Terminal_Apply
  imports CM_Tape_Block_Bank
begin

definition bk_discard_top :: "(bk_tops \<Rightarrow> bk_script) \<Rightarrow> bk_script \<Rightarrow> bk_script" where
  "bk_discard_top mk dropper = Inspect (\<lambda>v. case v BkFrames of
     Some (BkFr (FSList k c st a b g)) \<Rightarrow> dropper | _ \<Rightarrow> mk v)"

definition bk_heading :: "scalar \<Rightarrow> bk_script" where
  "bk_heading h = bk_discard_top (\<lambda>_.
      (Put BkTree (BkBeam (BHeadStart h)) ;;
      route BkLine BkTree (\<lambda>x. [BkBeam (BSource (bk_char x))]) ;;
      Put BkTree (BkBeam (BHeadEnd h))) ;; bk.add_top BkFrames)
      (clear_stack BkLine)"

definition bk_thematic :: bk_script where
  "bk_thematic = bk_discard_top (\<lambda>_.
      pushes BkTree (map (BkBeam \<circ> BPrint) (block_events (\<lambda>_::source. []) False ThematicBreak)) ;;
      bk.add_top BkFrames) (clear_stack BkLine)"

definition bk_raw_line :: bk_script where
  "bk_raw_line = bk_discard_top (\<lambda>_.
      ((Put BkTree (BkBeam (BPrint FreshLine)) ;;
      route BkLine BkTree (\<lambda>x. [BkBeam (BPrint (Verbatim (bk_char x)))]) ;;
      Put BkTree (BkBeam (BPrint (Verbatim (scalar_of 10))))) ;;
      Put BkTree (BkBeam (BPrint FreshLine))) ;; bk.add_top BkFrames)
      (clear_stack BkLine)"

definition bk_apply_term :: "leaf_tag \<Rightarrow> bk_script" where
  "bk_apply_term tag = (case tag of
     EmptyLine \<Rightarrow> clear_stack BkLine
   | PlainLine \<Rightarrow> add_leaf_line BkLine BkBody BkChar ;; Put BkKind (BkLeaf PlainLine)
   | AtxLine h \<Rightarrow> bk_heading h
   | ThematicLine \<Rightarrow> bk_thematic
   | FenceLine c a \<Rightarrow> drain BkTag BkRun ;; commit_pending BkLine BkA BkInfo ;;
       Put BkKind (BkLeaf (FenceLine c a))
   | HtmlLine h \<Rightarrow> (if point h \<le> 5 then
       html_end_probe BkLine BkA BkB bk_tick bk_char (point h)
         (\<lambda>close. if close then bk_raw_line else
            add_leaf_line BkLine BkBody BkChar ;; Put BkKind (BkLeaf (HtmlLine h)))
       else add_leaf_line BkLine BkBody BkChar ;; Put BkKind (BkLeaf (HtmlLine h)))
   | IndentLine \<Rightarrow> indent_leaf_line BkLine BkWait BkA BkBody
       (\<lambda>x. horizontal (bk_char x)) BkChar ;; Put BkKind (BkLeaf IndentLine))"

end
