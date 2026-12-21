theory CM_Tape_Literal_Finish
  imports CM_Tape_Block_Bank CM_Tape_Entity CM_Tape_Trim
begin

text \<open>Emit the first decoded info word while it remains on the forward-facing
  input track.  The output record itself grows in reverse order.\<close>
definition bk_info_word :: bk_script where
  "bk_info_word = scan_while BkInfo BkA (\<lambda>x. \<not> event_blank (bk_char x)) ;;
    drain BkA BkB ;;
    route BkB BkTree (\<lambda>x. [BkBeam (BPrint (Glyph (bk_char x)))])"

definition bk_class_decoded :: bk_script where
  "bk_class_decoded = Inspect (\<lambda>v. case v BkInfo of Some (BkChar c) \<Rightarrow>
      (if event_blank c then Skip else
        Put BkTree (BkBeam (BPrint (Mark ClassOpen))) ;; bk_info_word ;;
        Put BkTree (BkBeam (BPrint (Mark AttrClose)))) | _ \<Rightarrow> Skip) ;;
    clear_stack BkInfo"

definition bk_class :: bk_script where
  "bk_class = (translate BkInfo BkA bk_char BkChar ;; drain BkA BkInfo) ;; bk_class_decoded"

definition bk_literal_body :: "(scalar \<Rightarrow> event) \<Rightarrow> bk_script" where
  "bk_literal_body ev = drain BkBody BkA ;;
    route BkA BkTree (\<lambda>x. [BkBeam (BPrint (ev (bk_char x)))])"

definition bk_literal_emit :: "bool \<Rightarrow> bool \<Rightarrow> bk_script" where
  "bk_literal_emit raw fenced =
    (if raw then
      Put BkTree (BkBeam (BPrint FreshLine)) ;;
      bk_literal_body Verbatim ;;
      Put BkTree (BkBeam (BPrint FreshLine))
    else
      pushes BkTree (map (BkBeam \<circ> BPrint) [FreshLine, Mark CodeBlockOpen]) ;;
      (if fenced then bk_class else Skip) ;;
      Put BkTree (BkBeam (BPrint (Mark TagEnd))) ;;
      bk_literal_body Glyph ;;
      pushes BkTree (map (BkBeam \<circ> BPrint) [Mark CodeBlockClose, Verbatim (scalar_of 10)])) ;;
    bk.add_top BkFrames"

definition bk_literal_finish :: bk_script where
  "bk_literal_finish = Inspect (\<lambda>v. case v BkKind of
    Some (BkLeaf (FenceLine ch a)) \<Rightarrow>
      (case v BkFrames of Some (BkFr (FSList k d st ol nw g)) \<Rightarrow> Skip
       | _ \<Rightarrow> bk_literal_emit False True)
  | Some (BkLeaf IndentLine) \<Rightarrow>
      (case v BkFrames of Some (BkFr (FSList k d st ol nw g)) \<Rightarrow> Skip
       | _ \<Rightarrow> bk_literal_emit False False)
  | Some (BkLeaf (HtmlLine t)) \<Rightarrow>
      (case v BkFrames of Some (BkFr (FSList k d st ol nw g)) \<Rightarrow> Skip
       | _ \<Rightarrow> bk_literal_emit True False)
  | _ \<Rightarrow> Skip) ;;
    clear_stack BkKind ;; clear_stack BkBody ;; clear_stack BkWait ;;
    clear_stack BkRun ;; clear_stack BkInfo"

end
