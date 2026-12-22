theory Literal_Finish
  imports RTG.RTG_Syntax Block_Bank
begin

text \<open>Emit the first decoded info word while it remains on the forward-facing
  input track.  The output record itself grows in reverse order.\<close>
rtg_fragment bk_info_word :: bk_phrase where
  "bk_info_word" ::=
    \<open>scan_while BkInfo BkA (\<lambda>x. \<not> event_blank (bk_char x))\<close>
    \<open>drain BkA BkB\<close>
    \<open>route BkB BkTree (\<lambda>x. [BkBeam (BPrint (Glyph (bk_char x)))])\<close>
  rtg_end

rtg_fragment bk_class_decoded :: bk_phrase where
  "bk_class_decoded" ::=
    inspect "v" (
      case_top "v BkInfo"
        on "Some (BkChar c)" (
          when_top "event_blank c" (empty)
          otherwise_top (
            push "BkTree" "BkBeam (BPrint (Mark ClassOpen))"
            bk_info_word
            push "BkTree" "BkBeam (BPrint (Mark AttrClose))"))
        on "_" (empty))
    \<open>clear_stack BkInfo\<close>
  rtg_end

rtg_fragment bk_class :: bk_phrase where
  "bk_class" ::=
    (\<open>translate BkInfo BkA bk_char BkChar\<close> \<open>drain BkA BkInfo\<close>)
    bk_class_decoded
  rtg_end

rtg_fragment bk_literal_body :: "(scalar \<Rightarrow> event) \<Rightarrow> bk_phrase" where
  "bk_literal_body ev" ::=
    \<open>drain BkBody BkA\<close>
    \<open>route BkA BkTree (\<lambda>x. [BkBeam (BPrint (ev (bk_char x)))])\<close>
  rtg_end

rtg_fragment bk_literal_emit :: "bool \<Rightarrow> bool \<Rightarrow> bk_phrase" where
  "bk_literal_emit raw fenced" ::=
    (when_top "raw" (
       push "BkTree" "BkBeam (BPrint FreshLine)"
       \<open>bk_literal_body Verbatim\<close>
       push "BkTree" "BkBeam (BPrint FreshLine)")
     otherwise_top (
       \<open>pushes BkTree (map (BkBeam \<circ> BPrint) [FreshLine, Mark CodeBlockOpen])\<close>
       (when_top "fenced" (bk_class) otherwise_top (empty))
       push "BkTree" "BkBeam (BPrint (Mark TagEnd))"
       \<open>bk_literal_body Glyph\<close>
       \<open>pushes BkTree (map (BkBeam \<circ> BPrint) [Mark CodeBlockClose, Verbatim (scalar_of 10)])\<close>))
    \<open>bk.add_top BkFrames\<close>
  rtg_end

rtg_fragment bk_literal_finish :: bk_phrase where
  "bk_literal_finish" ::=
    inspect "v" (
      case_top "v BkKind"
        on "Some (BkLeaf (FenceLine ch a))" (
          case_top "v BkFrames"
            on "Some (BkFr (FSList k d st ol nw g))" (empty)
            on "_" (\<open>bk_literal_emit False True\<close>))
        on "Some (BkLeaf IndentLine)" (
          case_top "v BkFrames"
            on "Some (BkFr (FSList k d st ol nw g))" (empty)
            on "_" (\<open>bk_literal_emit False False\<close>))
        on "Some (BkLeaf (HtmlLine t))" (
          case_top "v BkFrames"
            on "Some (BkFr (FSList k d st ol nw g))" (empty)
            on "_" (\<open>bk_literal_emit True False\<close>))
        on "_" (empty))
    \<open>clear_stack BkKind\<close> \<open>clear_stack BkBody\<close> \<open>clear_stack BkWait\<close>
    \<open>clear_stack BkRun\<close> \<open>clear_stack BkInfo\<close>
  rtg_end

end
