theory Terminal_Apply
  imports RTG.RTG_Syntax Block_Bank
begin

rtg_fragment bk_discard_top :: "(bk_tops \<Rightarrow> bk_phrase) \<Rightarrow> bk_phrase \<Rightarrow> bk_phrase" where
  "bk_discard_top mk dropper" ::=
    inspect "v" (
      case_top "v BkFrames"
        on "Some (BkFr (FSList k c st a b g))" (\<open>dropper\<close>)
        on "_" (\<open>mk v\<close>))
  rtg_end

rtg_fragment bk_heading :: "scalar \<Rightarrow> bk_phrase" where
  "bk_heading h" ::=
    bind_top "\<lambda>k. bk_discard_top k (clear_stack BkLine)" "v" (
      (push "BkTree" "BkBeam (BHeadStart h)"
       \<open>route BkLine BkTree (\<lambda>x. [BkBeam (BSource (bk_char x))])\<close>
       push "BkTree" "BkBeam (BHeadEnd h)")
      \<open>bk.add_top BkFrames\<close>)
  rtg_end

rtg_fragment bk_thematic :: bk_phrase where
  "bk_thematic" ::=
    bind_top "\<lambda>k. bk_discard_top k (clear_stack BkLine)" "v" (
      \<open>pushes BkTree (map (BkBeam \<circ> BPrint) (block_events (\<lambda>_::source. []) False ThematicBreak))\<close>
      \<open>bk.add_top BkFrames\<close>)
  rtg_end

rtg_fragment bk_raw_line :: bk_phrase where
  "bk_raw_line" ::=
    bind_top "\<lambda>k. bk_discard_top k (clear_stack BkLine)" "v" (
      ((push "BkTree" "BkBeam (BPrint FreshLine)"
        \<open>route BkLine BkTree (\<lambda>x. [BkBeam (BPrint (Verbatim (bk_char x)))])\<close>
        push "BkTree" "BkBeam (BPrint (Verbatim (scalar_of 10)))")
       push "BkTree" "BkBeam (BPrint FreshLine)")
      \<open>bk.add_top BkFrames\<close>)
  rtg_end

rtg_fragment bk_apply_term :: "leaf_tag \<Rightarrow> bk_phrase" where
  "bk_apply_term tag" ::=
    case_top "tag"
      on "EmptyLine" (\<open>clear_stack BkLine\<close>)
      on "PlainLine" (
        \<open>add_leaf_line BkLine BkBody BkChar\<close>
        push "BkKind" "BkLeaf PlainLine")
      on "AtxLine h" (\<open>bk_heading h\<close>)
      on "ThematicLine" (bk_thematic)
      on "FenceLine c a" (
        \<open>drain BkTag BkRun\<close>
        \<open>commit_pending BkLine BkA BkInfo\<close>
        push "BkKind" "BkLeaf (FenceLine c a)")
      on "HtmlLine h" (
        when_top "point h \<le> 5" (
          bind_top "html_end_probe BkLine BkA BkB bk_tick bk_char (point h)" "close" (
            when_top "close" (bk_raw_line)
            otherwise_top (
              \<open>add_leaf_line BkLine BkBody BkChar\<close>
              push "BkKind" "BkLeaf (HtmlLine h)")))
        otherwise_top (
          \<open>add_leaf_line BkLine BkBody BkChar\<close>
          push "BkKind" "BkLeaf (HtmlLine h)"))
      on "IndentLine" (
        \<open>indent_leaf_line BkLine BkWait BkA BkBody
           (\<lambda>x. horizontal (bk_char x)) BkChar\<close>
        push "BkKind" "BkLeaf IndentLine")
  rtg_end

end
