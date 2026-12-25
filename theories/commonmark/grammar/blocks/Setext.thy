theory Setext
  imports RTG.RTG_Syntax Block_Bank Setext_Underline Definition_Cut Definition_Cut_Label
    Definition_Cut_Destination Definition_Cut_Title
begin

section \<open>Setext precedence with a reversible definition test\<close>

rtg_fragment cut_definition :: cut_phrase where
  "cut_definition" ::= \<open>then_cut cut_head (then_cut cut_dest cut_closer)\<close>
  rtg_end

fun bk_test_lane :: "test_lane \<Rightarrow> bk_lane" where
  "bk_test_lane (Inl CutSrc) = BkText" | "bk_test_lane (Inl CutSaved) = BkBody"
| "bk_test_lane (Inl CutFlag) = BkA" | "bk_test_lane (Inl CutA) = BkB"
| "bk_test_lane (Inl CutB) = BkC" | "bk_test_lane (Inl CutC) = BkD"
| "bk_test_lane (Inl CutD) = BkE" | "bk_test_lane (Inl CutE) = BkF"
| "bk_test_lane (Inl CutF) = BkG" | "bk_test_lane (Inl CutG) = BkH"
| "bk_test_lane (Inr u) = BkI"

lemma bk_test_inj: "inj bk_test_lane"
proof (rule injI)
  have a: "bk_test_lane (Inl u) = bk_test_lane (Inl v) \<Longrightarrow> u=v" for u v
    by (cases u; cases v; simp)
  have b: "bk_test_lane (Inl u) \<noteq> BkI" for u by (cases u; simp)
  fix x y assume "bk_test_lane x = bk_test_lane y"
  then show "x=y" by (cases x; cases y; auto intro: a simp: b; metis b)
qed

rtg_fragment bk_test_text :: "(bk_lane,bk_cell,bool) probe" where
  "bk_test_text k" ::=
    \<open>relocate bk_test_lane BkChar bk_char (test_para (cut_probe cut_definition))\<close>
    if_top "\<lambda>v. v BkA = None" (\<open>k True\<close>)
    else_top (pop "BkA" \<open>k False\<close>)
  rtg_end

rtg_fragment bk_setext :: "nat \<Rightarrow> (bk_lane,bk_cell,nat option) probe" where
  "bk_setext col" ::=
    bind_top "ask_then (Setext_Underline.underline_probe BkLine BkA BkB bk_char col)" "lvl" (
      case_top "lvl"
        on "None" (\<open>answer None\<close>)
        on "Some h" (
          bind_top "ask_then bk_test_text" "body" (\<open>answer (if body then Some h else None)\<close>)))
rtg_end

end
