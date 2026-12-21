theory CM_Tape_Setext
  imports CM_Tape_Block_Bank CM_Tape_Underline CM_Tape_Cut CM_Tape_Cut_Head
    CM_Tape_Cut_Dest CM_Tape_Cut_Closer
begin

section \<open>Setext precedence with a reversible definition test\<close>

definition cut_definition :: cut_script where
  "cut_definition = then_cut cut_head (then_cut cut_dest cut_closer)"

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

definition bk_test_text :: "(bk_lane,bk_cell,bool) probe" where
  "bk_test_text k = (relocate bk_test_lane BkChar bk_char (test_para (cut_probe cut_definition)) ;;
     Inspect (\<lambda>v. if v BkA = None then k True else Toss BkA ;; k False))"

definition bk_setext :: "nat \<Rightarrow> (bk_lane,bk_cell,nat option) probe" where
  "bk_setext col = ask_then (CM_Tape_Underline.underline_probe BkLine BkA BkB bk_char col)
    (\<lambda>lvl. case lvl of None \<Rightarrow> answer None
      | Some h \<Rightarrow> ask_then bk_test_text (\<lambda>body. answer (if body then Some h else None)))"

end
