theory CM_Tape_Cut_Closer
  imports CM_Tape_Cut_Bank CM_Tape_Quoted CM_Tape_Whitespace
begin

fun cut_title_lane :: "qd_lane \<Rightarrow> cut_lane" where
  "cut_title_lane QdSrc = CutSrc" | "cut_title_lane QdBody = CutB"
| "cut_title_lane QdFlag = CutC" | "cut_title_lane QdSpare = CutD"

abbreviation cut_title_code where "cut_title_code \<equiv> relocate cut_title_lane id id"

definition cut_eol :: cut_script where
  "cut_eol = eol_probe CutSrc CutD id (\<lambda>ok. if ok then
      eol_move CutSrc CutSaved id ;; Put CutFlag (scalar_of 1) else Skip)"

definition cut_retry :: cut_script where
  "cut_retry = drain CutA CutSrc ;; cut_eol"

definition cut_accept_title :: "scalar \<Rightarrow> cut_script" where
  "cut_accept_title u = eol_probe CutSrc CutD id (\<lambda>ok. if ok then
      (Toss CutC ;; drain CutA CutD ;; drain CutD CutSaved ;;
      Put CutSaved u ;; drain CutB CutD ;; drain CutD CutSaved ;;
      Put CutSaved (scalar_of (qd_title_close u))) ;;
      eol_move CutSrc CutSaved id ;; Put CutFlag (scalar_of 1)
    else Toss CutC ;; cut_title_code (qd_clean_undo u) ;; cut_retry)"

definition cut_after_gap :: cut_script where
  "cut_after_gap = Inspect (\<lambda>v. case v CutSrc of None \<Rightarrow> cut_retry | Some u \<Rightarrow>
      cut_title_code qd_title_script ;; Inspect (\<lambda>w.
        if w CutC = None then cut_retry else cut_accept_title u))"

definition cut_closer :: cut_script where
  "cut_closer = Inspect (\<lambda>v. if (case v CutSrc of None \<Rightarrow> False | Some c \<Rightarrow> horizontal c \<or> point c = 10)
      then shift_gap CutSrc CutA id ;; cut_after_gap else cut_eol)"

end