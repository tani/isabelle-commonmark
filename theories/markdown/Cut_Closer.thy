theory Cut_Closer
  imports Cut_Bank Quoted Whitespace
begin

fun cut_title_lane :: "qd_lane \<Rightarrow> cut_lane" where
  "cut_title_lane QdSrc = CutSrc" | "cut_title_lane QdBody = CutB"
| "cut_title_lane QdFlag = CutC" | "cut_title_lane QdSpare = CutD"

abbreviation cut_title_code where "cut_title_code \<equiv> relocate cut_title_lane id id"

definition cut_eol :: cut_phrase where
  "cut_eol = eol_probe CutSrc CutD id (\<lambda>ok. if ok then
      eol_move CutSrc CutSaved id ;; Store CutFlag (scalar_of 1) else Silent)"

definition cut_retry :: cut_phrase where
  "cut_retry = drain CutA CutSrc ;; cut_eol"

definition cut_accept_title :: "scalar \<Rightarrow> cut_phrase" where
  "cut_accept_title u = eol_probe CutSrc CutD id (\<lambda>ok. if ok then
      (Discard CutC ;; drain CutA CutD ;; drain CutD CutSaved ;;
      Store CutSaved u ;; drain CutB CutD ;; drain CutD CutSaved ;;
      Store CutSaved (scalar_of (qd_title_close u))) ;;
      eol_move CutSrc CutSaved id ;; Store CutFlag (scalar_of 1)
    else Discard CutC ;; cut_title_code (qd_clean_undo u) ;; cut_retry)"

definition cut_after_gap :: cut_phrase where
  "cut_after_gap = Predict (\<lambda>v. case v CutSrc of None \<Rightarrow> cut_retry | Some u \<Rightarrow>
      cut_title_code qd_title_phrase ;; Predict (\<lambda>w.
        if w CutC = None then cut_retry else cut_accept_title u))"

definition cut_closer :: cut_phrase where
  "cut_closer = Predict (\<lambda>v. if (case v CutSrc of None \<Rightarrow> False | Some c \<Rightarrow> horizontal c \<or> point c = 10)
      then shift_gap CutSrc CutA id ;; cut_after_gap else cut_eol)"

end