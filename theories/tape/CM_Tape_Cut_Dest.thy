theory CM_Tape_Cut_Dest
  imports CM_Tape_Cut_Bank CM_Tape_Destination
begin

fun dd_to_cut :: "dd_lane \<Rightarrow> cut_lane" where
  "dd_to_cut DdSrc = CutSrc" | "dd_to_cut DdOut = CutA"
| "dd_to_cut DdFlag = CutFlag" | "dd_to_cut DdSpare = CutB"

definition cut_dest_finish :: "bool \<Rightarrow> cut_script" where
  "cut_dest_finish angled =
    ((if angled then Put CutSaved (scalar_of 60) else Skip) ;;
     drain CutA CutC ;; drain CutC CutSaved ;;
     (if angled then Put CutSaved (scalar_of 62) else Skip))"

definition cut_dest_branch :: "bool \<Rightarrow> cut_script" where
  "cut_dest_branch angled = relocate dd_to_cut id id (dd_dest True) ;;
    Inspect (\<lambda>h. if h CutFlag = None then Skip else cut_dest_finish angled)"

definition cut_dest :: cut_script where
  "cut_dest = Inspect (\<lambda>h. case h CutSrc of None \<Rightarrow> cut_dest_branch False
    | Some c \<Rightarrow> cut_dest_branch (point c = 60))"

end
