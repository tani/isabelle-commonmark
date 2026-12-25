theory Definition_Cut_Destination
  imports RTG.RTG_Syntax Definition_Cut_Bank Destination
begin

fun dd_to_cut :: "dd_lane \<Rightarrow> cut_lane" where
  "dd_to_cut DdSrc = CutSrc" | "dd_to_cut DdOut = CutA"
| "dd_to_cut DdFlag = CutFlag" | "dd_to_cut DdSpare = CutB"

rtg_fragment cut_dest_finish :: "bool \<Rightarrow> cut_phrase" where
  "cut_dest_finish angled" ::=
    (when_top "angled" (push "CutSaved" "scalar_of (ASCII ''<'')") otherwise_top (empty)
     \<open>drain CutA CutC\<close> \<open>drain CutC CutSaved\<close>
     when_top "angled" (push "CutSaved" "scalar_of (ASCII ''>'')") otherwise_top (empty))
  rtg_end

rtg_fragment cut_dest_branch :: "bool \<Rightarrow> cut_phrase" where
  "cut_dest_branch angled" ::=
    \<open>relocate dd_to_cut id id (dd_dest True)\<close>
    inspect "h" (
      when_top "h CutFlag = None" (empty)
      otherwise_top (\<open>cut_dest_finish angled\<close>))
  rtg_end

rtg_fragment cut_dest :: cut_phrase where
  "cut_dest" ::=
    inspect "h" (
      case_top "h CutSrc"
        on "None" (\<open>cut_dest_branch False\<close>)
        on "Some c" (\<open>cut_dest_branch (point c = (ASCII ''<''))\<close>))
  rtg_end

end
