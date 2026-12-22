theory Block_Step
  imports RTG.RTG_Syntax Block_Bank
begin

section \<open>Control at the cut between matched and unmatched containers\<close>

abbreviation bk_col :: "nat \<Rightarrow> source \<Rightarrow> nat" where
  "bk_col col xs \<equiv> (if xs = [] then 0 else col mod 4)"

rtg_fragment bk_accept_line :: "(nat \<Rightarrow> bool \<Rightarrow> bk_phrase) \<Rightarrow> bk_phrase" where
  "bk_accept_line k" ::=
    \<open>drain BkFrames BkOuter\<close>
    inspect "v" (\<open>relocate bk_m_lane bk_m bk_get_m (match_containers (v BkKind \<noteq> None))\<close>)
    inspect "v" (
      case_top "v BkCursor"
        on "Some (BkMat (MPos _ c))" (
          pop "BkCursor"
          \<open>k (point c) (v BkOuter = None)\<close>)
        on "_" (empty))
  rtg_end

rtg_fragment bk_opening :: "nat \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> (leaf_tag \<Rightarrow> bk_phrase) \<Rightarrow> bk_phrase" where
  "bk_opening col ip it k" ::=
    \<open>relocate bk_ch_lane bk_ch bk_get_ch (read_opening col ip it)\<close>
    \<open>drain BkStarts BkOpens\<close>
    inspect "v" (
      case_top "v BkCursor"
        on "Some (BkCh (CReg (Decided _ tag)))" (
          pop "BkCursor"
          \<open>k tag\<close>)
        on "_" (empty))
  rtg_end

rtg_fragment bk_join :: bk_phrase where
  "bk_join" ::= \<open>join_frames BkOuter BkFrames BkDebt bk_tick\<close>
  rtg_end

rtg_fragment bk_forget_cut :: bk_phrase where
  "bk_forget_cut" ::= \<open>drain BkOuter BkFrames\<close>
  rtg_end

rtg_fragment bk_join_keep :: bk_phrase where
  "bk_join_keep" ::= \<open>
    bk.keep_probe BkFrames BkOpens
      (\<lambda>drop. (if drop then Store BkDebt bk_tick else Silent) ;; bk_join)\<close>
  rtg_end

end
