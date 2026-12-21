theory CM_Tape_Block_Step
  imports CM_Tape_Block_Bank
begin

section \<open>Control at the cut between matched and unmatched containers\<close>

abbreviation bk_col :: "nat \<Rightarrow> source \<Rightarrow> nat" where
  "bk_col col xs \<equiv> (if xs = [] then 0 else col mod 4)"

definition bk_accept_line :: "(nat \<Rightarrow> bool \<Rightarrow> bk_script) \<Rightarrow> bk_script" where
  "bk_accept_line k = (drain BkFrames BkOuter ;;
    Inspect (\<lambda>v. relocate bk_m_lane bk_m bk_get_m (match_containers (v BkKind \<noteq> None))) ;;
    Inspect (\<lambda>v. case v BkCursor of Some (BkMat (MPos _ c)) \<Rightarrow>
       Toss BkCursor ;; k (point c) (v BkOuter = None) | _ \<Rightarrow> Skip))"

definition bk_opening :: "nat \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> (leaf_tag \<Rightarrow> bk_script) \<Rightarrow> bk_script" where
  "bk_opening col ip it k = (relocate bk_ch_lane bk_ch bk_get_ch (read_opening col ip it) ;;
      drain BkStarts BkOpens ;; Inspect (\<lambda>v. case v BkCursor of
        Some (BkCh (CReg (Decided _ tag))) \<Rightarrow> Toss BkCursor ;; k tag | _ \<Rightarrow> Skip))"

definition bk_join :: bk_script where
  "bk_join = join_frames BkOuter BkFrames BkDebt bk_tick"

definition bk_forget_cut :: bk_script where
  "bk_forget_cut = drain BkOuter BkFrames"

definition bk_join_keep :: bk_script where
  "bk_join_keep = bk.keep_probe BkFrames BkOpens (\<lambda>drop. (if drop then Put BkDebt bk_tick else Skip) ;; bk_join)"

end
