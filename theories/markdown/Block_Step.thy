theory Block_Step
  imports Block_Bank
begin

section \<open>Control at the cut between matched and unmatched containers\<close>

abbreviation bk_col :: "nat \<Rightarrow> source \<Rightarrow> nat" where
  "bk_col col xs \<equiv> (if xs = [] then 0 else col mod 4)"

definition bk_accept_line :: "(nat \<Rightarrow> bool \<Rightarrow> bk_phrase) \<Rightarrow> bk_phrase" where
  "bk_accept_line k = (drain BkFrames BkOuter ;;
    Predict (\<lambda>v. relocate bk_m_lane bk_m bk_get_m (match_containers (v BkKind \<noteq> None))) ;;
    Predict (\<lambda>v. case v BkCursor of Some (BkMat (MPos _ c)) \<Rightarrow>
       Discard BkCursor ;; k (point c) (v BkOuter = None) | _ \<Rightarrow> Silent))"

definition bk_opening :: "nat \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> (leaf_tag \<Rightarrow> bk_phrase) \<Rightarrow> bk_phrase" where
  "bk_opening col ip it k = (relocate bk_ch_lane bk_ch bk_get_ch (read_opening col ip it) ;;
      drain BkStarts BkOpens ;; Predict (\<lambda>v. case v BkCursor of
        Some (BkCh (CReg (Decided _ tag))) \<Rightarrow> Discard BkCursor ;; k tag | _ \<Rightarrow> Silent))"

definition bk_join :: bk_phrase where
  "bk_join = join_frames BkOuter BkFrames BkDebt bk_tick"

definition bk_forget_cut :: bk_phrase where
  "bk_forget_cut = drain BkOuter BkFrames"

definition bk_join_keep :: bk_phrase where
  "bk_join_keep = bk.keep_probe BkFrames BkOpens (\<lambda>drop. (if drop then Store BkDebt bk_tick else Silent) ;; bk_join)"

end
