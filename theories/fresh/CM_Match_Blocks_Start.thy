theory CM_Match_Blocks_Start
  imports CM_Match_Blocks_Frames
begin

section \<open>Frame matching and start effects agree with the block judgments\<close>

lemma mb_mat1: "blk_mat1 (mb_frame f) h l = bc_mat1 f h l"
  by (cases f) (simp_all add: mb_quote mb_blank mb_ind mb_skip)

lemma mb_matchl: "blk_matchl (map mb_frame fs) (mb_leaf lf) l = bc_matchl fs lf l"
  by (induction fs arbitrary: l) (simp_all add: mb_mat1 split: option.splits prod.splits)

lemma mb_push: "map mb_frame (bc_push os fs) = blk_push (map mb_op os) (map mb_frame fs)"
proof (induction os arbitrary: fs)
  case Nil
  then show ?case by simp
next
  case (Cons o' os)
  show ?case
  proof (cases o')
    case BOQuote
    then show ?thesis using Cons[of "BFQuote [] # fs"] by simp
  next
    case (BOItem k s n)
    show ?thesis
    proof (cases fs)
      case Nil
      then show ?thesis using BOItem Cons[of "BFItem n [] False # BFList k s [] False # fs"] by simp
    next
      case (Cons f fs')
      then show ?thesis
        using BOItem Cons.IH[of "BFItem n [] False # BFList k s [] False # fs"]
          Cons.IH[of "BFItem n [] False # fs"]
        by (cases f) auto
    qed
  qed
qed

lemma mbs_lines1: "bc_lines [x] = blk_lines [x]"
  using mb_lines[of "[x]"] by simp

lemma mb_term_eff:
  "bfs c \<noteq> [] \<Longrightarrow> mb_cfg (bc_term_eff t l c) = blk_term_eff (mb_tm t) l (mb_cfg c)"
  by (cases c; cases "bfs c"; cases t)
     (auto simp: bc_term_eff_def mb_add mbh_end mb_skip mbs_lines1 mb_rest)

lemma mb_keep:
  assumes "bc_wf fs" "1 \<le> k" "k \<le> length fs"
  shows "bc_keep fs k os = blk_keep (map mb_frame fs) k (map mb_op os)"
proof -
  have "rev (map mb_frame fs) ! (k - 1) = mb_frame (rev fs ! (k - 1))"
    using assms(2,3) by (simp add: rev_map)
  then show ?thesis
    by (cases "rev fs ! (k - 1)"; cases os)
       (auto simp: bc_keep_def blk_keep_def split: bc_open.splits)
qed

lemma mb_top_gap: "bc_top_gap c = blk_top_gap (mb_cfg c)"
  by (cases c; rename_tac fs lf rf; case_tac fs; case_tac "hd fs")
     (auto simp: bc_top_gap_def blk_top_gap_def)

end
