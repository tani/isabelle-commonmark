theory CM_Match_Blocks_Taken
  imports CM_Match_Blocks_Start CM_Match_Blocks_Close
begin

section \<open>Continuing a leaf before considering new blocks\<close>

lemma mbl_not_taken:
  assumes m: "bc_matchl (rev fs) lf (0,line) = (k,l1)"
    and nt: "\<not> blk_taken (mb_leaf lf) (k = length fs) l1"
  shows "bc_line (BCfg fs lf rf) line = bc_general (BCfg fs lf rf) k l1"
  unfolding bc_line_def bc_cfg.case m prod.case
  using nt by (cases lf) (auto simp: blk_taken_def mb_ind mb_blank mbh_end split: if_splits)

lemma taken_match:
  assumes m: "bc_matchl (rev fs) lf (0,line) = (k,l1)"
  shows "blk_matchl (rev (map mb_frame fs)) (mb_leaf lf) (0,line) = (k,l1)"
  using mb_matchl[of "rev fs" lf "(0,line)"] m by (simp add: rev_map)

lemma taken_unique:
  assumes m: "blk_matchl (rev fs) lf (0,line) = (k,l1)"
    and t: "blk_taken lf (k = length fs) l1"
    and a: "blk_line (Cfg fs lf rf) line c"
    and b: "blk_line (Cfg fs lf rf) line d"
  shows "c = d"
  using a b m t
  by (elim blk_line.cases) (auto simp: blk_taken_def dest: mb_leaf_unique)

lemma mbl_taken_sound:
  assumes m: "bc_matchl (rev fs) lf (0,line) = (k,l1)" and wf: "bc_wf fs"
    and t: "blk_taken (mb_leaf lf) (k = length fs) l1"
  shows "blk_line (mb_cfg (BCfg fs lf rf)) line (mb_cfg (bc_line (BCfg fs lf rf) line))"
proof -
  have k: "k = length fs" using t unfolding blk_taken_def by simp
  have mat: "blk_matchl (rev (map mb_frame fs)) (mb_leaf lf) (0,line) = (length (map mb_frame fs),l1)"
    using taken_match[OF m] k by simp
  have close: "blk_close_leaf (Cfg (map mb_frame fs) (mb_leaf leaf) (rev rf))
          (mb_cfg (bc_close_leaf (BCfg fs leaf rf)))" if "leaf \<noteq> BLNone" for leaf
    using mb_close_leaf_sound[OF bc_wf_nonempty[OF wf] that, of rf] by simp
  note initial = bc_line_def bc_cfg.case m prod.case if_P[OF k]
  show ?thesis
  proof (cases lf)
    case BLNone
    with t show ?thesis by (simp add: blk_taken_def)
  next
    case BLPara
    with t show ?thesis by (simp add: blk_taken_def)
  next
    case (BLFence ch n i info ls)
    show ?thesis
    proof (cases "bc_ind l1 \<le> 3 \<and> bc_fence_close ch n (bc_rest l1)")
      case True
      have cl: "blk_close_leaf (Cfg (map mb_frame fs) (LFence ch n i info (rev ls)) (rev rf))
            (mb_cfg (bc_close_leaf (BCfg fs (BLFence ch n i info ls) rf)))"
        using close[of "BLFence ch n i info ls"] by simp
      show ?thesis unfolding initial unfolding BLFence bc_leaf.case if_P[OF True] mb_flag mb_cfg.simps mb_leaf.simps
        by (rule blk_line.line_fence_close[OF mat[unfolded BLFence mb_leaf.simps] _ _ cl])
          (use True in \<open>simp_all add: mb_ind mb_rest mb_fence_close\<close>)
    next
      case False
      show ?thesis unfolding initial unfolding BLFence bc_leaf.case if_not_P[OF False] mb_flag mb_cfg.simps mb_leaf.simps rev.simps mb_skip
        by (rule blk_line.line_fence_text[OF mat[unfolded BLFence mb_leaf.simps]])
          (use False in \<open>simp add: mb_ind mb_rest mb_fence_close\<close>)
    qed
  next
    case (BLIndent ls)
    have ind: "4 \<le> bc_ind l1 \<or> bc_blank (snd l1)" using t by (simp add: BLIndent blk_taken_def mb_ind mb_blank)
    show ?thesis unfolding initial unfolding BLIndent bc_leaf.case if_P[OF ind] unfolding mb_flag mb_cfg.simps mb_leaf.simps
        rev.simps mb_skip mb_blank
      by (rule blk_line.line_indent_text[OF mat[unfolded BLIndent mb_leaf.simps]])
        (use ind in \<open>simp add: mb_ind mb_blank\<close>)
  next
    case (BLHtml ty ls)
    show ?thesis
    proof (cases "html_end ty (snd l1)")
      case False
      show ?thesis unfolding initial unfolding BLHtml bc_leaf.case if_P[OF False] mb_flag mb_cfg.simps mb_leaf.simps rev.simps mb_blank
        by (rule blk_line.line_html_text[OF mat[unfolded BLHtml mb_leaf.simps]])
          (use False in \<open>simp add: mbh_end\<close>)
    next
      case True
      have ty: "ty \<le> 5" using t True by (auto simp: BLHtml blk_taken_def mbh_end)
      have cl: "blk_close_leaf (Cfg (map mb_frame fs) (LHtml ty (rev ls @ [snd l1])) (rev rf))
             (mb_cfg (bc_close_leaf (BCfg fs (BLHtml ty (snd l1 # ls)) rf)))"
        using close[of "BLHtml ty (snd l1 # ls)"] by simp
      have ending: "\<not> \<not> html_end ty (snd l1)" using True by simp
      show ?thesis unfolding initial unfolding BLHtml bc_leaf.case if_not_P[OF ending] if_P[OF ty]
          mb_flag mb_cfg.simps mb_leaf.simps
        by (rule blk_line.line_html_end[OF mat[unfolded BLHtml mb_leaf.simps] ty _ cl])
          (use True in \<open>simp add: mbh_end\<close>)
    qed
  qed
qed

lemma mbl_taken_complete:
  assumes m: "bc_matchl (rev fs) lf (0,line) = (k,l1)" and wf: "bc_wf fs"
    and t: "blk_taken (mb_leaf lf) (k = length fs) l1"
    and step: "blk_line (mb_cfg (BCfg fs lf rf)) line d"
  shows "d = mb_cfg (bc_line (BCfg fs lf rf) line)"
  by (rule taken_unique[OF taken_match[OF m] _ step[unfolded mb_cfg.simps]
      mbl_taken_sound[OF m wf t, of rf, unfolded mb_cfg.simps]]) (simp add: t)

end
