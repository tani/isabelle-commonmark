theory CM_Match_Blocks
  imports CM_Match_Blocks_Start CM_Match_Blocks_Close CM_Match_Blocks_Taken CM_Match_Blocks_Unique
begin

section \<open>Agreement of the line step with the block judgment\<close>

subsection \<open>Helpers\<close>

lemma mbl_matchl:
  "blk_matchl (rev (map mb_frame fs)) (mb_leaf lf) l = bc_matchl (rev fs) lf l"
  using mb_matchl[of "rev fs"] by (simp add: rev_map)

lemma mbl_is_para: "blk_ip (mb_leaf lf) = bc_is_para lf"
  by (cases lf) (simp_all add: blk_ip_def bc_is_para_def)

lemma mbl_push_ne: "fs \<noteq> [] \<Longrightarrow> bc_push os fs \<noteq> []"
  by (induction os arbitrary: fs) (auto split: bc_open.splits bc_frame.splits list.splits)

inductive_cases mbl_chain_none: "blk_chain a b l [] TNone l2"
inductive_cases mbl_chain_text: "blk_chain a b l [] TText l2"

lemma mbl_none_blank: "blk_chain a b l [] TNone l2 \<Longrightarrow> blk_blank (snd l)"
  by (erule mbl_chain_none) (auto simp: blk_term_start_def)

lemma mbl_text_inv:
  "blk_chain a b l [] TText l2 \<Longrightarrow> \<not> blk_blank (snd l) \<and> \<not> blk_start1 a b l"
  by (erule mbl_chain_text) (auto simp: blk_term_start_def)

lemma mbl_tm_none [simp]: "(mb_tm t = TNone) = (t = BTNone)"
  by (cases t) simp_all

lemma mbl_tm_text [simp]: "(mb_tm t = TText) = (t = BTText)"
  by (cases t) simp_all

lemma mbl_start_cfg:
  "mb_cfg (bc_flag False (bc_term_eff t l2 (BCfg (bc_push os (bc_mark g1 # gs2)) BLNone rf1))) =
   blk_flag False (blk_term_eff (mb_tm t) l2
     (Cfg (blk_push (map mb_op os) (blk_mark (mb_frame g1) # map mb_frame gs2)) LNone (rev rf1)))"
proof -
  have ne: "bfs (BCfg (bc_push os (bc_mark g1 # gs2)) BLNone rf1) \<noteq> []"
    using mbl_push_ne[of "bc_mark g1 # gs2" os] by simp
  show ?thesis
    by (simp add: mb_flag mb_term_eff[OF ne] mb_push mb_mark)
qed

lemma mbl_keep_close:
  assumes wf: "bc_wf fs" and m: "bc_matchl (rev fs) lf l0 = (k, l1)"
  obtains g1 gs2 rf1 where
    "bc_close_to (bc_keep fs k os) (BCfg fs lf rf) = BCfg (g1 # gs2) BLNone rf1"
    "blk_close_to (blk_keep (map mb_frame fs) k (map mb_op os)) (mb_cfg (BCfg fs lf rf))
       (Cfg (mb_frame g1 # map mb_frame gs2) LNone (rev rf1))"
proof -
  have kb: "1 \<le> k" "k \<le> length fs" using bc_match_bounds[OF wf m] by auto
  have kk: "1 \<le> bc_keep fs k os" "bc_keep fs k os \<le> length fs" using bc_keep_bounds[OF wf kb] by auto
  have snd': "blk_close_to (bc_keep fs k os) (mb_cfg (BCfg fs lf rf))
      (mb_cfg (bc_close_to (bc_keep fs k os) (BCfg fs lf rf)))"
    by (rule mb_close_to_sound[OF wf kk])
  obtain gs lf1 rf1 where e: "bc_close_to (bc_keep fs k os) (BCfg fs lf rf) = BCfg gs lf1 rf1"
    by (cases "bc_close_to (bc_keep fs k os) (BCfg fs lf rf)")
  have l1: "lf1 = BLNone" using bc_close_none[OF wf kk, of lf rf] e by simp
  have len: "length gs = bc_keep fs k os" using bc_close_length[OF wf kk, of lf rf] e by simp
  obtain g1 gs2 where gs: "gs = g1 # gs2" using len kk by (cases gs) auto
  have kp: "bc_keep fs k os = blk_keep (map mb_frame fs) k (map mb_op os)" by (rule mb_keep[OF wf kb])
  show thesis
    apply (rule that[of g1 gs2 rf1])
    using e l1 gs apply simp
    using snd' e l1 gs kp by simp
qed

subsection \<open>Lines not taken by an open leaf\<close>

lemma mbl_general_sound:
  assumes wf: "bc_wf fs"
    and m: "bc_matchl (rev fs) lf (0, line) = (k, l1)"
    and nt: "\<not> blk_taken (mb_leaf lf) (k = length fs) l1"
  shows "blk_line (mb_cfg (BCfg fs lf rf)) line (mb_cfg (bc_general (BCfg fs lf rf) k l1))"
proof -
  have M: "blk_matchl (rev (map mb_frame fs)) (mb_leaf lf) (0, line) = (k, l1)"
    using m by (simp add: mbl_matchl)
  have kb: "1 \<le> k" "k \<le> length fs" using bc_match_bounds[OF wf m] by auto
  show ?thesis
  proof (cases "bc_underlined lf (k = length fs) l1")
    case (Some p)
    then obtain lvl rest ds where p: "bc_underlined lf (k = length fs) l1 = Some (lvl, rest, ds)"
      by (cases p) auto
    from p[unfolded mb_underlined] obtain ls where lf: "lf = BLPara ls" and al: "k = length fs"
      and se: "blk_setext (rev ls) l1 lvl rest ds" by auto
    obtain f fs' where fs: "fs = f # fs'" using bc_wf_nonempty[OF wf] by (cases fs) auto
    have g: "bc_general (BCfg fs lf rf) k l1 =
        bc_flag False (BCfg (bc_add (Heading lvl rest) f # fs') BLNone (rev ds @ rf))"
      using p fs by (simp add: bc_general_def)
    have "blk_line (Cfg (map mb_frame fs) (LPara (rev ls)) (rev rf)) line
        (blk_flag False (Cfg (blk_add (Heading lvl rest) (mb_frame f) # map mb_frame fs') LNone (rev rf @ ds)))"
      apply (rule blk_line.line_setext)
      using M se lf al fs by simp_all
    then show ?thesis using lf g fs by (simp add: mb_flag mb_add)
  next
    case None
    have nse: "\<not> blk_setext_at (mb_leaf lf) (k = length fs) l1"
    proof
      assume "blk_setext_at (mb_leaf lf) (k = length fs) l1"
      then obtain ls lvl rest ds where "mb_leaf lf = LPara ls" "k = length fs" "blk_setext ls l1 lvl rest ds"
        unfolding blk_setext_at_def by auto
      then obtain ls' where "lf = BLPara ls'" "ls = rev ls'" by (cases lf) auto
      with \<open>k = length fs\<close> \<open>blk_setext ls l1 lvl rest ds\<close> have "bc_underlined lf (k = length fs) l1 = Some (lvl, rest, ds)"
        by (simp add: mb_underlined)
      with None show False by simp
    qed
    obtain racc t l2 where ch: "bc_chain [] (bc_is_para lf \<and> k = length fs) (bc_is_para lf) l1 = (racc, t, l2)"
      by (cases "bc_chain [] (bc_is_para lf \<and> k = length fs) (bc_is_para lf) l1") auto
    from mb_chain_sound[OF ch] obtain os where racc: "racc = rev os"
      and bch: "blk_chain (bc_is_para lf \<and> k = length fs) (bc_is_para lf) l1 (map mb_op os) (mb_tm t) l2"
      by auto
    note bch' = bch[folded mbl_is_para]
    show ?thesis
    proof (cases "racc \<noteq> [] \<or> (t \<noteq> BTNone \<and> (t = BTText \<longrightarrow> \<not> bc_is_para lf))")
      case True
      have cond: "map mb_op (rev racc) \<noteq> [] \<or> (mb_tm t \<noteq> TNone \<and> (mb_tm t = TText \<longrightarrow> \<not> blk_ip (mb_leaf lf)))"
        using True by (auto simp: mbl_is_para)
      obtain g1 gs2 rf1 where cl: "bc_close_to (bc_keep fs k (rev racc)) (BCfg fs lf rf) = BCfg (g1 # gs2) BLNone rf1"
        and bcl: "blk_close_to (blk_keep (map mb_frame fs) k (map mb_op (rev racc))) (mb_cfg (BCfg fs lf rf))
           (Cfg (mb_frame g1 # map mb_frame gs2) LNone (rev rf1))"
        by (rule mbl_keep_close[OF wf m]) blast
      have g: "bc_general (BCfg fs lf rf) k l1 =
          bc_flag False (bc_term_eff t l2 (BCfg (bc_push (rev racc) (bc_mark g1 # gs2)) BLNone rf1))"
        using None ch True cl by (simp add: bc_general_def bc_start_def del: bc_chain.simps bc_close_to.simps)
      have "blk_line (Cfg (map mb_frame fs) (mb_leaf lf) (rev rf)) line
          (blk_flag False (blk_term_eff (mb_tm t) l2
            (Cfg (blk_push (map mb_op (rev racc)) (blk_mark (mb_frame g1) # map mb_frame gs2)) LNone (rev rf1))))"
        apply (rule blk_line.line_start)
        using M nt nse cond bcl racc bch' by simp_all
      then show ?thesis using g by (simp add: mbl_start_cfg)
    next
      case False
      then have r0: "racc = []" and tt: "t = BTNone \<or> (t = BTText \<and> bc_is_para lf)" by auto
      show ?thesis
      proof (cases "bc_blank (snd l1)")
        case True
        obtain c1 where c1: "c1 = bc_close_to k (BCfg fs lf rf)" by simp
        have "blk_close_to k (mb_cfg (BCfg fs lf rf)) (mb_cfg c1)"
          unfolding c1 by (rule mb_close_to_sound[OF wf kb])
        have nc: "\<not> (t \<noteq> BTNone \<and> (t = BTText \<longrightarrow> \<not> bc_is_para lf))" using tt by auto
        have g: "bc_general (BCfg fs lf rf) k l1 = bc_flag (bc_top_gap c1) c1"
          using None ch r0 nc True c1 by (auto simp: bc_general_def Let_def simp del: bc_chain.simps bc_close_to.simps)
        have "blk_line (Cfg (map mb_frame fs) (mb_leaf lf) (rev rf)) line
            (blk_flag (blk_top_gap (mb_cfg c1)) (mb_cfg c1))"
          apply (rule blk_line.line_blank)
          using M nt True \<open>blk_close_to k (mb_cfg (BCfg fs lf rf)) (mb_cfg c1)\<close> by (simp_all add: mb_blank)
        then show ?thesis using g by (simp add: mb_flag mb_top_gap)
      next
        case nb: False
        have os0: "os = []" using racc r0 by simp
        have tn: "t \<noteq> BTNone"
        proof
          assume "t = BTNone"
          with bch' os0 have "blk_chain (blk_ip (mb_leaf lf) \<and> k = length fs) (blk_ip (mb_leaf lf)) l1 [] TNone l2"
            by simp
          from mbl_none_blank[OF this] nb show False by (simp add: mb_blank)
        qed
        have tt': "t = BTText" "bc_is_para lf" using tt tn by auto
        then obtain ls where lf: "lf = BLPara ls" by (cases lf) (auto simp: bc_is_para_def)
        have nc: "\<not> (t \<noteq> BTNone \<and> (t = BTText \<longrightarrow> \<not> bc_is_para lf))" using tt by auto
        have g: "bc_general (BCfg fs lf rf) k l1 = bc_flag False (BCfg fs (BLPara (bc_rest l1 # ls)) rf)"
          using None ch r0 nc nb lf by (auto simp: bc_general_def Let_def simp del: bc_chain.simps bc_close_to.simps)
        from bch' r0 racc tt' have "blk_chain (k = length fs) True l1 [] TText l2" by (simp add: mbl_is_para)
        from mbl_text_inv[OF this] have ns: "\<not> blk_start1 (k = length fs) True l1" "\<not> blk_blank (snd l1)" by auto
        have "blk_line (Cfg (map mb_frame fs) (LPara (rev ls)) (rev rf)) line
            (blk_flag False (Cfg (map mb_frame fs) (LPara (rev ls @ [blk_rest l1])) (rev rf)))"
          apply (rule blk_line.line_continue)
          using M lf ns nse by (simp_all add: mb_blank)
        then show ?thesis using g lf by (simp add: mb_flag mb_rest)
      qed
    qed
  qed
qed

subsection \<open>One line\<close>

lemma mb_line_sound:
  assumes wf: "bc_wf (bfs c)"
  shows "blk_line (mb_cfg c) l (mb_cfg (bc_line c l))"
proof -
  obtain fs lf rf where c: "c = BCfg fs lf rf" by (cases c)
  obtain k l1 where m: "bc_matchl (rev fs) lf (0, l) = (k, l1)" by (cases "bc_matchl (rev fs) lf (0, l)")
  have wf': "bc_wf fs" using wf c by simp
  show ?thesis
  proof (cases "blk_taken (mb_leaf lf) (k = length fs) l1")
    case True
    then show ?thesis unfolding c by (rule mbl_taken_sound[OF m wf'])
  next
    case False
    then show ?thesis unfolding c
      by (simp only: mbl_not_taken[OF m False]) (rule mbl_general_sound[OF wf' m False])
  qed
qed

theorem mb_line_iff:
  assumes wf: "bc_wf (bfs c)"
  shows "blk_line (mb_cfg c) l d \<longleftrightarrow> mb_cfg (bc_line c l) = d"
proof
  assume "blk_line (mb_cfg c) l d"
  from blk_line_unique[OF this mb_line_sound[OF wf]] show "mb_cfg (bc_line c l) = d" by simp
next
  assume "mb_cfg (bc_line c l) = d"
  then show "blk_line (mb_cfg c) l d" using mb_line_sound[OF wf, of l] by simp
qed

end
