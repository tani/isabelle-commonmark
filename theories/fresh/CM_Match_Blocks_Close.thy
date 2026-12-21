theory CM_Match_Blocks_Close
  imports CM_Match_Blocks_Frames
begin

section \<open>Closing leaves and containers to a retained depth\<close>

lemma mb_cfg_none [simp]: "clf (mb_cfg c) = LNone \<longleftrightarrow> blf c = BLNone"
  by (cases c) simp

lemma mb_lines_rev: "bc_lines ls = blk_lines (rev ls)"
  using mb_lines[of "rev ls"] by simp

lemma mb_ptext_rev: "bc_ptext ls = blk_para_text (rev ls)"
  using mb_ptext[of "rev ls"] by simp

lemma mb_close_leaf_sound:
  assumes ne: "fs \<noteq> []" and leaf: "lf \<noteq> BLNone"
  shows "blk_close_leaf (mb_cfg (BCfg fs lf rf)) (mb_cfg (bc_close_leaf (BCfg fs lf rf)))"
proof -
  obtain f gs where fs: "fs = f # gs" using ne by (cases fs) auto
  show ?thesis
  proof (cases lf)
    case BLNone
    with leaf show ?thesis by simp
  next
    case (BLPara ls)
    obtain ds rest where eq: "read_defs (bc_ptext ls) = (ds,rest)" by (cases "read_defs (bc_ptext ls)")
    have defs: "spec_definitions (blk_para_text (rev ls)) ds rest" using eq
      by (simp only: read_defs_iff mb_ptext_rev)
    show ?thesis using blk_close_leaf.close_para[OF defs, of "mb_frame f" "map mb_frame gs" "rev rf"]
      by (cases "rest = []") (simp_all add: BLPara fs bc_close_leaf_def eq mb_add blk_adds_def)
  next
    case (BLFence c n i info ls)
    show ?thesis by (simp add: BLFence fs bc_close_leaf_def mb_add mb_lines_rev)
      (rule blk_close_leaf.close_fence, simp add: decode_markup_iff)
  next
    case (BLIndent ls)
    have blank: "bc_blank = blk_blank" by (rule ext) (rule mb_blank)
    show ?thesis by (simp add: BLIndent fs bc_close_leaf_def mb_add mb_lines_rev blank)
      (rule blk_close_leaf.close_indent[where ls="rev ls", simplified])
  next
    case (BLHtml ty ls)
    show ?thesis by (simp add: BLHtml fs bc_close_leaf_def mb_add mb_lines_rev)
      (rule blk_close_leaf.close_html)
  qed
qed

lemma mb_leaf_unique:
  assumes "blk_close_leaf c a" "blk_close_leaf c b"
  shows "a = b"
  using assms(1) assms(2) by (induction rule: blk_close_leaf.induct)
    (auto elim!: blk_close_leaf.cases simp: read_defs_iff decode_markup_iff)

lemma mb_close_leaf_complete:
  assumes h: "blk_close_leaf (mb_cfg c) c2"
  shows "blf c \<noteq> BLNone \<and> c2 = mb_cfg (bc_close_leaf c)"
proof -
  obtain fs lf rf where c: "c = BCfg fs lf rf" by (cases c)
  have "cfs (mb_cfg c) \<noteq> [] \<and> clf (mb_cfg c) \<noteq> LNone"
    using h by (cases rule: blk_close_leaf.cases) auto
  then have ne: "fs \<noteq> []" "lf \<noteq> BLNone" by (simp_all add: c)
  show ?thesis using mb_leaf_unique[OF h[unfolded c] mb_close_leaf_sound[OF ne]] ne by (simp add: c)
qed

text \<open>Closing to a retained depth is total on legal stacks. First
  close the leaf if present, then induct on the number of containers.\<close>

lemma mb_close_nonempty:
  assumes "lf \<noteq> BLNone"
  shows "bc_close_to n (BCfg fs lf rf) = bc_close_to n (bc_close_leaf (BCfg fs lf rf))"
  using assms by (subst bc_close_to.simps) (cases lf; simp_all only: bc_leaf.case; simp)

lemma mb_close_pop:
  assumes "n < length fs"
  shows "bc_close_to n (BCfg fs BLNone rf) = bc_close_to n (BCfg (bc_pop fs) BLNone rf)"
proof (cases "length (bc_pop fs) < length fs")
  case True
  with assms show ?thesis by (subst bc_close_to.simps) (simp only: bc_leaf.case if_True if_False not_le[symmetric] simp_thms)
next
  case False
  then have "bc_pop fs = fs" by (cases fs rule: bc_pop.cases) auto
  then show ?thesis by simp
qed

lemma mb_close_containers:
  assumes "bc_wf fs" "1 \<le> n" "n \<le> length fs"
  shows "blk_close_to n (mb_cfg (BCfg fs BLNone rf)) (mb_cfg (bc_close_to n (BCfg fs BLNone rf)))"
  using assms
proof (induction fs rule: length_induct)
  case (1 fs)
  show ?case
  proof (cases "length fs = n")
    case True
    have stop: "bc_close_to n (BCfg fs BLNone rf) = BCfg fs BLNone rf"
      by (subst bc_close_to.simps) (simp add: True)
    show ?thesis unfolding stop mb_cfg.simps mb_leaf.simps
      by (rule blk_close_to.to_done) (simp add: True)
  next
    case False
    have lt: "n < length fs" using False 1 by simp
    have long: "1 < length fs" using lt 1 by simp
    have sz: "n \<le> length (bc_pop fs)" using bc_pop_length[OF 1(2) long] lt by simp
    have ih: "blk_close_to n (mb_cfg (BCfg (bc_pop fs) BLNone rf))
       (mb_cfg (bc_close_to n (BCfg (bc_pop fs) BLNone rf)))"
      by (rule "1.IH"[rule_format, OF bc_pop_progress[OF 1(2) long] bc_pop_wf[OF 1(2) long] 1(3) sz])
    show ?thesis unfolding mb_close_pop[OF lt] mb_cfg.simps mb_leaf.simps
      by (rule blk_close_to.to_pop) (simp add: lt, rule ih[unfolded mb_cfg.simps mb_leaf.simps mb_pop])
  qed
qed

lemma mb_close_to_sound:
  assumes wf: "bc_wf fs" and lo: "1 \<le> n" and hi: "n \<le> length fs"
  shows "blk_close_to n (mb_cfg (BCfg fs lf rf)) (mb_cfg (bc_close_to n (BCfg fs lf rf)))"
proof (cases "lf = BLNone")
  case True
  show ?thesis unfolding True by (rule mb_close_containers[OF assms])
next
  case False
  let ?c = "bc_close_leaf (BCfg fs lf rf)"
  have cl: "blk_close_leaf (mb_cfg (BCfg fs lf rf)) (mb_cfg ?c)"
    by (rule mb_close_leaf_sound[OF bc_wf_nonempty[OF wf] False])
  obtain gs rs where c: "?c = BCfg gs BLNone rs"
    using bc_close_leaf_none[of fs lf rf] by (cases ?c) auto
  have ok: "bc_wf gs" using bc_close_leaf_wf[of "BCfg fs lf rf"] wf by (simp add: c)
  have high: "n \<le> length gs" using hi bc_close_leaf_len[of fs lf rf] by (simp only: c bc_cfg.sel)
  show ?thesis unfolding mb_close_nonempty[OF False] c mb_cfg.simps
    by (rule blk_close_to.to_leaf[OF _ cl[unfolded c mb_cfg.simps]])
      (simp add: False, rule mb_close_containers[OF ok lo high, unfolded mb_cfg.simps])
qed

text \<open>The converse is an induction over the derivation itself. It does
  not require a reachability hypothesis: the done rule tests exact depth,
  and only the step for a non-empty leaf can change the definitions.\<close>

lemma mb_close_to_complete:
  assumes "blk_close_to n (mb_cfg c) c2"
  shows "c2 = mb_cfg (bc_close_to n c)"
  using assms
proof (induction n "mb_cfg c" c2 arbitrary: c rule: blk_close_to.induct)
  case (to_done fs n rf)
  obtain gs lf rs where c: "c = BCfg gs lf rs" by (cases c)
  with to_done have leaf: "lf = BLNone" and len: "length gs = n" and eq: "Cfg fs LNone rf = mb_cfg c"
    by (auto dest: sym[of LNone])
  show ?case unfolding eq c leaf by (subst bc_close_to.simps) (simp add: len)
next
  case (to_leaf lf fs rf c1 n c2)
  obtain gs l rs where c: "c = BCfg gs l rs" by (cases c)
  have h: "blk_close_leaf (mb_cfg c) c1" using to_leaf by simp
  from mb_close_leaf_complete[OF h] have l: "l \<noteq> BLNone" and eq: "c1 = mb_cfg (bc_close_leaf c)"
    unfolding c by simp_all
  have "c2 = mb_cfg (bc_close_to n (bc_close_leaf c))" by (rule to_leaf(4)[OF eq])
  then show ?case unfolding c mb_close_nonempty[OF l] .
next
  case (to_pop n fs rf c2)
  obtain gs lf rs where c: "c = BCfg gs lf rs" by (cases c)
  with to_pop have leaf: "lf = BLNone" and lt: "n < length gs" and eq: "fs = map mb_frame gs" "rf = rev rs"
    by (auto dest: sym[of LNone])
  have "Cfg (blk_pop fs) LNone rf = mb_cfg (BCfg (bc_pop gs) BLNone rs)" by (simp add: eq mb_pop)
  then show ?case unfolding c leaf mb_close_pop[OF lt] by (rule to_pop(3))
qed

end
