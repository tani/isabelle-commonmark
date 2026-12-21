theory CM_Match_Blocks_Unique
  imports CM_Match_Blocks_Taken
begin

section \<open>Exclusion of competing line derivations\<close>

lemma blk_close_unique:
  "blk_close_to n c a \<Longrightarrow> blk_close_to n c b \<Longrightarrow> a = b"
proof (induction arbitrary: b rule: blk_close_to.induct)
  case to_done
  from to_done.prems show ?case using to_done.hyps by (cases rule: blk_close_to.cases) auto
next
  case (to_leaf lf fs rf c1 n c2)
  from to_leaf.prems obtain d where leaf: "blk_close_leaf (Cfg fs lf rf) d"
    and close: "blk_close_to n d b" using to_leaf.hyps(1) by (cases rule: blk_close_to.cases) auto
  have "c1 = d" using leaf to_leaf by (blast intro: mb_leaf_unique)
  with close show ?case by (intro to_leaf.IH) simp
next
  case to_pop
  from to_pop.prems show ?case using to_pop.hyps(1) by (cases rule: blk_close_to.cases) (auto intro: to_pop.IH)
qed

lemma blk_chain_unique:
  assumes "blk_chain ip jp l os t r" "blk_chain ip jp l os' t' r'"
  shows "os = os' \<and> t = t' \<and> r = r'"
proof -
  obtain bos bt where a: "map mb_op bos = os" "mb_tm bt = t"
    "bc_chain [] ip jp l = (rev bos @ [], bt, r)" using mb_chain_complete[OF assms(1)] by blast
  obtain bos' bt' where b: "map mb_op bos' = os'" "mb_tm bt' = t'"
    "bc_chain [] ip jp l = (rev bos' @ [], bt', r')" using mb_chain_complete[OF assms(2)] by blast
  from a(3) b(3) have "bos = bos'" "bt = bt'" "r = r'" by (simp_all del: bc_chain.simps)
  with a b show ?thesis by (simp del: bc_chain.simps)
qed

lemma blk_setext_unique:
  "blk_setext ls l n s ds \<Longrightarrow> blk_setext ls l m t es \<Longrightarrow> n = m \<and> s = t \<and> ds = es"
  by (auto simp: blk_setext_def mb_underline[symmetric] read_defs_iff)

lemma blk_new_nonblank:
  assumes chain: "blk_chain a b l os t r" and fresh: "os \<noteq> [] \<or> (t \<noteq> TNone \<and> (t = TText \<longrightarrow> \<not> b))"
  shows "\<not> blk_blank (snd l)"
proof
  assume blank: "blk_blank (snd l)"
  with blk_chain_unique[OF chain blk_chain.chain_none[OF blank]] fresh show False by simp
qed

lemma blk_new_interrupts:
  assumes chain: "blk_chain a True l os t r" and fresh: "os \<noteq> [] \<or> (t \<noteq> TNone \<and> (t = TText \<longrightarrow> \<not> True))"
  shows "blk_start1 a True l"
proof (rule ccontr)
  assume ns: "\<not> blk_start1 a True l"
  from blk_chain_unique[OF chain blk_chain.chain_text[OF blk_new_nonblank[OF assms] ns]] fresh
  show False by simp
qed

lemma general_cases:
  assumes step: "blk_line (Cfg fs lf rf) line d"
    and mat: "blk_matchl (rev fs) lf (0,line) = (k,l)"
    and nt: "\<not> blk_taken lf (k = length fs) l"
  obtains (heading) ls lvl rest ds f fs' where "k = length fs" "lf = LPara ls"
      "blk_setext ls l lvl rest ds" "fs = f # fs'"
      "d = blk_flag False (Cfg (blk_add (Heading lvl rest) f # fs') LNone (rf @ ds))"
    | (start) os t l2 f1 fs2 rf1 where "\<not> blk_setext_at lf (k = length fs) l"
      "blk_chain (blk_ip lf \<and> k = length fs) (blk_ip lf) l os t l2"
      "os \<noteq> [] \<or> (t \<noteq> TNone \<and> (t = TText \<longrightarrow> \<not> blk_ip lf))"
      "blk_close_to (blk_keep fs k os) (Cfg fs lf rf) (Cfg (f1 # fs2) LNone rf1)"
      "d = blk_flag False (blk_term_eff t l2 (Cfg (blk_push os (blk_mark f1 # fs2)) LNone rf1))"
    | (para) ls where "lf = LPara ls" "\<not> blk_blank (snd l)"
      "\<not> blk_start1 (k = length fs) True l" "\<not> blk_setext_at lf (k = length fs) l"
      "d = blk_flag False (Cfg fs (LPara (ls @ [blk_rest l])) rf)"
    | (blank) c1 where "blk_blank (snd l)" "blk_close_to k (Cfg fs lf rf) c1"
      "d = blk_flag (blk_top_gap c1) c1"
  using step mat nt by (cases rule: blk_line.cases)
    (auto simp: blk_taken_def intro: heading start para blank)

lemma start_interrupt:
  assumes chain: "blk_chain (blk_ip lf \<and> k = length fs) (blk_ip lf) l os t r"
    and fresh: "os \<noteq> [] \<or> (t \<noteq> TNone \<and> (t = TText \<longrightarrow> \<not> blk_ip lf))"
    and para: "lf = LPara ls"
  shows "blk_start1 (k = length fs) True l"
proof -
  have ip: "blk_ip lf = True" by (simp add: para blk_ip_def)
  show ?thesis by (rule blk_new_interrupts[OF chain[unfolded ip simp_thms] fresh[unfolded ip]])
qed

lemma blk_line_unique:
  assumes "blk_line c line a" "blk_line c line b"
  shows "a = b"
proof -
  obtain fs lf rf where c: "c = Cfg fs lf rf" by (cases c)
  obtain k l where m: "blk_matchl (rev fs) lf (0,line) = (k,l)"
    by (cases "blk_matchl (rev fs) lf (0,line)")
  note ab = assms[unfolded c]
  show ?thesis
  proof (cases "blk_taken lf (k = length fs) l")
    case True
    then show ?thesis by (rule taken_unique[OF m _ ab])
  next
    case False
    note inv = general_cases[OF ab(2) m False, case_names heading start para blank]
    show ?thesis
    proof (cases rule: general_cases[OF ab(1) m False, case_names heading start para blank])
      case (heading ls lvl rest ds f fs')
      have se: "blk_setext_at lf (k = length fs) l" using heading unfolding blk_setext_at_def by blast
      have ne: "\<not> blk_blank (snd l)" using heading unfolding blk_setext_def by blast
      show ?thesis by (cases rule: inv)
        (use se ne heading in \<open>auto dest: blk_setext_unique\<close>)
    next
      case (start os t l2 f1 fs2 rf1)
      have ne: "\<not> blk_blank (snd l)" by (rule blk_new_nonblank[OF start(2,3)])
      show ?thesis
      proof (cases rule: inv)
        case (heading ls lvl rest ds f fs')
        with start(1) show ?thesis unfolding blk_setext_at_def by blast
      next
        case s: (start os' t' l2' g gs rs)
        have eq: "os = os'" "t = t'" "l2 = l2'" using blk_chain_unique[OF start(2) s(2)] by auto
        have close: "Cfg (f1 # fs2) LNone rf1 = Cfg (g # gs) LNone rs"
          using start(4) s(4) unfolding eq by (rule blk_close_unique)
        with start(5) s(5) eq show ?thesis by auto
      next
        case para
        with start_interrupt[OF start(2,3) para(1)] show ?thesis by simp
      next
        case blank
        with ne show ?thesis by simp
      qed
    next
      case (para ls)
      show ?thesis by (cases rule: inv)
        (use para in \<open>auto simp: blk_setext_at_def blk_ip_def dest: blk_new_interrupts\<close>)
    next
      case (blank c1)
      show ?thesis by (cases rule: inv)
        (use blank in \<open>auto simp: blk_setext_def dest: blk_new_nonblank blk_close_unique\<close>)
    qed
  qed
qed

end
