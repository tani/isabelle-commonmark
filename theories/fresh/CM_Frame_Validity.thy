theory CM_Frame_Validity
  imports CM_Match_Frames CM_Push_Agreement CM_Opening_Agreement CM_Item_Agreement CM_Marker_Agreement
begin

section \<open>Reachable block states keep decodable frames and leaves\<close>

text \<open>Every frame carries numbers (item content columns, list start numbers) and every open
  leaf carries small parameters (fence length, indentation and character, HTML type) that the
  tape encodings must be able to read back. These stay in range across a line step, because
  they originate from bounded syntactic starts only.\<close>

definition leaf_ok :: "bc_leaf \<Rightarrow> bool" where
  "leaf_ok lf = (case lf of
      BLFence c n i info ls \<Rightarrow> i \<le> 3 \<and> 3 \<le> n \<and> (point c = 96 \<or> point c = 126)
    | BLHtml t ls \<Rightarrow> 1 \<le> t \<and> t \<le> 7
    | _ \<Rightarrow> True)"

definition cfg_ok :: "bc_cfg \<Rightarrow> bool" where
  "cfg_ok c = (list_all bc_frame_ok (bfs c) \<and> leaf_ok (blf c))"



lemma leaf_ok_simps [simp]:
  "leaf_ok BLNone" "leaf_ok (BLPara ls)" "leaf_ok (BLIndent ls)"
  "leaf_ok (BLFence c n i info ls) \<longleftrightarrow> i \<le> 3 \<and> 3 \<le> n \<and> (point c = 96 \<or> point c = 126)"
  "leaf_ok (BLHtml t ls) \<longleftrightarrow> 1 \<le> t \<and> t \<le> 7"
  by (simp_all add: leaf_ok_def)

lemma cfg_ok_simp [simp]:
  "cfg_ok (BCfg fs lf rf) \<longleftrightarrow> list_all bc_frame_ok fs \<and> leaf_ok lf"
  by (simp add: cfg_ok_def)

subsection \<open>Frames stay decodable\<close>

lemma list_frame_ok [simp]: "bc_frame_ok (BFList k s its g) = (case s of None \<Rightarrow> True | Some v \<Rightarrow> v < 55296 * 32768)"
  by (cases s) simp_all

lemma frame_ok_add [simp]: "bc_frame_ok (bc_add b f) = bc_frame_ok f"
  by (cases f) simp_all

lemma frame_ok_mark [simp]: "bc_frame_ok (bc_mark f) = bc_frame_ok f"
  by (cases f) (simp_all split: list.splits prod.splits option.splits)

lemma frame_ok_setgap [simp]: "bc_frame_ok (bc_setgap b f) = bc_frame_ok f"
  by (cases f) (simp_all split: option.splits)

lemma frames_ok_pop: "list_all bc_frame_ok fs \<Longrightarrow> list_all bc_frame_ok (bc_pop fs)"
  by (cases fs rule: bc_pop.cases) (simp_all split: option.splits)

lemma cfg_ok_flag [simp]: "cfg_ok (bc_flag b c) = cfg_ok c"
  by (cases c) (simp add: bc_flag_def list_all_iff)

lemma cfg_ok_close_leaf: "cfg_ok c \<Longrightarrow> cfg_ok (bc_close_leaf c)"
  by (cases c; rename_tac fs lf rf; case_tac fs; case_tac lf)
     (auto simp: bc_close_leaf_def split: prod.splits)

lemma cfg_ok_close_to: "cfg_ok c \<Longrightarrow> cfg_ok (bc_close_to n c)"
proof (induction n c rule: bc_close_to.induct)
  case (1 n fs lf rf)
  show ?case
  proof (cases lf)
    case BLNone
    then show ?thesis using 1 frames_ok_pop[of fs]
      by (subst bc_close_to.simps) (auto simp del: bc_close_to.simps)
  next
    case (BLPara ls)
    then show ?thesis using 1 cfg_ok_close_leaf[of "BCfg fs lf rf"]
      by (subst bc_close_to.simps) (auto simp del: bc_close_to.simps)
  next
    case (BLFence ch k i info ls)
    then show ?thesis using 1 cfg_ok_close_leaf[of "BCfg fs lf rf"]
      by (subst bc_close_to.simps) (auto simp del: bc_close_to.simps)
  next
    case (BLIndent ls)
    then show ?thesis using 1 cfg_ok_close_leaf[of "BCfg fs lf rf"]
      by (subst bc_close_to.simps) (auto simp del: bc_close_to.simps)
  next
    case (BLHtml t ls)
    then show ?thesis using 1 cfg_ok_close_leaf[of "BCfg fs lf rf"]
      by (subst bc_close_to.simps) (auto simp del: bc_close_to.simps)
  qed
qed


subsection \<open>Bounds at openings\<close>

fun opening_valid :: "bc_open \<Rightarrow> bool" where
  "opening_valid BOQuote = True"
| "opening_valid (BOItem k s n) = (scalar_valid n \<and> (case s of None \<Rightarrow> True | Some v \<Rightarrow> v < 55296 * 32768))"

fun term_valid :: "bc_term \<Rightarrow> bool" where
  "term_valid (BTFence c n i info) = (i \<le> 3 \<and> 3 \<le> n \<and> (point c = 96 \<or> point c = 126))"
| "term_valid (BTHtml t) = (1 \<le> t \<and> t \<le> 7)"
| "term_valid _ = True"

lemma item_opening_valid:
  assumes "bc_item ip l = Some (key,st,need,l1)"
  shows "opening_valid (BOItem key st need)"
proof -
  obtain col xs where l: "l = (col,xs)" by (cases l)
  obtain ord m v w a b where d: "item_decision col ip xs = Some (ord,m,v,w,a,b)"
    and e: "inflate_item col xs (ord,m,v,w,a,b) = (key,st,need,l1)"
    using item_agrees[of col xs ip] assms unfolding l
    by (cases "item_decision col ip xs") (auto split: prod.splits)
  have bounds: "v < 10 ^ 9" "a + (w + b) \<le> 17" using item_finite[OF d] by auto
  show ?thesis using e bounds
    by (cases ord) (auto simp: scalar_valid_def)
qed

lemma final_term_valid: "term_valid (final_leaf ip l)"
proof (cases "final_leaf ip l")
  case (BTFence c n i info)
  have h: "bc_ind l \<le> 3" "bc_fence_open (bc_rest l) = Some (c,n,info)" "i = bc_ind l"
    by (rule final_fence[OF BTFence])+
  have "3 \<le> n \<and> (point c = 96 \<or> point c = 126)"
    using h(2) by (auto simp: bc_fence_open_def Let_def split: list.splits if_splits)
  then show ?thesis using BTFence h by simp
next
  case (BTHtml t)
  then show ?thesis using final_html[OF BTHtml] by simp
qed simp_all

lemma chain_valid:
  assumes "list_all opening_valid acc" "bc_chain acc ip it l = (os,t,z)"
  shows "list_all opening_valid os \<and> term_valid t"
  using assms
proof (induction acc ip it l rule: bc_chain.induct)
  case (1 acc ip it l)
  show ?case
  proof (cases "bc_quote l")
    case (Some q)
    have rec: "bc_chain (BOQuote # acc) False False q = (os,t,z)"
      using "1.prems" by (subst (asm) bc_chain.simps) (simp add: Some)
    show ?thesis by (rule "1.IH"(2)[OF Some _ rec]) (use "1.prems" in simp)
  next
    case q: None
    show ?thesis
    proof (cases "bc_item ip l")
      case (Some m)
      obtain k v d y where m: "m = (k,v,d,y)" by (cases m)
      have item: "bc_item ip l = Some (k,v,d,y)" using Some m by simp
      have rec: "bc_chain (BOItem k v d # acc) False False y = (os,t,z)"
        using "1.prems" by (subst (asm) bc_chain.simps) (simp add: q Some m)
      show ?thesis using "1.IH"(1)[OF q Some] item_opening_valid[OF item] "1.prems" rec m by simp
    next
      case None
      have "bc_chain acc ip it l = (acc,final_leaf it l,l)"
        using q None by (cases l) (simp only: chain_without_start)
      then show ?thesis using "1.prems" final_term_valid[of it l] by (simp only: prod.inject)
    qed
  qed
qed


subsection \<open>Line transition\<close>

lemma frames_ok_push:
  assumes "list_all opening_valid os" "list_all bc_frame_ok fs"
  shows "list_all bc_frame_ok (bc_push os fs)"
  using assms
proof (induction os arbitrary: fs)
  case Nil then show ?case by simp
next
  case (Cons x os)
  then show ?case by (cases x; cases fs) (auto split: bc_frame.splits if_splits option.splits)
qed

lemma cfg_ok_term:
  assumes "cfg_ok c" "term_valid t"
  shows "cfg_ok (bc_term_eff t l c)"
  using assms by (cases c; rename_tac fs lf rf; case_tac fs; case_tac t)
    (auto simp: bc_term_eff_def split: if_splits)

lemma cfg_ok_start:
  assumes "cfg_ok c" "list_all opening_valid os" "term_valid t"
  shows "cfg_ok (bc_start c k os t l)"
proof -
  let ?c = "bc_close_to (bc_keep (bfs c) k os) c"
  have ok: "cfg_ok ?c" by (rule cfg_ok_close_to[OF assms(1)])
  show ?thesis
  proof (cases ?c)
    case (BCfg fs lf rf)
    show ?thesis
    proof (cases fs)
      case Nil then show ?thesis using ok by (simp add: bc_start_def BCfg)
    next
      case (Cons f tail)
      have p: "list_all bc_frame_ok (bc_push os (bc_mark f # tail))"
        by (rule frames_ok_push[OF assms(2)]) (use ok in \<open>simp add: BCfg Cons\<close>)
      have "cfg_ok (bc_term_eff t l (BCfg (bc_push os (bc_mark f # tail)) BLNone rf))"
        by (rule cfg_ok_term[OF _ assms(3)]) (simp add: p)
      then show ?thesis by (simp add: bc_start_def BCfg Cons)
    qed
  qed
qed

lemma cfg_ok_general:
  assumes "cfg_ok (BCfg fs lf rf)"
  shows "cfg_ok (bc_general (BCfg fs lf rf) k l)"
proof -
  have close: "cfg_ok (bc_close_to k (BCfg fs lf rf))" by (rule cfg_ok_close_to[OF assms])
  show ?thesis
  proof (cases "bc_underlined lf (k = length fs) l")
    case None
    obtain os t z where chain: "bc_chain [] (bc_is_para lf \<and> k = length fs) (bc_is_para lf) l = (os,t,z)"
      by (cases "bc_chain [] (bc_is_para lf \<and> k = length fs) (bc_is_para lf) l") auto
    have valid: "list_all opening_valid (rev os)" "term_valid t"
      using chain_valid[OF _ chain] by (simp_all add: list_all_iff)
    show ?thesis using assms close cfg_ok_start[OF assms valid]
      by (simp add: bc_general_def Let_def None chain split: bc_leaf.splits del: bc_chain.simps)
  next
    case (Some p)
    then show ?thesis using assms
      by (cases fs) (auto simp: bc_general_def Let_def split: prod.splits)
  qed
qed

lemma cfg_ok_line:
  assumes "cfg_ok c"
  shows "cfg_ok (bc_line c line)"
proof -
  obtain fs lf rf where c: "c = BCfg fs lf rf" by (cases c)
  have ok: "cfg_ok (BCfg fs lf rf)" using assms by (simp add: c)
  obtain k r where mat: "bc_matchl (rev fs) lf (0,line) = (k,r)" by (cases "bc_matchl (rev fs) lf (0,line)")
  show ?thesis
    using ok cfg_ok_general[OF ok, of k r] cfg_ok_general[OF ok, of "length fs" r]
          cfg_ok_close_leaf[OF ok]
    by (auto simp: c bc_line_def mat split: bc_leaf.splits if_splits prod.splits intro!: cfg_ok_close_leaf)
qed

lemma cfg_ok_fold:
  "cfg_ok c \<Longrightarrow> cfg_ok (fold (\<lambda>l c. bc_line c l) ls c)"
  by (induction ls arbitrary: c) (auto intro: cfg_ok_line)

theorem reachable_frame_leaf_valid:
  assumes c_def: "c = fold (\<lambda>l c. bc_line c l) ls (BCfg [BFDoc []] BLNone [])"
  shows "list_all bc_frame_ok (bfs c)" "leaf_ok (blf c)" "bc_wf (bfs c)"
proof -
  have ok: "cfg_ok c" unfolding c_def by (rule cfg_ok_fold) simp
  show "list_all bc_frame_ok (bfs c)" "leaf_ok (blf c)" using ok by (simp_all add: cfg_ok_def)
  show "bc_wf (bfs c)" unfolding c_def by (rule bc_fold_wf) simp
qed

 
lemma wf_frames_weight:
  assumes "bc_wf fs"
  shows "length fs \<le> Suc (frames_weight fs)"
  using assms
proof (induction fs)
  case Nil then show ?case by (simp add: frames_weight_def)
next
  case (Cons f fs)
  show ?case
  proof (cases fs)
    case Nil then show ?thesis by simp
  next
    case (Cons g gs)
    have tail: "bc_wf fs" by (rule bc_wf_tail[OF Cons.prems]) (simp add: Cons)
    have "1 \<le> frame_weight f" using Cons.prems Cons
      by (cases f) (auto simp: bc_wf_def)
    then show ?thesis using Cons.IH[OF tail] by simp
  qed
qed

corollary reachable_frame_length:
  "length (bfs (fold (\<lambda>l c. bc_line c l) ls (BCfg [BFDoc []] BLNone [])))
   \<le> Suc (frames_weight (bfs (fold (\<lambda>l c. bc_line c l) ls (BCfg [BFDoc []] BLNone []))))"
  by (rule wf_frames_weight, rule bc_fold_wf) simp


 end