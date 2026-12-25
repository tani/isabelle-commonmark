theory Block_Value_Ranges
  imports Ordered_Start_Bound CommonMark_Attributes.Heading_Range
begin

section \<open>Heading levels and list starts of every reachable outline\<close>

text \<open>The renderer's domain condition (heading levels 1 to 6) and the bound on ordered-list
  starts hold for every block in every open frame, and therefore for the outline at end of
  input. This is proved directly for the line contracts: ATX levels come from at most six
  hash marks, setext levels from the two underline characters, and list starts from at most
  nine digits.\<close>

lemma cvr_ok_blocks_iff: "cvr_ok_blocks bs \<longleftrightarrow> (\<forall>b \<in> set bs. cvr_ok_block b)"
  by (induction bs) auto

lemma cvr_ok_items_iff: "cvr_ok_items items \<longleftrightarrow> (\<forall>bs \<in> set items. cvr_ok_blocks bs)"
  by (induction items) auto

definition blk_sound :: "source block \<Rightarrow> bool" where
  "blk_sound b \<longleftrightarrow> cvr_ok_block b \<and> ordered_ok b"

lemma blk_sound_simps [simp]:
  "blk_sound (Paragraph x)" "blk_sound ThematicBreak" "blk_sound (CodeBlock i b)" "blk_sound (RawBlock s)"
  "blk_sound (Heading n x) \<longleftrightarrow> 1 \<le> n \<and> n \<le> 6"
  by (simp_all add: blk_sound_def)

lemma blk_sound_quote:
  "list_all blk_sound bs \<Longrightarrow> blk_sound (BlockQuote bs)"
  by (simp add: blk_sound_def cvr_ok_blocks_iff list_all_iff)

lemma blk_sound_list:
  "ordered_start st \<Longrightarrow> list_all (list_all blk_sound) items \<Longrightarrow> blk_sound (ListBlock st tg items)"
  by (auto simp: blk_sound_def cvr_ok_items_iff cvr_ok_blocks_iff list_all_iff)

fun frame_sound :: "bc_frame \<Rightarrow> bool" where
  "frame_sound (BFDoc ks) = list_all blk_sound ks"
| "frame_sound (BFQuote ks) = list_all blk_sound ks"
| "frame_sound (BFList k s its g) =
     (ordered_start s \<and> list_all (\<lambda>x. list_all blk_sound (fst x)) its)"
| "frame_sound (BFItem n ks g) = list_all (\<lambda>x. blk_sound (fst x)) ks"

definition cfg_sound :: "bc_cfg \<Rightarrow> bool" where
  "cfg_sound c = list_all frame_sound (bfs c)"

lemma cfg_sound_simp [simp]: "cfg_sound (BCfg fs lf rf) \<longleftrightarrow> list_all frame_sound fs"
  by (simp add: cfg_sound_def)

subsection \<open>Frame operations\<close>

lemma frame_sound_add [intro]:
  "frame_sound f \<Longrightarrow> blk_sound b \<Longrightarrow> frame_sound (bc_add b f)"
  by (cases f) simp_all

lemma frame_sound_mark: "frame_sound f \<Longrightarrow> frame_sound (bc_mark f)"
proof (cases f)
  case (BFItem n ks g)
  then show "frame_sound f \<Longrightarrow> ?thesis" by (cases ks) (auto split: prod.splits)
next
  case (BFList k s its g)
  then show "frame_sound f \<Longrightarrow> ?thesis" by (cases its) (auto split: prod.splits)
qed simp_all

lemma frame_sound_setgap [simp]: "frame_sound (bc_setgap b f) = frame_sound f"
  by (cases f) simp_all

lemma frames_sound_pop: "list_all frame_sound fs \<Longrightarrow> list_all frame_sound (bc_pop fs)"
  by (cases fs rule: bc_pop.cases)
     (auto intro!: frame_sound_add blk_sound_quote blk_sound_list simp: list_all_iff)

lemma cfg_sound_flag [simp]: "cfg_sound (bc_flag b c) = cfg_sound c"
  by (cases c) (simp add: bc_flag_def list_all_iff)

lemma cfg_sound_close_leaf: "cfg_sound c \<Longrightarrow> cfg_sound (bc_close_leaf c)"
  by (cases c; rename_tac fs lf rf; case_tac fs; case_tac lf)
     (auto simp: bc_close_leaf_def split: prod.splits)

lemma cfg_sound_close_to: "cfg_sound c \<Longrightarrow> cfg_sound (bc_close_to n c)"
proof (induction n c rule: bc_close_to.induct)
  case (1 n fs lf rf)
  show ?case
  proof (cases lf)
    case BLNone
    then show ?thesis using 1 frames_sound_pop[of fs]
      by (subst bc_close_to.simps) (auto simp del: bc_close_to.simps)
  next
    case (BLPara ls)
    then show ?thesis using 1 cfg_sound_close_leaf[of "BCfg fs lf rf"]
      by (subst bc_close_to.simps) (auto simp del: bc_close_to.simps)
  next
    case (BLFence ch k i info ls)
    then show ?thesis using 1 cfg_sound_close_leaf[of "BCfg fs lf rf"]
      by (subst bc_close_to.simps) (auto simp del: bc_close_to.simps)
  next
    case (BLIndent ls)
    then show ?thesis using 1 cfg_sound_close_leaf[of "BCfg fs lf rf"]
      by (subst bc_close_to.simps) (auto simp del: bc_close_to.simps)
  next
    case (BLHtml t ls)
    then show ?thesis using 1 cfg_sound_close_leaf[of "BCfg fs lf rf"]
      by (subst bc_close_to.simps) (auto simp del: bc_close_to.simps)
  qed
qed

subsection \<open>Starts\<close>

fun open_sound :: "bc_open \<Rightarrow> bool" where
  "open_sound BOQuote = True"
| "open_sound (BOItem k s n) = ordered_start s"

fun term_sound :: "bc_term \<Rightarrow> bool" where
  "term_sound (BTAtx n b) = (1 \<le> n \<and> n \<le> 6)"
| "term_sound _ = True"

lemma atx_level: "bc_atx xs = Some (n, b) \<Longrightarrow> 1 \<le> n \<and> n \<le> 6"
  by (auto simp: bc_atx_def Let_def split: if_splits)

lemma term_start_sound: "bc_term ip l = Some t \<Longrightarrow> term_sound t"
  by (cases "bc_ind l \<le> 3")
     (auto simp: bc_term_def Let_def dest: atx_level split: option.splits if_splits)

lemma chain_sound:
  assumes "list_all open_sound acc" "bc_chain acc ip it l = (os,t,z)"
  shows "list_all open_sound os \<and> term_sound t"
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
      show ?thesis using "1.IH"(1)[OF q Some] ordered_item_bound[OF item] "1.prems" rec m by simp
    next
      case None
      have eq: "bc_chain acc ip it l =
          (acc, (case bc_term it l of Some t \<Rightarrow> t | None \<Rightarrow> if bc_blank (snd l) then BTNone else BTText), l)"
        using q None by (simp add: bc_chain.simps split: option.splits)
      show ?thesis using "1.prems" eq term_start_sound by (auto split: option.splits)
    qed
  qed
qed

lemma list_sound_push:
  assumes "list_all open_sound os" "list_all frame_sound fs"
  shows "list_all frame_sound (bc_push os fs)"
  using assms
proof (induction os arbitrary: fs)
  case Nil then show ?case by simp
next
  case (Cons x os)
  then show ?case by (cases x; cases fs) (auto split: bc_frame.splits if_splits option.splits)
qed

lemma cfg_sound_term:
  assumes "cfg_sound c" "term_sound t"
  shows "cfg_sound (bc_term_eff t l c)"
  using assms by (cases c; rename_tac fs lf rf; case_tac fs; case_tac t)
    (auto simp: bc_term_eff_def split: if_splits)

lemma cfg_sound_start:
  assumes "cfg_sound c" "list_all open_sound os" "term_sound t"
  shows "cfg_sound (bc_start c k os t l)"
proof -
  let ?c = "bc_close_to (bc_keep (bfs c) k os) c"
  have ok: "cfg_sound ?c" by (rule cfg_sound_close_to[OF assms(1)])
  show ?thesis
  proof (cases ?c)
    case (BCfg fs lf rf)
    show ?thesis
    proof (cases fs)
      case Nil then show ?thesis using ok by (simp add: bc_start_def BCfg)
    next
      case (Cons f tail)
      have p: "list_all frame_sound (bc_push os (bc_mark f # tail))"
        by (rule list_sound_push[OF assms(2)]) (use ok frame_sound_mark in \<open>simp add: BCfg Cons\<close>)
      have "cfg_sound (bc_term_eff t l (BCfg (bc_push os (bc_mark f # tail)) BLNone rf))"
        by (rule cfg_sound_term[OF _ assms(3)]) (simp add: p)
      then show ?thesis by (simp add: bc_start_def BCfg Cons)
    qed
  qed
qed

lemma underline_level: "bc_underline xs = Some n \<Longrightarrow> 1 \<le> n \<and> n \<le> 2"
  by (auto simp: bc_underline_def split: list.splits if_splits)

lemma underlined_level:
  "bc_underlined lf allm l = Some (lvl, rest, ds) \<Longrightarrow> 1 \<le> lvl \<and> lvl \<le> 2"
  by (auto simp: bc_underlined_def dest: underline_level split: bc_leaf.splits if_splits option.splits prod.splits)

lemma cfg_sound_general:
  assumes "cfg_sound (BCfg fs lf rf)"
  shows "cfg_sound (bc_general (BCfg fs lf rf) k l)"
proof -
  have close: "cfg_sound (bc_close_to k (BCfg fs lf rf))" by (rule cfg_sound_close_to[OF assms])
  show ?thesis
  proof (cases "bc_underlined lf (k = length fs) l")
    case None
    obtain os t z where chain: "bc_chain [] (bc_is_para lf \<and> k = length fs) (bc_is_para lf) l = (os,t,z)"
      by (cases "bc_chain [] (bc_is_para lf \<and> k = length fs) (bc_is_para lf) l") auto
    have valid: "list_all open_sound (rev os)" "term_sound t"
      using chain_sound[OF _ chain] by (simp_all add: list_all_iff)
    show ?thesis using assms close cfg_sound_start[OF assms valid]
      by (simp add: bc_general_def Let_def None chain split: bc_leaf.splits del: bc_chain.simps)
  next
    case (Some p)
    obtain lvl rest ds where p: "p = (lvl, rest, ds)" by (cases p)
    have lvl: "1 \<le> lvl \<and> lvl \<le> 2" using underlined_level Some p by blast
    show ?thesis using assms lvl Some p
      by (cases fs) (auto simp: bc_general_def Let_def split: prod.splits)
  qed
qed

theorem bc_eof_sound:
  assumes "bc_close_to 1 c = BCfg [BFDoc ks] BLNone rf" "cfg_sound c"
  shows "cvr_ok_blocks (rev ks)" "list_all ordered_ok (rev ks)"
proof -
  have "cfg_sound (bc_close_to 1 c)" by (rule cfg_sound_close_to[OF assms(2)])
  then have "cfg_sound (BCfg [BFDoc ks] BLNone rf)" by (simp only: assms(1))
  then have "list_all blk_sound ks" by simp
  then show "cvr_ok_blocks (rev ks)" "list_all ordered_ok (rev ks)"
    by (simp_all add: cvr_ok_blocks_iff list_all_iff blk_sound_def)
qed

end
