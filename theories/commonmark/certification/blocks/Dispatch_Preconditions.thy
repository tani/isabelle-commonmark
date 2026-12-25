theory Dispatch_Preconditions
  imports CommonMark_Grammar.Block_Dispatch Block_Step_Stores CommonMark_Frames.Block_Frame_Operations_Correct
    Setext_Correct Leaf_Carry_Over_Correct
begin

section \<open>A common allowance for one matched line\<close>

definition bk_ready :: "nat \<Rightarrow> bk_store \<Rightarrow> bc_cfg \<Rightarrow> nat \<Rightarrow> source \<Rightarrow> bool" where
  "bk_ready n s c j xs \<longleftrightarrow> bk_free s \<and> bc_wf (bfs c) \<and> leaf_ok (blf c) \<and>
    0<j \<and> j\<le>length (bfs c) \<and> length (bk_run (blf c)) \<le> n \<and> 2997\<le>n \<and>
    512 * (config_weight c + source_capacity xs + 1) \<le> n"

lemma bk_free_rows:
  "bk_free s \<Longrightarrow> bk_clean s" "bk_free s \<Longrightarrow> s BkLine = []" "bk_free s \<Longrightarrow> s BkTag = []"
  "bk_free s \<Longrightarrow> s BkCursor = []" "bk_free s \<Longrightarrow> s BkOuter = []" "bk_free s \<Longrightarrow> s BkDebt = []"
  "bk_free s \<Longrightarrow> s BkOpens = []" "bk_free s \<Longrightarrow> s BkStarts = []"
  by (simp_all add: bk_free_def)

lemma bk_readyD:
  assumes "bk_ready n s c j xs"
  shows "bk_free s" "bc_wf (bfs c)" "leaf_ok (blf c)" "0<j" "j\<le>length (bfs c)"
    "length (bk_run (blf c)) \<le> n" "2997\<le>n" "512*(config_weight c + source_capacity xs + 1) \<le> n"
    "bk_clean s" "0<n" "length (bfs c)\<le>n" "indent_weight xs \<le> n" "length xs \<le> n"
    "64*(config_weight c+1) \<le> n" "bfs c\<noteq>[]"
proof -
  show free: "bk_free s" and wf: "bc_wf (bfs c)" and "leaf_ok (blf c)" and "0<j" and "j\<le>length (bfs c)"
    and "length (bk_run (blf c)) \<le> n" and floor: "2997\<le>n" and cap: "512*(config_weight c + source_capacity xs + 1) \<le> n"
    using assms unfolding bk_ready_def by blast+
  show "bk_clean s" by (rule bk_free_rows[OF free])
  show "0<n" using floor by simp
  have size: "frames_weight (bfs c) \<le> config_weight c" by (simp add: config_weight_def)
  show "length (bfs c) \<le> n" using size wf_frames_weight[OF wf] cap by (simp add: distrib_left; linarith)
  have le: "source_capacity xs \<le> n" using cap by (simp add: distrib_left; linarith)
  show "indent_weight xs \<le> n" using le by (simp add: indent_weight_def source_capacity_def)
  show "length xs \<le> n" using le source_capacity_length[of xs] by simp
  show "64*(config_weight c+1) \<le> n" using cap by (simp add: distrib_left; linarith)
  show "bfs c\<noteq>[]" by (rule bc_wf_nonempty[OF wf])
qed

lemma bk_ordinary_leaf:
  assumes "bc_term ip l = Some t"
  shows "t \<noteq> BTNone \<and> t \<noteq> BTText"
  using assms by (auto simp: bc_term_def Let_def split: if_splits option.splits prod.splits)

lemma bk_no_new:
  assumes "bc_chain acc ip it l = ([],t,z)"
  shows "acc=[] \<and> z=l \<and> t=final_leaf it l"
  using assms
proof (induction acc ip it l rule: bc_chain.induct)
  case (1 acc ip it l)
  show ?case
  proof (cases "bc_quote l")
    case (Some q)
    have a: "bc_chain (BOQuote#acc) False False q = ([],t,z)"
      using "1.prems" by (subst (asm) bc_chain.simps) (simp add: Some)
    show ?thesis using "1.IH"(2)[OF Some a] by simp
  next
    case q: None
    show ?thesis
    proof (cases "bc_item ip l")
      case (Some x)
      obtain k v d y where e: "x=(k,v,d,y)" by (cases x)
      have a: "bc_chain (BOItem k v d#acc) False False y = ([],t,z)"
        using "1.prems" by (subst (asm) bc_chain.simps) (simp add: q Some e)
      show ?thesis using "1.IH"(1)[OF q Some e[symmetric] HOL.refl HOL.refl a] by simp
    next
      case None show ?thesis using "1.prems" by (subst (asm) bc_chain.simps)
        (auto simp: q None final_leaf_def split: option.splits)
    qed
  qed
qed

lemma bk_fallback:
  assumes chain: "bc_chain [] ip it l = ([],t,z)" and plain: "t=BTNone \<or> t=BTText"
  shows "z=l" "(t=BTNone) = bc_blank (snd l)"
  using bk_no_new[OF chain] plain by (auto simp: final_leaf_def split: option.splits if_splits dest: bk_ordinary_leaf)

lemma bk_term_depth: "length (bfs (bc_term_eff t l c)) = length (bfs c)"
  by (cases c; simp add: bc_term_eff_def split: list.splits bc_term.splits if_splits)

lemma bk_push_size:
  "length fs \<le> length (bc_push os fs) \<and> length (bc_push os fs) \<le> length fs + 2 * length os"
proof (induction os arbitrary: fs)
  case Nil then show ?case by simp
next
  case (Cons a os)
  have lo: "length fs \<le> length (add_open a fs)" by (cases a; simp add: add_open_def split: list.splits bc_frame.splits if_splits)
  note ih = Cons.IH[of "add_open a fs"]
  show ?case unfolding Record_Chain_Correct.push_add length_Cons
    apply (rule conjI, rule order_trans[OF lo ih[THEN conjunct1]])
    apply (rule order_trans[OF ih[THEN conjunct2]])
    using add_open_length[of a fs] by simp
qed

lemma bk_closed_leaf:
  "length (bfs (bc_close_leaf c)) = length (bfs c)" "blf (bc_close_leaf c) = BLNone"
  by (cases c; simp)+

lemma bk_close_factor: "bc_close_to j (bc_close_leaf c) = bc_close_to j c"
proof (cases c)
  case (BCfg fs lf rf)
  show ?thesis
  proof (cases "lf=BLNone")
    case True
    have eq: "bc_close_leaf c = c" unfolding BCfg True by (cases fs; simp add: bc_close_leaf_def)
    show ?thesis by (simp only: eq)
  next
    case False
    have e: "bc_close_to j (BCfg fs lf rf) = bc_close_to j (bc_close_leaf (BCfg fs lf rf))"
      by (subst bc_close_to.simps) (use False in \<open>cases lf; simp_all\<close>)
    show ?thesis unfolding BCfg by (rule e[symmetric])
  qed
qed

end
