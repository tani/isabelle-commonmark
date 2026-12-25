theory Block_Closing
  imports Dispatch_Preconditions
begin

section \<open>Contracts for the leaf operations\<close>

locale bk_machine =
  fixes n :: nat
  assumes para: "\<And>s f fs rf ls ds r h. bk_clean s \<Longrightarrow> 2997\<le>n \<Longrightarrow> length (f#fs)\<le>n \<Longrightarrow>
    64*(config_weight (BCfg (f#fs) (BLPara ls) rf)+1)\<le>n \<Longrightarrow> read_defs (bc_ptext ls) = (ds,r) \<Longrightarrow>
    derives n (bk_para_finish (map_option scalar_of h)) (bk_cfg s (BCfg (f#fs) (BLPara ls) rf)) []
      (bk_cfg s (BCfg ((if r=[] then f else bc_add (case h of None \<Rightarrow> Paragraph r | Some m \<Rightarrow> Heading m r) f)#fs)
        BLNone (rev ds@rf)))"
    and literal: "\<And>c s. bfs c\<noteq>[] \<Longrightarrow> continue_view (blf c)\<noteq>None \<Longrightarrow> bk_clean s \<Longrightarrow> 2997\<le>n \<Longrightarrow> length (bfs c)\<le>n \<Longrightarrow>
      64*(config_weight c+1)\<le>n \<Longrightarrow> length (bk_run (blf c))\<le>n \<Longrightarrow>
      derives n bk_literal_finish (bk_cfg s c) [] (bk_cfg s (bc_close_leaf c))"
    and terminal: "\<And>s f fs rf t l. bk_clean s \<Longrightarrow> 2997\<le>n \<Longrightarrow> length (f#fs)\<le>n \<Longrightarrow>
      64*(config_weight (BCfg (f#fs) BLNone rf) + length (leaf_payload t l)+1)\<le>n \<Longrightarrow>
      length (leaf_run t)\<le>n \<Longrightarrow> term_valid t \<Longrightarrow>
      derives n (bk_apply_term (leaf_view t)) ((bk_cfg s (BCfg (f#fs) BLNone rf))
        (BkLine:=bk_ink (leaf_payload t l),BkTag:=bk_ink (rev (leaf_run t)))) []
        ((bk_cfg s (bc_term_eff t l (BCfg (f#fs) BLNone rf)))(BkLine:=[],BkTag:=[]))"
begin

lemma bk_finish_derives:
  assumes clean: "bk_clean s" and nonempty: "bfs c\<noteq>[]" and count: "length (bfs c) \<le> n" and low: "2997\<le>n"
    and cap: "64*(config_weight c+1)\<le>n" and width: "length (bk_run (blf c))\<le>n"
  shows "derives n bk_finish (bk_cfg s c) [] (bk_cfg s (bc_close_leaf c))"
proof -
  have kind: "bk_cfg s c BkKind = bk_kind (blf c)" by (simp add: bk_cfg_def bk_leaf_def)
  show ?thesis unfolding bk_finish_def
  proof (rule derives.inspect, cases "continue_view (blf c) \<noteq> None")
    case True
    then show "derives n (case peek (bk_cfg s c) BkKind of None \<Rightarrow> Silent
      | Some (BkLeaf PlainLine) \<Rightarrow> bk_para_finish None | _ \<Rightarrow> bk_literal_finish)
      (bk_cfg s c) [] (bk_cfg s (bc_close_leaf c))"
      using literal[OF nonempty True clean low count cap width] by (cases "blf c"; simp add: peek_def kind)
  next
    case False
    obtain f fs lf rf where c: "c = BCfg (f#fs) lf rf" using nonempty by (cases c; case_tac x1; auto)
    have alt: "lf=BLNone \<or> (\<exists>ls. lf=BLPara ls)" using False by (cases lf; simp add: c)
    show "derives n (case peek (bk_cfg s c) BkKind of None \<Rightarrow> Silent
      | Some (BkLeaf PlainLine) \<Rightarrow> bk_para_finish None | _ \<Rightarrow> bk_literal_finish)
      (bk_cfg s c) [] (bk_cfg s (bc_close_leaf c))"
    proof (cases "lf=BLNone")
      case True
      have z: "bc_close_leaf c = c" by (simp add: c True bc_close_leaf_def)
      show ?thesis using kind by (simp add: peek_def z c True bk_cfg_def bk_leaf_def bc_close_leaf_def derives.skip)
    next
      case False
      obtain ls where ls: "lf=BLPara ls" using alt False by blast
      obtain ds r where defs: "read_defs (bc_ptext ls)=(ds,r)" by (cases "read_defs (bc_ptext ls)")
      have a: "length (f#fs)\<le>n" using count c by simp
      note hit = para[OF clean low a cap[unfolded c ls] defs, where h=None]
      show ?thesis using hit kind by (cases "r=[]"; simp add: peek_def c ls bc_close_leaf_def defs bk_cfg_def bk_leaf_def)
    qed
  qed
qed

lemma bk_close_derives:
  assumes clean: "bk_clean s" and debt: "s BkDebt=[]" and wf: "bc_wf (bfs c)"
    and j: "0<j" "j\<le>length (bfs c)" and count: "length (bfs c) \<le> n" and low: "2997\<le>n"
    and cap: "64*(config_weight c+1)\<le>n" and width: "length (bk_run (blf c))\<le>n"
  shows "derives n bk_close (bk_debt s c j) [] (bk_cfg s (bc_close_to j c))"
proof -
  let ?d = "replicate (length (bfs c)-j) bk_tick"
  have sc: "bk_clean (s(BkDebt:=?d))" using clean by (simp add: bk_clean_def)
  have swap: "bk_cfg (s(BkDebt:=?d)) z = (bk_cfg s z)(BkDebt:=?d)" for z
    by (rule ext; simp add: bk_cfg_def bk_leaf_def bk_base_def)
  obtain fs rf where e: "bc_close_leaf c = BCfg fs BLNone rf"
    using bk_closed_leaf(2)[of c] by (cases "bc_close_leaf c"; simp)
  have len: "length fs = length (bfs c)" using bk_closed_leaf(1)[of c] by (simp add: e)
  have a: "derives n bk_finish (bk_debt s c j) [] ((bk_cfg s (BCfg fs BLNone rf))(BkDebt:=?d))"
    using bk_finish_derives[OF sc bc_wf_nonempty[OF wf] count low cap width] by (simp only: swap e bk_debt_def)
  have fw: "bc_wf fs" using bc_close_leaf_wf[OF wf] by (simp add: e)
  have space: "7*frames_weight fs\<le>n"
  proof -
    have "frames_weight fs \<le> config_weight c" using bc_close_leaf_budget[of c] by (simp add: e config_weight_def)
    then show ?thesis using cap by (simp add: distrib_left; linarith)
  qed
  have clear: "(bk_cfg s z)(BkDebt:=[]) = bk_cfg s z" for z
    by (rule ext; simp add: bk_cfg_def bk_leaf_def bk_base_def debt)
  have eq: "bc_close_to j (BCfg fs BLNone rf) = bc_close_to j c" using bk_close_factor[of j c] by (simp only: e)
  have le: "j\<le>length fs" "length fs\<le>n" using len j count by simp_all
  note b = bk_pay_derives[OF fw j(1) le space, where rf=rf and s=s]
  show ?thesis unfolding bk_close_def by (rule derives_seq0[OF a]) (use b in \<open>simp only: clear eq len\<close>)
qed

end

end
