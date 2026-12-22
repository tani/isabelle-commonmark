theory Convert_Stack
  imports CommonMark_Convert.Convert_Blocks
begin

section \<open>Open-container stack invariant\<close>

text \<open>Forget closed siblings, list contents, and blank-line flags. A list
  item must have a list as its parent, whereas quotes and lists need a
  block-accepting parent. The unique document frame is outermost. Retain list
  keys to check when a new item can reuse a matched list.\<close>

datatype stack_kind = RootTag | QuoteTag | ListTag bc_key | ItemTag

fun stack_tag :: "bc_frame \<Rightarrow> stack_kind" where
  "stack_tag (BFDoc _) = RootTag"
| "stack_tag (BFQuote _) = QuoteTag"
| "stack_tag (BFList k _ _ _) = ListTag k"
| "stack_tag (BFItem _ _ _) = ItemTag"

fun list_top :: "stack_kind list \<Rightarrow> bool" where
  "list_top (ListTag k # ts) = True"
| "list_top _ = False"

primrec legal_stack :: "stack_kind list \<Rightarrow> bool" where
  "legal_stack [] = False"
| "legal_stack (t # ts) = (case t of
     RootTag \<Rightarrow> ts = []
   | ItemTag \<Rightarrow> legal_stack ts \<and> list_top ts
   | _ \<Rightarrow> legal_stack ts \<and> \<not> list_top ts)"

definition bc_wf :: "bc_frame list \<Rightarrow> bool" where
  "bc_wf fs = legal_stack (map stack_tag fs)"

lemma bc_wf_root [simp]: "bc_wf [BFDoc bs]"
  by (simp add: bc_wf_def)

lemma bc_wf_nonempty: "bc_wf fs \<Longrightarrow> fs \<noteq> []"
  by (auto simp: bc_wf_def)

lemma bc_wf_singleton:
  "bc_wf [f] \<Longrightarrow> \<exists>bs. f = BFDoc bs"
  by (cases f) (simp_all add: bc_wf_def)

lemma bc_wf_tail:
  "bc_wf (f # fs) \<Longrightarrow> fs \<noteq> [] \<Longrightarrow> bc_wf fs"
  by (cases f) (auto simp: bc_wf_def)

lemma tag_add [simp]: "stack_tag (bc_add b f) = stack_tag f"
  by (cases f) simp_all

lemma tag_mark [simp]: "stack_tag (bc_mark f) = stack_tag f"
  by (cases f) simp_all

lemma tag_gap [simp]: "stack_tag (bc_setgap b f) = stack_tag f"
  by (cases f) simp_all

lemma tag_flag [simp]: "map stack_tag (bfs (bc_flag b c)) = map stack_tag (bfs c)"
  by (simp add: bc_flag_def comp_def)

lemma tag_close_leaf [simp]:
  "map stack_tag (bfs (bc_close_leaf (BCfg fs leaf refs))) = map stack_tag fs"
  by (cases fs; cases leaf) (auto simp: bc_close_leaf_def split: prod.splits if_splits)

lemma tag_pop:
  assumes "bc_wf fs" "1 < length fs"
  shows "map stack_tag (bc_pop fs) = tl (map stack_tag fs)"
  using assms by (cases fs rule: bc_pop.cases) (auto simp: bc_wf_def)

lemma bc_pop_progress:
  assumes "bc_wf fs" "1 < length fs"
  shows "length (bc_pop fs) < length fs"
  using arg_cong[OF tag_pop[OF assms], of length] assms by simp

lemma bc_pop_wf:
  assumes "bc_wf fs" "1 < length fs"
  shows "bc_wf (bc_pop fs)"
  unfolding bc_wf_def tag_pop[OF assms]
  using assms by (cases fs) (auto simp: bc_wf_def[symmetric] dest: bc_wf_tail)

lemma bc_pop_length:
  assumes "bc_wf fs" "1 < length fs"
  shows "length (bc_pop fs) = length fs - 1"
  using arg_cong[OF tag_pop[OF assms], of length] by simp

lemma bc_wf_drop:
  "bc_wf fs \<Longrightarrow> d < length fs \<Longrightarrow> bc_wf (drop d fs)"
proof (induction d arbitrary: fs)
  case 0
  then show ?case by simp
next
  case (Suc d)
  then show ?case by (cases fs) (auto intro: Suc.IH dest: bc_wf_tail)
qed

text \<open>While closing to a retained depth, a pop from a legal stack always
  succeeds and drops exactly the innermost frame from the shape.\<close>

lemma close_containers:
  assumes "bc_wf fs" "1 \<le> n" "n \<le> length fs"
  shows "map stack_tag (bfs (bc_close_to n (BCfg fs BLNone rf))) =
           drop (length fs - n) (map stack_tag fs) \<and>
         blf (bc_close_to n (BCfg fs BLNone rf)) = BLNone"
  using assms
proof (induction fs rule: length_induct)
  case (1 fs)
  show ?case
  proof (cases "length fs \<le> n")
    case True
    with 1 show ?thesis by (subst (1 2) bc_close_to.simps) simp
  next
    case False
    then have long: "1 < length fs" using 1 by simp
    have shorter: "length (bc_pop fs) < length fs" by (rule bc_pop_progress[OF 1(2) long])
    have len: "length (bc_pop fs) = length fs - 1" by (rule bc_pop_length[OF 1(2) long])
    have ok: "bc_wf (bc_pop fs)" by (rule bc_pop_wf[OF 1(2) long])
    have step: "bc_close_to n (BCfg fs BLNone rf) = bc_close_to n (BCfg (bc_pop fs) BLNone rf)"
      by (subst bc_close_to.simps) (simp only: bc_leaf.case False shorter if_False if_True)
    have eq: "length (bc_pop fs) - n + 1 = length fs - n" using False len by simp
    have enough: "n \<le> length (bc_pop fs)" using False len by simp
    have pop: "map stack_tag (bc_pop fs) = drop 1 (map stack_tag fs)"
      using tag_pop[OF 1(2) long] by (cases fs) auto
    show ?thesis unfolding step
      using "1.IH"[rule_format, OF shorter ok 1(3) enough]
      by (simp only: pop drop_drop add.commute[of 1] eq)
  qed
qed

context
begin

declare bc_close_to.simps [simp del]

lemma close_tags:
  assumes wf: "bc_wf fs" and low: "1 \<le> n" and high: "n \<le> length fs"
  shows "map stack_tag (bfs (bc_close_to n (BCfg fs lf rf))) = drop (length fs - n) (map stack_tag fs)"
    and "blf (bc_close_to n (BCfg fs lf rf)) = BLNone"
proof -
  obtain gs rs where leaf: "bc_close_leaf (BCfg fs lf rf) = BCfg gs BLNone rs"
    using bc_close_leaf_none[of fs lf rf] by (cases "bc_close_leaf (BCfg fs lf rf)") auto
  have tags: "map stack_tag gs = map stack_tag fs" using tag_close_leaf[of fs lf rf] leaf by simp
  have len: "length gs = length fs" using arg_cong[OF tags, of length] by simp
  have ok: "bc_wf gs" using wf by (simp add: bc_wf_def tags)
  have eq: "bc_close_to n (BCfg fs lf rf) = bc_close_to n (BCfg gs BLNone rs)"
  proof (cases "lf = BLNone")
    case True
    with leaf show ?thesis by (cases fs) (auto simp: bc_close_leaf_def)
  next
    case False
    then show ?thesis by (subst bc_close_to.simps) (cases lf; simp_all flip: leaf)
  qed
  have "n \<le> length gs" using high len by simp
  then show "map stack_tag (bfs (bc_close_to n (BCfg fs lf rf))) = drop (length fs - n) (map stack_tag fs)"
    "blf (bc_close_to n (BCfg fs lf rf)) = BLNone"
    using close_containers[OF ok low, of rs] by (simp_all add: eq tags len)
qed

lemma bc_close_wf:
  assumes "bc_wf fs" "1 \<le> n" "n \<le> length fs"
  shows "bc_wf (bfs (bc_close_to n (BCfg fs lf rf)))"
  unfolding bc_wf_def close_tags(1)[OF assms] drop_map
  using bc_wf_drop[OF assms(1), of "length fs - n"] assms(2,3) by (simp add: bc_wf_def)

lemma bc_close_length:
  assumes "bc_wf fs" "1 \<le> n" "n \<le> length fs"
  shows "length (bfs (bc_close_to n (BCfg fs lf rf))) = n"
  using arg_cong[OF close_tags(1)[OF assms, of lf rf], of length] assms(3) by simp

lemmas bc_close_none = close_tags(2)

end

lemma bc_match_upper:
  "bc_matchl gs lf l = (k,r) \<Longrightarrow> k \<le> length gs"
  by (induction gs arbitrary: k l) (auto split: option.splits prod.splits)

lemma bc_root_last:
  "bc_wf fs \<Longrightarrow> \<exists>bs gs. rev fs = BFDoc bs # gs"
proof (induction fs)
  case Nil
  then show ?case by (simp add: bc_wf_def)
next
  case (Cons f fs)
  then show ?case
  proof (cases fs)
    case Nil
    with Cons show ?thesis by (auto dest: bc_wf_singleton)
  next
    case (Cons g gs)
    with \<open>bc_wf (f # fs)\<close> have "bc_wf fs" by (auto dest: bc_wf_tail)
    with Cons.IH show ?thesis by auto
  qed
qed

lemma bc_match_bounds:
  assumes "bc_wf fs" "bc_matchl (rev fs) lf l = (k,r)"
  shows "1 \<le> k \<and> k \<le> length fs"
proof -
  obtain bs gs where e: "rev fs = BFDoc bs # gs" using bc_root_last[OF assms(1)] by blast
  have "1 \<le> k" using assms(2) by (auto simp: e split: prod.splits)
  with bc_match_upper[OF assms(2)] show ?thesis by simp
qed

lemma bc_keep_bounds:
  assumes "bc_wf fs" "1 \<le> k" "k \<le> length fs"
  shows "1 \<le> bc_keep fs k os \<and> bc_keep fs k os \<le> length fs"
proof (cases "k = 1")
  case True
  obtain bs gs where "rev fs = BFDoc bs # gs" using bc_root_last[OF assms(1)] by blast
  with True assms(3) show ?thesis by (simp add: bc_keep_def)
next
  case False
  with assms show ?thesis
    by (auto simp: bc_keep_def split: bc_frame.splits list.splits bc_open.splits if_splits)
qed

text \<open>A retained list accepts only a new item with the same marker. A
  mismatching list must close, exposing its block-accepting parent.\<close>

fun can_open :: "bc_open list \<Rightarrow> stack_kind list \<Rightarrow> bool" where
  "can_open os (ListTag key # ts) =
     (case os of BOItem k s n # rest \<Rightarrow> k = key | _ \<Rightarrow> False)"
| "can_open os _ = True"

lemma can_open_parent:
  "\<not> list_top ts \<Longrightarrow> can_open os ts"
  by (cases ts rule: list_top.cases) simp_all

lemma bc_keep_compatible:
  assumes wf: "bc_wf fs" and low: "1 \<le> k" and high: "k \<le> length fs"
  shows "can_open os (drop (length fs - bc_keep fs k os) (map stack_tag fs))"
proof -
  have bound: "length fs - k < length fs" using low high by simp
  then obtain f tail where split: "drop (length fs - k) fs = f # tail"
    by (cases "drop (length fs - k) fs") auto
  have top: "rev fs ! (k - Suc 0) = f"
    using hd_drop_conv_nth[OF bound] low high split by (simp add: rev_nth)
  have legal: "bc_wf (f # tail)" using bc_wf_drop[OF wf bound] split by simp
  have ix: "length fs - (k - Suc 0) = Suc (length fs - k)" using low high by arith
  have less: "drop (length fs - (k - Suc 0)) fs = tail"
    by (simp only: ix drop_Suc tl_drop[symmetric] split list.sel)
  show ?thesis
  proof (cases f)
    case (BFList key st its g)
    then have parent: "\<not> list_top (map stack_tag tail)" using legal by (simp add: bc_wf_def)
    show ?thesis
      by (auto simp: bc_keep_def top BFList drop_map split[unfolded BFList] less
          split: list.splits bc_open.splits if_splits intro: can_open_parent[OF parent])
  qed (simp_all add: bc_keep_def top drop_map split)
qed

lemma bc_push_wf:
  assumes "bc_wf fs" "can_open os (map stack_tag fs)"
  shows "bc_wf (bc_push os fs)"
  using assms
proof (induction os arbitrary: fs)
  case Nil
  then show ?case by simp
next
  case (Cons o' os)
  then obtain f tail where fs: "fs = f # tail" by (cases fs) (auto dest: bc_wf_nonempty)
  show ?case unfolding bc_push.simps
    by (rule Cons.IH; use Cons.prems in \<open>cases o'; cases f; auto simp: fs bc_wf_def\<close>)
qed

context
begin

lemma bc_flag_wf [simp]: "bc_wf (bfs (bc_flag b c)) = bc_wf (bfs c)"
  by (simp only: bc_wf_def tag_flag)

lemma bc_close_leaf_wf:
  "bc_wf (bfs c) \<Longrightarrow> bc_wf (bfs (bc_close_leaf c))"
  by (cases c) (simp only: bc_wf_def tag_close_leaf bc_cfg.sel)

lemma bc_term_wf [simp]:
  "bc_wf (bfs (bc_term_eff t l (BCfg fs lf rf))) = bc_wf fs"
  by (cases fs; cases t) (auto simp: bc_term_eff_def bc_wf_def split: if_splits)

lemma bc_start_wf:
  assumes ok: "bc_wf fs" and lo: "1 \<le> k" and hi: "k \<le> length fs"
  shows "bc_wf (bfs (bc_start (BCfg fs lf rf) k os t l))"
proof -
  let ?n = "bc_keep fs k os"
  let ?c = "bc_close_to ?n (BCfg fs lf rf)"
  have n: "1 \<le> ?n" "?n \<le> length fs" using bc_keep_bounds[OF assms, of os] by auto
  have wf: "bc_wf (bfs ?c)" by (rule bc_close_wf[OF ok n])
  obtain f tail leaf refs where c: "?c = BCfg (f # tail) leaf refs"
    using bc_wf_nonempty[OF wf] by (cases ?c; cases "bfs ?c") auto
  have compat: "can_open os (map stack_tag (bfs ?c))"
    unfolding close_tags(1)[OF ok n] by (rule bc_keep_compatible[OF assms])
  have legal: "bc_wf (bc_push os (bc_mark f # tail))"
    by (rule bc_push_wf) (use wf compat in \<open>simp_all add: c bc_wf_def\<close>)
  show ?thesis by (simp add: bc_start_def c legal)
qed

lemma bc_general_wf:
  assumes "bc_wf fs" "1 \<le> k" "k \<le> length fs"
  shows "bc_wf (bfs (bc_general (BCfg fs lf rf) k l))"
proof -
  have close: "bc_wf (bfs (bc_close_to k (BCfg fs lf rf)))" by (rule bc_close_wf[OF assms])
  show ?thesis
  proof (cases "bc_underlined lf (k = length fs) l")
    case None
    obtain os t r where chain: "bc_chain [] (bc_is_para lf \<and> k = length fs) (bc_is_para lf) l = (os,t,r)"
      by (cases "bc_chain [] (bc_is_para lf \<and> k = length fs) (bc_is_para lf) l") auto
    show ?thesis by (simp add: bc_general_def Let_def None chain close assms(1) bc_start_wf[OF assms] del: bc_chain.simps)
  next
    case (Some p)
    then show ?thesis using assms(1)
      by (cases fs) (auto simp: bc_general_def Let_def bc_wf_def split: prod.splits)
  qed
qed

lemma bc_line_wf:
  assumes "bc_wf (bfs c)"
  shows "bc_wf (bfs (bc_line c l))"
proof -
  obtain fs lf rf where c: "c = BCfg fs lf rf" by (cases c)
  have ok: "bc_wf fs" using assms by (simp add: c)
  obtain k r where mat: "bc_matchl (rev fs) lf (0,l) = (k,r)" by (cases "bc_matchl (rev fs) lf (0,l)")
  have k: "1 \<le> k" "k \<le> length fs" using bc_match_bounds[OF ok mat] by auto
  have bound: "1 \<le> length fs" using k by simp
  show ?thesis
    by (auto simp: c bc_line_def mat ok bc_general_wf[OF ok k] bc_general_wf[OF ok bound order_refl]
        split: bc_leaf.splits if_splits prod.splits intro!: bc_close_leaf_wf)
qed


lemma bc_fold_wf:
  "bc_wf (bfs c) \<Longrightarrow> bc_wf (bfs (fold (\<lambda>l c. bc_line c l) ls c))"
  by (induction ls arbitrary: c) (auto intro: bc_line_wf)

text \<open>EOF always leaves the unique document frame and no unresolved leaf.
  In particular the other branch of the result projection is unreachable.\<close>

theorem bc_eof:
  assumes wf: "bc_wf (bfs c)"
  obtains bs refs where "bc_close_to 1 c = BCfg [BFDoc bs] BLNone refs"
proof -
  obtain fs lf rf where c: "c = BCfg fs lf rf" by (cases c)
  have ok: "bc_wf fs" using wf c by simp
  have n: "1 \<le> length fs" using bc_wf_nonempty[OF ok] by (cases fs) auto
  obtain gs leaf rs where e: "bc_close_to 1 c = BCfg gs leaf rs" by (cases "bc_close_to 1 c")
  have "length gs = 1" "bc_wf gs" "leaf = BLNone"
    using bc_close_length[OF ok order_refl n, of lf rf] bc_close_wf[OF ok order_refl n, of lf rf]
          bc_close_none[OF ok order_refl n, of lf rf] e unfolding c by (simp_all only: bc_cfg.sel)
  then show thesis using e that by (cases gs) (auto dest: bc_wf_singleton)
qed

theorem read_blocks_closed:
  obtains bs refs where
    "bc_close_to 1 (fold (\<lambda>l c. bc_line c l) ls (BCfg [BFDoc []] BLNone [])) =
       BCfg [BFDoc bs] BLNone refs"
    "read_blocks ls = (rev bs, rev refs)"
proof -
  let ?c = "fold (\<lambda>l c. bc_line c l) ls (BCfg [BFDoc []] BLNone [])"
  have "bc_wf (bfs ?c)" by (rule bc_fold_wf) simp
  then obtain bs refs where e: "bc_close_to 1 ?c = BCfg [BFDoc bs] BLNone refs" by (rule bc_eof)
  show thesis by (rule that[OF e]) (simp only: read_blocks_def bc_blocks_def e bc_cfg.case list.case bc_frame.case)
qed

end

end
