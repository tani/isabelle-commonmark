theory Grammar_Stack_Equivalence
  imports Dispatch_Correct Lanes
begin

section \<open>Ranked grammars and time-bounded stack machines\<close>

text \<open>The input letters are placed on the lane i through the coding \<iota>.
  Every lane has height at most K (n + 1) - 2 and at most c (n + 1)^h
  operations are performed.\<close>

definition stack_computes ::
  "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> ('inp \<Rightarrow> 'a) \<Rightarrow> 'i \<Rightarrow> ('q,'i,'a,'o) program \<Rightarrow> 'q \<Rightarrow>
     ('inp list \<Rightarrow> 'o list) \<Rightarrow> bool" where
  "stack_computes K h c \<iota> i p q f \<longleftrightarrow> (\<forall>xs.
     budget (K*(length xs+1)-2) (c*(length xs+1)^h) p q (raw i (map \<iota> xs)) (f xs))"

subsection \<open>Renaming control states\<close>

lemma budget_rename:
  assumes run: "budget B m p q s ys" and q: "q \<in> Q"
    and closed: "\<And>q v. q \<in> Q \<Longrightarrow> next_pc (p q v) \<subseteq> Q"
    and commute: "\<And>q v. q \<in> Q \<Longrightarrow> p' (g q) v = map_action g (p q v)"
  shows "budget B m p' (g q) s ys"
  using run q closed commute
proof (induction rule: budget.induct)
  case (finish p q s m)
  show ?case by (rule budget.finish) (simp add: finish.prems(3)[OF finish.prems(1)] finish.hyps)
next
  case (jump p q s r m ys)
  have r: "r \<in> Q" using jump.prems(2)[OF jump.prems(1), of "peek s"] jump.hyps(1) by simp
  show ?case by (rule budget.jump[OF _ jump.IH[OF r jump.prems(2,3)]])
    (simp_all add: jump.prems(3)[OF jump.prems(1)] jump.hyps(1))
next
  case (push p q s r j a m ys)
  have r: "r \<in> Q" using push.prems(2)[OF push.prems(1), of "peek s"] push.hyps(1) by simp
  show ?case by (rule budget.push[OF _ push.hyps(2) push.IH[OF r push.prems(2,3)]])
    (simp_all add: push.prems(3)[OF push.prems(1)] push.hyps(1))
next
  case (pop p q s r j a zs m ys)
  have r: "r \<in> Q" using pop.prems(2)[OF pop.prems(1), of "peek s"] pop.hyps(1) by simp
  show ?case by (rule budget.pop[OF _ pop.hyps(2) pop.IH[OF r pop.prems(2,3)]])
    (simp_all add: pop.prems(3)[OF pop.prems(1)] pop.hyps(1))
next
  case (emit p q s r d m ys)
  have r: "r \<in> Q" using emit.prems(2)[OF emit.prems(1), of "peek s"] emit.hyps(1) by simp
  show ?case by (rule budget.emit[OF _ emit.IH[OF r emit.prems(2,3)]])
    (simp_all add: emit.prems(3)[OF emit.prems(1)] emit.hyps(1))
qed

subsection \<open>From grammars to machines\<close>

theorem grammar_to_stack_embed:
  fixes G :: "('v,'i::finite,'a::finite,'inp,'o::finite) grammar"
    and g :: "('i,'a,'o) pc \<Rightarrow> 'q"
  assumes cert: "certified G" and depth: "grammar_nesting G \<le> h"
    and gen: "\<And>xs ys. generates G xs ys \<longleftrightarrow> ys = f xs"
    and inj: "inj_on g (addresses (body (compile_grammar G)))"
  defines "A \<equiv> addresses (body (compile_grammar G))"
    and "p \<equiv> \<lambda>n v. map_action g
       (dispatch (inv_into (addresses (body (compile_grammar G))) g n) v)"
    and "q0 \<equiv> g [body (compile_grammar G)]"
    and "c \<equiv> grammar_work G * (2 * multiplier G) ^ h"
  shows "finite (g ` A)" "q0 \<in> g ` A" "\<forall>q\<in>g ` A. \<forall>v. next_pc (p q v) \<subseteq> g ` A"
    "stack_computes (multiplier G) h c (raw_code G) (raw_lane G) p q0 f"
proof -
  let ?M = "compile_grammar G"
  have fin: "finite A" unfolding A_def by (rule addresses_finite)
  have entry: "[body ?M] \<in> A" unfolding A_def by (rule body_address)
  have inv: "inv_into A g (g q) = q" if "q \<in> A" for q
    by (rule inv_into_f_f[OF inj[folded A_def] that])
  have pdef: "p n v = map_action g (dispatch (inv_into A g n) v)" for n v
    by (simp add: p_def A_def)
  show "finite (g ` A)" using fin by simp
  show "q0 \<in> g ` A" unfolding q0_def using entry by (rule imageI)
  show "\<forall>q\<in>g ` A. \<forall>v. next_pc (p q v) \<subseteq> g ` A"
  proof (intro ballI allI)
    fix n v assume n: "n \<in> g ` A"
    obtain q where q: "q \<in> A" "n = g q" using n by blast
    have eq: "next_pc (map_action g (dispatch q v)) = g ` next_pc (dispatch q v)"
      by (cases "dispatch q v") simp_all
    have "next_pc (dispatch q v) \<subseteq> A" using q(1) unfolding A_def by (rule dispatch_closed)
    then show "next_pc (p n v) \<subseteq> g ` A" using q eq inv[OF q(1)] by (auto simp: pdef)
  qed
  have pos: "1 \<le> 2 * multiplier G * (length xs + 1)" for xs :: "'inp list"
    using certified_well_formed[OF cert] by (simp add: well_formed_def)
  show "stack_computes (multiplier G) h c (raw_code G) (raw_lane G) p q0 f"
    unfolding stack_computes_def
  proof
    fix xs :: "'inp list"
    have out: "generates G xs (f xs)" by (simp add: gen)
    note run = direct_dispatch(5)[OF cert out]
    have cap: "capacity ?M xs = multiplier G * (length xs + 1) - 2"
      by (simp add: capacity_def compilation_factor)
    have store: "raw_store ?M xs = raw (raw_lane G) (map (raw_code G) xs)"
      by (auto simp: fun_eq_iff raw_store_def raw_def compile_grammar_def)
    have time: "grammar_work G * (2 * multiplier G * (length xs + 1)) ^ grammar_nesting G
        \<le> c * (length xs + 1) ^ h"
      unfolding c_def using mult_le_mono2[OF power_increasing[OF depth pos[of xs]], of "grammar_work G"]
      by (simp only: power_mult_distrib mult.assoc)
    have "budget (capacity ?M xs) (c * (length xs + 1) ^ h) p q0 (raw_store ?M xs) (f xs)"
      unfolding q0_def
    proof (rule budget_rename[where Q=A and p=dispatch and g=g])
      show "budget (capacity ?M xs) (c * (length xs + 1) ^ h) dispatch [body ?M] (raw_store ?M xs) (f xs)"
        by (rule budget_ge[OF run time])
      show "[body ?M] \<in> A" by (rule entry)
      show "next_pc (dispatch q v) \<subseteq> A" if "q \<in> A" for q v
        using that unfolding A_def by (rule dispatch_closed)
      show "p (g q) v = map_action g (dispatch q v)" if "q \<in> A" for q v
        by (simp add: pdef inv[OF that])
    qed
    then show "budget (multiplier G * (length xs + 1) - 2) (c * (length xs + 1) ^ h) p q0
        (raw (raw_lane G) (map (raw_code G) xs)) (f xs)"
      by (simp only: cap store)
  qed
qed

theorem grammar_to_stack:
  fixes G :: "('v,'i::finite,'a::finite,'inp,'o::finite) grammar"
  assumes cert: "certified G" and depth: "grammar_nesting G \<le> h"
    and gen: "\<And>xs ys. generates G xs ys \<longleftrightarrow> ys = f xs"
  shows "\<exists>(Q::nat set) (p::(nat,'i,'a,'o) program) q0 c.
     finite Q \<and> q0 \<in> Q \<and> (\<forall>q\<in>Q. \<forall>v. next_pc (p q v) \<subseteq> Q) \<and>
     stack_computes (multiplier G) h c (raw_code G) (raw_lane G) p q0 f"
proof -
  obtain g :: "('i,'a,'o) pc \<Rightarrow> nat" where inj: "inj_on g (addresses (body (compile_grammar G)))"
    using finite_imp_inj_to_nat_seg[OF addresses_finite] by blast
  note res = grammar_to_stack_embed[OF cert depth gen inj]
  show ?thesis
    by (rule exI, rule exI, rule exI, rule exI, intro conjI, rule res(1), rule res(2), rule res(3), rule res(4))
qed

subsection \<open>Constant time needs no repetition\<close>

definition work_lanes :: "('i,'a) store \<Rightarrow> ('i option+'k,'a+'q) store" where
  "work_lanes s = case_sum (case_option [] (\<lambda>i. map Inl (s i))) (\<lambda>_. [])"

definition work_heads :: "('i option+'k,'a+'q) tops \<Rightarrow> ('i,'a) tops" where
  "work_heads v i = map_option projl (v (Inl (Some i)))"

lemma work_heads_peek:
  "work_heads (peek (work_lanes s :: ('i option+'k,'a+'q) store)) = peek s"
  by (auto simp: fun_eq_iff work_heads_def work_lanes_def peek_def split: list.splits)

lemma work_lanes_update:
  "(work_lanes s :: ('i option+'k,'a+'q) store)(Inl (Some i) := map Inl zs) = work_lanes (s(i := zs))"
  by (rule ext, case_tac x, auto simp: work_lanes_def split: option.splits)

primrec unroll ::
  "('q,'i,'a,'o) program \<Rightarrow> nat \<Rightarrow> 'q \<Rightarrow> ('q,'i,'a,'k,'o) command_phrase" where
  "unroll p 0 q = Silent"
| "unroll p (Suc m) q = Predict (\<lambda>v. case p q (work_heads v) of
       Finish \<Rightarrow> Silent
     | Jump r \<Rightarrow> unroll p m r
     | Push r i a \<Rightarrow> (Store (Inl (Some i)) (Inl a) ;; unroll p m r)
     | Pop r i \<Rightarrow> (Discard (Inl (Some i)) ;; unroll p m r)
     | Emit r d \<Rightarrow> (Yield d ;; unroll p m r))"

lemma unroll_depth:
  fixes p :: "('q::finite,'i::finite,'a::finite,'o) program"
  shows "phrase_nesting (unroll p m q :: ('q,'i,'a,'k::finite,'o) command_phrase) = 0"
proof (induction m arbitrary: q)
  case 0 show ?case by simp
next
  case (Suc m)
  have "phrase_nesting (case a of
       Finish \<Rightarrow> (Silent :: ('q,'i,'a,'k,'o) command_phrase)
     | Jump r \<Rightarrow> unroll p m r
     | Push r i x \<Rightarrow> (Store (Inl (Some i)) (Inl x) ;; unroll p m r)
     | Pop r i \<Rightarrow> (Discard (Inl (Some i)) ;; unroll p m r)
     | Emit r d \<Rightarrow> (Yield d ;; unroll p m r)) = 0" for a
    by (cases a) (simp_all add: Suc)
  then show ?case by (simp add: image_constant_conv)
qed

lemma unroll_run:
  assumes "budget B m p q s ys"
  shows "\<exists>t. derives B (unroll p m q :: ('q,'i,'a,'k,'o) command_phrase)
     (work_lanes s) ys (work_lanes t)"
  using assms
proof (induction rule: budget.induct)
  case (finish p q s m)
  have "derives B (unroll p m q :: ('q,'i,'a,'k,'o) command_phrase) (work_lanes s) [] (work_lanes s)"
  proof (cases m)
    case 0 then show ?thesis by (simp add: derives.skip)
  next
    case (Suc k)
    show ?thesis unfolding Suc unroll.simps
      by (rule derives.inspect) (simp add: work_heads_peek finish derives.skip)
  qed
  then show ?case by blast
next
  case (jump p q s r m ys)
  obtain t where t: "derives B (unroll p m r :: ('q,'i,'a,'k,'o) command_phrase)
      (work_lanes s) ys (work_lanes t)" using jump.IH by blast
  show ?case unfolding unroll.simps
    by (intro exI[of _ t] derives.inspect) (simp add: work_heads_peek jump.hyps(1) t)
next
  case (push p q s r i a m ys)
  obtain t where t: "derives B (unroll p m r :: ('q,'i,'a,'k,'o) command_phrase)
      (work_lanes (s(i := a # s i))) ys (work_lanes t)" using push.IH by blast
  let ?S = "work_lanes s :: ('i option+'k,'a+'q) store"
  have rd: "?S (Inl (Some i)) = map Inl (s i)" by (simp add: work_lanes_def)
  have op: "derives B (Store (Inl (Some i)) (Inl a)) ?S [] (?S(Inl (Some i) := map Inl (a # s i)))"
    using derives.put[where s="?S" and i="Inl (Some i)" and a="Inl a" and n=B] push.hyps(2)
    by (simp add: rd)
  show ?case unfolding unroll.simps
    by (intro exI[of _ t] derives.inspect) (simp add: work_heads_peek push.hyps(1),
      rule derives_seq0[OF op[unfolded work_lanes_update] t])
next
  case (pop p q s r i a zs m ys)
  obtain t where t: "derives B (unroll p m r :: ('q,'i,'a,'k,'o) command_phrase)
      (work_lanes (s(i := zs))) ys (work_lanes t)" using pop.IH by blast
  let ?S = "work_lanes s :: ('i option+'k,'a+'q) store"
  have op: "derives B (Discard (Inl (Some i))) ?S [] (?S(Inl (Some i) := map Inl zs))"
    by (rule derives.toss[where a="Inl a"]) (simp add: work_lanes_def pop.hyps(2))
  show ?case unfolding unroll.simps
    by (intro exI[of _ t] derives.inspect) (simp add: work_heads_peek pop.hyps(1),
      rule derives_seq0[OF op[unfolded work_lanes_update] t])
next
  case (emit p q s r d m ys)
  obtain t where t: "derives B (unroll p m r :: ('q,'i,'a,'k,'o) command_phrase)
      (work_lanes s) ys (work_lanes t)" using emit.IH by blast
  show ?case unfolding unroll.simps
    by (intro exI[of _ t] derives.inspect) (simp add: work_heads_peek emit.hyps(1),
      rule derives.seq[OF derives.send t, simplified])
qed

subsection \<open>From machines to grammars\<close>

definition single_rule ::
  "nat \<Rightarrow> ('inp \<Rightarrow> 'a) \<Rightarrow> 'i \<Rightarrow> ('q,'i,'a,'k,'o) command_phrase \<Rightarrow>
     (unit,'i option+'k,'a+'q,'inp,'o) grammar" where
  "single_rule K \<iota> i ph = Grammar K (Inl (Some i)) (\<lambda>x. Inl (\<iota> x)) () [((), inline_rhs ph)]"

lemma single_start: "start_phrase (single_rule K \<iota> i b) = b"
  by (simp add: single_rule_def Let_def)

lemma single_input:
  "input_attributes (single_rule K \<iota> i b) xs =
     (\<lambda>j. if j = Inl (Some i) then map (\<lambda>x. Inl (\<iota> x)) xs else [])"
  by (simp add: single_rule_def input_attributes_def fun_eq_iff)

lemma single_certified:
  assumes K: "3 \<le> K" and \<iota>: "inj \<iota>"
    and run: "\<And>xs. \<exists>t. derives (K*(length xs+1)-2) b
        (input_attributes (single_rule K \<iota> i b) xs) (f xs) t"
  shows "certified (single_rule K \<iota> i b)"
    "\<And>xs ys. generates (single_rule K \<iota> i b) xs ys \<longleftrightarrow> ys = f xs"
proof -
  let ?G = "single_rule K \<iota> i b"
  have ok: "well_formed ?G"
    using K \<iota> by (simp add: single_rule_def well_formed_def inj_def)
  have tr: "\<exists>d. translates ?G xs (f xs) d \<and> d \<le> K*(length xs+1)-2" for xs
  proof -
    have room: "length xs \<le> K*(length xs+1)-2"
      using mult_right_mono[OF K, of "length xs+1"] by (simp; arith)
    show ?thesis unfolding translates_within[OF ok room] single_start by (rule run)
  qed
  show "certified ?G" unfolding certified_def
  proof (intro conjI allI ok)
    fix xs
    obtain d where d: "translates ?G xs (f xs) d" "d \<le> K*(length xs+1)-2" using tr by blast
    show "\<exists>ys d. translates ?G xs ys d \<and> d+2 \<le> multiplier ?G * (length xs+1)"
      by (intro exI conjI, rule d(1)) (use d(2) mult_right_mono[OF K, of "length xs+1"]
        in \<open>simp add: single_rule_def; arith\<close>)
  qed
  show "\<And>xs ys. generates ?G xs ys \<longleftrightarrow> ys = f xs"
    using tr generates_unique unfolding generates_def by blast
qed

theorem stack_to_grammar:
  fixes p :: "('q::finite,'i::finite,'a::finite,'o::finite) program"
    and \<iota> :: "'inp \<Rightarrow> 'a"
  assumes K: "3 \<le> K" and \<iota>: "inj \<iota>" and names: "h \<le> card (UNIV :: 'k::finite set)"
    and comp: "stack_computes K h c \<iota> i p q f"
  shows "\<exists>G::(unit,'i option+('k \<times> bool),'a+'q,'inp,'o) grammar.
     certified G \<and> grammar_nesting G = h \<and> multiplier G = K \<and>
     raw_lane G = Inl (Some i) \<and> raw_code G = (\<lambda>x. Inl (\<iota> x)) \<and>
     (\<forall>xs ys. generates G xs ys \<longleftrightarrow> ys = f xs)"
proof -
  have exec: "budget (K*(length xs+1)-2) (c*(length xs+1)^h) p q (raw i (map \<iota> xs)) (f xs)" for xs
    using comp unfolding stack_computes_def by blast
  have found: "\<exists>b :: ('q,'i,'a,'k\<times>bool,'o) command_phrase. phrase_nesting b = h \<and>
      (\<forall>xs. \<exists>t. derives (K*(length xs+1)-2) b
         (input_attributes (single_rule K \<iota> i b) xs) (f xs) t)"
  proof (cases "h = 0")
    case True
    let ?b = "unroll p c q :: ('q,'i,'a,'k\<times>bool,'o) command_phrase"
    have "\<exists>t. derives (K*(length xs+1)-2) ?b (input_attributes (single_rule K \<iota> i ?b) xs) (f xs) t" for xs
    proof -
      have input: "input_attributes (single_rule K \<iota> i ?b) xs = work_lanes (raw i (map \<iota> xs))"
        unfolding single_input
        by (auto simp: fun_eq_iff work_lanes_def raw_def split: sum.splits option.splits)
      have run: "budget (K*(length xs+1)-2) c p q (raw i (map \<iota> xs)) (f xs)"
        using exec[of xs] True by simp
      show ?thesis unfolding input using unroll_run[OF run, where 'k="'k\<times>bool"] by blast
    qed
    then show ?thesis using unroll_depth[of p c q] True by metis
  next
    case False
    obtain l :: "(('k\<times>bool)\<times>('k\<times>bool)) list" where l: "fresh_pairs l" "length l = h"
      using finite_names[OF names] by blast
    let ?A = "remdups (map fst l)"
    let ?b = "load_clocks ?A i q ;; nest (Inl undefined) l (copies c (emulator p))
        :: ('q,'i,'a,'k\<times>bool,'o) command_phrase"
    have "\<exists>t. derives (K*(length xs+1)-2) ?b (input_attributes (single_rule K \<iota> i ?b) xs) (f xs) t" for xs
    proof -
      let ?N = "length xs+1"
      let ?B = "K*?N-2"
      have room: "?N \<le> ?B" using mult_right_mono[OF K, of ?N] by (simp; arith)
      have pos: "0 < ?B" using room by arith
      have input: "input_attributes (single_rule K \<iota> i ?b) xs = raw (Inl (Some i)) (map Inl (map \<iota> xs))"
        unfolding single_input by (auto simp: raw_def fun_eq_iff)
      have timed: "budget ?B (?N^length l*c) p q (raw i (map \<iota> xs)) (f xs)"
        using exec[of xs] l(2) by (simp only: mult.commute)
      obtain T where run: "derives ?B (nest (Inl undefined) l (copies c (emulator p)))
         (attach (repr q (raw i (map \<iota> xs))) (inc (\<lambda>_.0) ?A ?N)) (f xs)
         (attach T (inc (\<lambda>_.0) ?A ?N))"
        using clocked_table(2)[OF timed pos room l(1) clocks_ready[OF l(1)]] by blast
      have pre: "length (map \<iota> xs) < ?B" using room by simp
      note load = load_run[OF distinct_remdups pre]
      show ?thesis unfolding input
        by (rule exI, rule derives_seq0[OF load[simplified length_map] run])
    qed
    moreover have "phrase_nesting ?b = h"
      using False l(2) by (simp add: load_depth nest_depth copies_depth[OF emulator_depth])
    ultimately show ?thesis by blast
  qed
  then obtain b :: "('q,'i,'a,'k\<times>bool,'o) command_phrase" where b: "phrase_nesting b = h"
      "\<And>xs. \<exists>t. derives (K*(length xs+1)-2) b (input_attributes (single_rule K \<iota> i b) xs) (f xs) t"
    by blast
  note res = single_certified[OF K \<iota> b(2)]
  have nest: "grammar_nesting (single_rule K \<iota> i b) = h"
    by (simp only: grammar_nesting_def single_start b(1))
  have fields: "multiplier (single_rule K \<iota> i b) = K" "raw_lane (single_rule K \<iota> i b) = Inl (Some i)"
      "raw_code (single_rule K \<iota> i b) = (\<lambda>x. Inl (\<iota> x))"
    by (simp_all add: single_rule_def)
  show ?thesis
    by (intro exI[of _ "single_rule K \<iota> i b"] conjI allI res nest fields)
qed

subsection \<open>The two directions composed\<close>

text \<open>Every certified grammar of depth at most h has a single-rule
  equivalent of depth exactly h with the same multiplier, provided the
  state type is large enough to name the control addresses.\<close>

corollary single_rule_normal_form:
  fixes G :: "('v,'i::finite,'a::finite,'inp,'o::finite) grammar"
  assumes cert: "certified G" and depth: "grammar_nesting G \<le> h"
    and gen: "\<And>xs ys. generates G xs ys \<longleftrightarrow> ys = f xs"
    and states: "card (addresses (body (compile_grammar G))) \<le> card (UNIV :: 'q::finite set)"
    and names: "h \<le> card (UNIV :: 'k::finite set)"
  shows "\<exists>H::(unit,'i option+('k \<times> bool),'a+'q,'inp,'o) grammar.
     certified H \<and> grammar_nesting H = h \<and> multiplier H = multiplier G \<and>
     (\<forall>xs ys. generates H xs ys \<longleftrightarrow> generates G xs ys)"
proof -
  obtain g :: "('i,'a,'o) pc \<Rightarrow> 'q" where inj: "inj_on g (addresses (body (compile_grammar G)))"
    using card_le_inj[OF addresses_finite finite_UNIV states] by blast
  have wf: "well_formed G" by (rule certified_well_formed[OF cert])
  have K: "3 \<le> multiplier G" and code: "inj (raw_code G)"
    using wf by (simp_all add: well_formed_def)
  obtain H :: "(unit,'i option+('k \<times> bool),'a+'q,'inp,'o) grammar" where H:
      "certified H" "grammar_nesting H = h" "multiplier H = multiplier G"
      "\<forall>xs ys. generates H xs ys \<longleftrightarrow> ys = f xs"
    using stack_to_grammar[OF K code names grammar_to_stack_embed(4)[OF cert depth gen inj]]
    by blast
  show ?thesis using H gen by (intro exI[of _ H]) simp
qed

end
