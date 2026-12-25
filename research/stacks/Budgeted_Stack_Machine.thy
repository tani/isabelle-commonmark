theory Budgeted_Stack_Machine imports RTG.Grammar_Resources begin

section \<open>Direct dispatch on independently addressed stacks\<close>
text \<open>One dispatch sees only the current stack heads. The height and time
  indices constrain the derivation and are not inspected by the program.
  Each stack can be implemented as a tape with its own head at the top.
  We count push as one stack operation, independent of height. The initial
  store is preloaded, and a final Finish is free.\<close>
inductive budget :: "nat \<Rightarrow> nat \<Rightarrow> ('q,'i,'a,'o) program \<Rightarrow> 'q \<Rightarrow> ('i,'a) store \<Rightarrow> 'o list \<Rightarrow> bool"
  for n where
  finish: "p q (peek s) = Finish \<Longrightarrow> budget n m p q s []"
| jump: "p q (peek s) = Jump r \<Longrightarrow> budget n m p r s ys \<Longrightarrow> budget n (Suc m) p q s ys"
| push: "p q (peek s) = Push r i a \<Longrightarrow> length (s i) < n \<Longrightarrow>
    budget n m p r (s(i := a # s i)) ys \<Longrightarrow> budget n (Suc m) p q s ys"
| pop: "p q (peek s) = Pop r i \<Longrightarrow> s i = a # xs \<Longrightarrow>
    budget n m p r (s(i := xs)) ys \<Longrightarrow> budget n (Suc m) p q s ys"
| emit: "p q (peek s) = Emit r c \<Longrightarrow> budget n m p r s ys \<Longrightarrow> budget n (Suc m) p q s (c # ys)"

lemma budget_add:
  "budget n m p q s ys \<Longrightarrow> budget n (m+j) p q s ys"
proof (induction rule: budget.induct)
  case finish show ?case by (rule budget.finish) (rule finish.hyps)
next
  case jump show ?case by (simp only: add_Suc, rule budget.jump, rule jump.hyps(1), rule jump.IH)
next
  case push show ?case by (simp only: add_Suc, rule budget.push, rule push.hyps(1), rule push.hyps(2), rule push.IH)
next
  case pop show ?case by (simp only: add_Suc, rule budget.pop, rule pop.hyps(1), rule pop.hyps(2), rule pop.IH)
next
  case emit show ?case by (simp only: add_Suc, rule budget.emit, rule emit.hyps(1), rule emit.IH)
qed

lemma budget_ge:
  "budget n m p q s ys \<Longrightarrow> m \<le> k \<Longrightarrow> budget n k p q s ys"
  by (metis budget_add le_iff_add)

lemma run_budget:
  fixes a :: "('i::finite,'a::finite,'o) script"
  assumes run: "runs n a s ys t" and fit: "fits n s"
    and rest: "budget n m dispatch r t zs"
  shows "budget n (remaining n a s + m) dispatch (a#r) s (ys @ zs)"
  using run fit rest
proof (induction arbitrary: r zs m rule: runs.induct)
  case (skip s)
  show ?case by (simp, rule budget.jump[OF _ skip.prems(2)], simp)
next
  case (put s i a)
  show ?case by (simp, rule budget.push[OF _ put.hyps put.prems(2)], simp)
next
  case (toss s i a xs)
  show ?case by (simp, rule budget.pop[OF _ toss.hyps toss.prems(2)], simp)
next
  case (send c s)
  show ?case by (simp, rule budget.emit[OF _ send.prems(2)], simp)
next
  case (seq a s u t b v w)
  have mid: "fits n t" by (rule effects_fits[OF script_effects[OF seq.hyps(1)] seq.prems(1)])
  note x = seq.IH(1)[OF seq.prems(1) seq.IH(2)[OF mid seq.prems(2)]]
  show ?case by (simp only: append_assoc, rule budget_ge[OF budget.jump[OF _ x]], simp)
    (use remaining_seq[OF seq.prems(1) mid, of a b] in arith)
next
  case (inspect f s u t)
  show ?case by (rule budget_ge[OF budget.jump[OF _ inspect.IH[OF inspect.prems]]], simp)
    (use remaining_inspect[where f=f, OF inspect.prems(1)] in arith)
next
  case (stop g s R a)
  show ?case by (simp add: credit_def stop.hyps, rule budget.jump[OF _ stop.prems(2)], simp add: stop.hyps)
next
  case (more g s a u t R v w)
  have mid: "fits n t" by (rule effects_fits[OF script_effects[OF more.hyps(2)] more.prems(1)])
  note x = more.IH(1)[OF more.prems(1) more.IH(2)[OF mid more.prems(2)]]
  show ?case by (simp only: append_assoc, rule budget_ge[OF budget.jump[OF _ x]], simp add: more.hyps(1))
    (use remaining_loop[where a=a and g=g and s=s, OF more.hyps(1) more.prems(1) mid more.hyps(4)] in arith)
qed

theorem direct_dispatch:
  fixes G :: "('v,'i::finite,'a::finite,'inp,'out::finite) grammar"
  assumes cert: "certified G" and out: "generates G xs ys"
  defines "M \<equiv> compile_grammar G"
  shows "finite (addresses (body M))"
    "[body M] \<in> addresses (body M)"
    "\<And>q v. q \<in> addresses (body M) \<Longrightarrow> next_pc (dispatch q v) \<subseteq> addresses (body M)"
    "fits (capacity M xs) (raw_store M xs)"
    "budget (capacity M xs) (grammar_work G * (2 * multiplier G * (length xs + 1)) ^ grammar_nesting G)
       dispatch [body M] (raw_store M xs) ys"
proof -
  show "finite (addresses (body M))" by (rule addresses_finite)
  show "[body M] \<in> addresses (body M)" by (rule body_address)
  show "\<And>q v. q \<in> addresses (body M) \<Longrightarrow> next_pc (dispatch q v) \<subseteq> addresses (body M)" by (rule dispatch_closed)
  let ?n = "capacity M xs"
  note ok = proper_compilation[OF certified_well_formed[OF cert], folded M_def]
  have fit: "fits ?n (raw_store M xs)" by (rule raw_fits[OF ok])
  then show "fits ?n (raw_store M xs)" .
  obtain t where run: "runs ?n (body M) (raw_store M xs) ys t"
    by (rule certified_run[OF cert out, folded M_def])
  have endp: "budget ?n 0 dispatch [] t ([]::'out list)" by (rule budget.finish) simp
  have timed: "budget ?n (remaining ?n (body M) (raw_store M xs)) dispatch [body M] (raw_store M xs) ys"
    using run_budget[OF run fit endp] by simp
  have width: "2 * ?n + 1 \<le> 2 * multiplier G * (length xs + 1)"
    using capacity_room[OF ok, of xs] unfolding capacity_def M_def compilation_factor by (simp only: mult.assoc; linarith)
  have depth: "nesting (body M) = grammar_nesting G"
    by (simp add: M_def compile_grammar_def lower_nesting grammar_nesting_def)
  have wk: "work 0 (body M) = grammar_work G"
    by (simp add: M_def compile_grammar_def lower_work grammar_work_def)
  show "budget ?n (grammar_work G * (2 * multiplier G * (length xs + 1)) ^ grammar_nesting G)
       dispatch [body M] (raw_store M xs) ys"
    by (rule budget_ge[OF timed], rule order_trans[OF remaining_bound[OF fit]],
        rule order_trans[OF work_polynomial[OF eq_refl[OF depth]]], unfold wk,
        rule mult_left_mono, rule power_mono[OF width]) simp_all
qed
end
