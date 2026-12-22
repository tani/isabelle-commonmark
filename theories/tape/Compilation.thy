theory Compilation
  imports Grammar.Input Run
begin

section \<open>Structural compilation of phrases\<close>

text \<open>A phrase is lowered constructor by constructor to a script. Named
  productions are typed HOL values that were already resolved by
  application in the source phrase, so there is nothing to expand and
  no return stack on the tape.\<close>

primrec lower :: "('i,'a) phrase \<Rightarrow> ('i,'a) script" where
  "lower Silent = Skip"
| "lower (Store i a) = Put i a"
| "lower (Discard i) = Toss i"
| "lower (Yield c) = Send c"
| "lower (p ;; q) = (lower p ;;> lower q)"
| "lower (Predict f) = Inspect (\<lambda>v. lower (f v))"
| "lower (Repeat R g p) = Loop R g (lower p)"

definition compile_grammar :: "('v,'i,'a) grammar \<Rightarrow> ('i,'a) transducer" where
  "compile_grammar G = Transducer (multiplier G) (raw_lane G) (token_lane G)
    (raw_code G) (raw_decode G) (token_code G) (lower (start_phrase G))"

lemma proper_compilation: "well_formed G \<Longrightarrow> proper (compile_grammar G)"
  by (simp add: well_formed_def proper_def compile_grammar_def)

section \<open>Exact correspondence at a given capacity\<close>

inductive_simps runs_simple:
  "runs n Skip s ys t" "runs n (Put i a) s ys t" "runs n (Toss i) s ys t" "runs n (Send c) s ys t"
  "runs n (p ;;> q) s ys t" "runs n (Inspect f) s ys t"

text \<open>Every source derivation is a run of its lowering.\<close>

lemma lower_derivation: "derives n p s ys t \<Longrightarrow> runs n (lower p) s ys t"
proof (induction rule: derives.induct)
  case (skip s)
  show ?case by (simp add: runs.skip)
next
  case (put s i a)
  show ?case unfolding lower.simps using put.hyps by (rule runs.put)
next
  case (toss s i a xs)
  show ?case unfolding lower.simps using toss.hyps by (rule runs.toss)
next
  case (send c s)
  show ?case by (simp add: runs.send)
next
  case (seq a s u t b v w)
  show ?case unfolding lower.simps by (rule runs.seq[OF seq.IH(1) seq.IH(2)])
next
  case (inspect f s u t)
  show ?case unfolding lower.simps using inspect.IH by (rule runs.inspect)
next
  case (stop g s R a)
  show ?case unfolding lower.simps using stop.hyps by (rule runs.stop)
next
  case (more g s a u t R v w)
  have rest: "runs n (Loop R g (lower a)) t v w" using more.IH(2) by simp
  show ?case unfolding lower.simps using more.hyps(1) more.IH(1) rest more.hyps(4) by (rule runs.more)
qed

lemma loop_derivation:
  assumes run: "runs n (Loop R g (lower p)) s ys t"
    and body: "\<And>s ys t. runs n (lower p) s ys t \<Longrightarrow> derives n p s ys t"
  shows "derives n (Repeat R g p) s ys t"
  using run
  by (induction "Loop R g (lower p)" s ys t rule: runs.induct) (auto intro: derives.intros body)

text \<open>Conversely, a run of the lowering reflects to the source phrase.\<close>

lemma lower_reflects: "runs n (lower p) s ys t \<Longrightarrow> derives n p s ys t"
proof (induction p arbitrary: s ys t)
  case Silent
  then show ?case by (simp only: lower.simps runs_simple derives_simple)
next
  case (Store i a)
  then show ?case by (simp only: lower.simps runs_simple derives_simple)
next
  case (Discard i)
  then show ?case by (simp only: lower.simps runs_simple derives_simple)
next
  case (Yield c)
  then show ?case by (simp only: lower.simps runs_simple derives_simple)
next
  case (Follow p q)
  from Follow.prems obtain u r v where "runs n (lower p) s u r" "runs n (lower q) r v t" "ys = u @ v"
    by (auto simp: runs_simple)
  then show ?case by (auto intro: derives.seq Follow.IH)
next
  case (Predict f)
  from Predict.prems have "runs n (lower (f (peek s))) s ys t" by (simp add: runs_simple)
  then have "derives n (f (peek s)) s ys t" by (rule Predict.IH[OF rangeI])
  then show ?case by (rule derives.inspect)
next
  case (Repeat R g p)
  have "runs n (Loop R g (lower p)) s ys t" using Repeat.prems unfolding lower.simps .
  then show ?case by (rule loop_derivation) (rule Repeat.IH, assumption)
qed

theorem lower_iff: "runs n (lower p) s ys t \<longleftrightarrow> derives n p s ys t"
  by (blast intro: lower_derivation lower_reflects)

theorem expansion_iff:
  "runs n (body (compile_grammar G)) s ys t \<longleftrightarrow> (\<exists>k\<le>n. derive (start_phrase G) s ys t k)"
  by (simp add: compile_grammar_def lower_iff derives_iff)

text \<open>The target implements the lexical production by its finite-mode
  normalization pass. The source budget theorem justifies starting the
  compiled body at its result, without running the prefix twice.\<close>

theorem compilation_iff:
  assumes ok: "well_formed G"
  defines "M \<equiv> compile_grammar G"
  shows "(\<exists>t. runs (capacity M xs) (body M) (line_store M (line_tokens xs)) ys t) \<longleftrightarrow>
    (\<exists>b. translates G xs ys b \<and> b + 2 \<le> multiplier G * (length xs + 1))"
proof -
  have room: "length xs + 1 \<le> capacity M xs"
    unfolding M_def by (rule capacity_room[OF proper_compilation[OF ok]])
  have peak: "b + 2 \<le> multiplier G * (length xs + 1) \<longleftrightarrow> b \<le> capacity M xs" for b
    using room unfolding M_def capacity_def compile_grammar_def transducer.sel by linarith
  have store: "line_store M (line_tokens xs) = inherited G xs"
    by (simp add: fun_eq_iff M_def line_store_def inherited_def compile_grammar_def)
  have run: "runs n (body M) s ys t \<longleftrightarrow> derives n (start_phrase G) s ys t" for n s t
    by (simp only: M_def expansion_iff derives_iff)
  show ?thesis by (simp only: run store peak source_budget_iff[OF ok room])
qed

section \<open>From derivations to the local transition table\<close>

lemma certified_well_formed: "certified G \<Longrightarrow> well_formed G"
  by (simp add: certified_def)

lemma certified_run:
  assumes cert: "certified G" and deriv: "generates G xs ys"
  defines "M \<equiv> compile_grammar G"
  obtains t where "runs (capacity M xs) (body M) (line_store M (line_tokens xs)) ys t"
proof -
  obtain zs b where out: "translates G xs zs b" and cap: "b + 2 \<le> multiplier G * (length xs + 1)"
    using cert unfolding certified_def by blast
  have eq: "zs = ys" using out deriv generates_unique unfolding generates_def by blast
  have "\<exists>t. runs (capacity M xs) (body M) (line_store M (line_tokens xs)) ys t"
    unfolding M_def compilation_iff[OF certified_well_formed[OF cert]]
    using out cap eq by blast
  then show thesis using that by blast
qed

lemma generated_output:
  assumes cert: "certified G" and deriv: "generates G xs ys"
  shows "computes (compile_grammar G) xs ys"
  by (rule certified_run[OF cert deriv])
    (rule compile_run[OF proper_compilation[OF certified_well_formed[OF cert]]])

text \<open>Rank checks are erased by the local table. For the converse we
  use the existence of a certified derivation and determinism of the
  machine, not an assumption that the table checks the annotations.\<close>

theorem compile_correct:
  assumes cert: "certified G"
  shows "computes (compile_grammar G) xs ys \<longleftrightarrow> generates G xs ys"
proof
  assume run: "computes (compile_grammar G) xs ys"
  obtain zs where deriv: "generates G xs zs" using cert unfolding certified_def generates_def by blast
  have "ys = zs" by (rule computes_unique[OF run generated_output[OF cert deriv]])
  then show "generates G xs ys" using deriv by simp
next
  show "generates G xs ys \<Longrightarrow> computes (compile_grammar G) xs ys" by (rule generated_output[OF cert])
qed

end
