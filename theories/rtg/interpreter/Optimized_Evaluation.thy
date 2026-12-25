theory Optimized_Evaluation
  imports Grammar_Execution
begin

section \<open>Optimized interpretation of grammar phrases\<close>

text \<open>The reference evaluator works on stores that are total functions. This
  optimized evaluator is the implementation: a store is a finite association list from
  lane names to stacks together with their cached heights, the output is
  accumulated in reverse, and every loop is a tail recursive counter loop
  whose counter is computed from the cached heights on entry. No unary fuel and
  no function update chain is built. Correctness is proved directly against
  the derivation calculus \<open>derive\<close>, for arbitrary phrases and stores.\<close>

subsection \<open>Finite stores\<close>

type_synonym ('i,'a) opt_store = "('i \<times> 'a list \<times> nat) list"

definition opt_stack :: "('i,'a) opt_store \<Rightarrow> 'i \<Rightarrow> 'a list \<times> nat" where
  "opt_stack S i = (case map_of S i of None \<Rightarrow> ([], 0) | Some e \<Rightarrow> e)"

definition opt_abs :: "('i,'a) opt_store \<Rightarrow> ('i,'a) store" where
  "opt_abs S i = fst (opt_stack S i)"

definition opt_len :: "('i,'a) opt_store \<Rightarrow> 'i \<Rightarrow> nat" where
  "opt_len S i = snd (opt_stack S i)"

definition opt_ok :: "('i,'a) opt_store \<Rightarrow> bool" where
  "opt_ok S \<longleftrightarrow> list_all (\<lambda>e. snd (snd e) = length (fst (snd e))) S"

text \<open>Successive actions often use the same pair of lanes. Move the
  most recently written lane to the front, reusing the tail beyond its old
  binding. Keep at most one new binding per lane, not per update.\<close>

primrec opt_unbind :: "'i \<Rightarrow> ('i,'a) opt_store \<Rightarrow> ('i,'a) opt_store" where
  "opt_unbind i [] = []"
| "opt_unbind i (e # S) = (if fst e = i then S else e # opt_unbind i S)"

definition opt_put :: "('i,'a) opt_store \<Rightarrow> 'i \<Rightarrow> 'a list \<Rightarrow> nat \<Rightarrow> ('i,'a) opt_store" where
  "opt_put S i l n = (i, l, n) # opt_unbind i S"

lemma opt_stack_code [code]:
  "opt_stack [] i = ([],0)"
  "opt_stack (e # S) i = (if fst e = i then snd e else opt_stack S i)"
  by (simp_all add: opt_stack_def split: prod.splits)

primrec opt_of_lanes :: "('i \<times> 'a list) list \<Rightarrow> ('i,'a) opt_store" where
  "opt_of_lanes [] = []"
| "opt_of_lanes (e # S) = (fst e, snd e, length (snd e)) # opt_of_lanes S"

lemma map_of_opt_put: "map_of (opt_put S i l n) = (map_of S)(i \<mapsto> (l, n))"
  by (induction S) (auto simp: fun_eq_iff opt_put_def split: if_splits)

lemma opt_stack_put:
  "opt_stack (opt_put S i l n) j = (if j = i then (l, n) else opt_stack S j)"
  by (simp add: opt_stack_def map_of_opt_put)

lemma opt_abs_put: "opt_abs (opt_put S i l n) = (opt_abs S)(i := l)"
  by (rule ext) (simp add: opt_abs_def opt_stack_put)

lemma opt_len_put:
  "opt_len (opt_put S i l n) j = (if j = i then n else opt_len S j)"
  by (simp add: opt_len_def opt_stack_put)

lemma opt_ok_put: "opt_ok S \<Longrightarrow> n = length l \<Longrightarrow> opt_ok (opt_put S i l n)"
  by (induction S) (auto simp: opt_ok_def opt_put_def)

lemma opt_len_eq: "opt_ok S \<Longrightarrow> opt_len S i = length (opt_abs S i)"
proof -
  assume ok: "opt_ok S"
  show ?thesis
  proof (cases "map_of S i")
    case None
    then show ?thesis by (simp add: opt_len_def opt_abs_def opt_stack_def)
  next
    case (Some e)
    then have "(i, e) \<in> set S" by (rule map_of_SomeD)
    with ok show ?thesis
      by (cases e) (auto simp: opt_ok_def list_all_iff opt_len_def opt_abs_def opt_stack_def Some)
  qed
qed

lemma opt_ok_of_lanes: "opt_ok (opt_of_lanes ls)"
  by (induction ls) (simp_all add: opt_ok_def)

lemma map_of_opt_of_lanes:
  "map_of (opt_of_lanes ls) i = map_option (\<lambda>l. (l, length l)) (map_of ls i)"
  by (induction ls) auto

lemma opt_abs_of_lanes:
  "opt_abs (opt_of_lanes ls) i = (case map_of ls i of None \<Rightarrow> [] | Some l \<Rightarrow> l)"
  by (simp add: opt_abs_def opt_stack_def map_of_opt_of_lanes split: option.splits)

subsection \<open>Running state and the evaluator\<close>

datatype ('i,'a,'out) opt_state = OptState (opt_out: "'out list") (opt_cells: "('i,'a) opt_store") (opt_peak: nat)

definition opt_decreases :: "'i loop_rank \<Rightarrow> ('i,'a) opt_store \<Rightarrow> ('i,'a) opt_store \<Rightarrow> bool" where
  "opt_decreases R S T = (case R of
      Consume i \<Rightarrow> opt_len T i < opt_len S i
    | Accumulate i \<Rightarrow> opt_len S i < opt_len T i
    | Consume2 i j \<Rightarrow> opt_len T i + opt_len T j < opt_len S i + opt_len S j)"

definition opt_budget :: "nat \<Rightarrow> 'i loop_rank \<Rightarrow> ('i,'a) opt_store \<Rightarrow> nat" where
  "opt_budget B R S = (case R of
      Consume i \<Rightarrow> Suc (opt_len S i)
    | Accumulate i \<Rightarrow> Suc (B - opt_len S i)
    | Consume2 i j \<Rightarrow> Suc (opt_len S i + opt_len S j))"

text \<open>The loop is entered with a guard that is known to hold. Each round runs
  the body, tests the guard once on the new store, checks the rank, and calls
  itself in tail position.\<close>

primrec opt_loop :: "nat \<Rightarrow> 'i loop_rank \<Rightarrow> (('i,'a) tops \<Rightarrow> bool) \<Rightarrow>
    (('i,'a,'out) opt_state \<Rightarrow> ('i,'a,'out) opt_state option) \<Rightarrow>
    ('i,'a,'out) opt_state \<Rightarrow> ('i,'a,'out) opt_state option" where
  "opt_loop 0 R g body st = None"
| "opt_loop (Suc n) R g body st = (case body st of
      None \<Rightarrow> None
    | Some st' \<Rightarrow>
        if g (peek (opt_abs (opt_cells st')))
        then (if opt_decreases R (opt_cells st) (opt_cells st') then opt_loop n R g body st' else None)
        else Some st')"

definition opt_while :: "nat \<Rightarrow> 'i loop_rank \<Rightarrow> (('i,'a) tops \<Rightarrow> bool) \<Rightarrow>
    (('i,'a,'out) opt_state \<Rightarrow> ('i,'a,'out) opt_state option) \<Rightarrow>
    ('i,'a,'out) opt_state \<Rightarrow> ('i,'a,'out) opt_state option" where
  "opt_while n R g body st =
    (if g (peek (opt_abs (opt_cells st))) then opt_loop n R g body st else Some st)"

primrec opt_run :: "nat \<Rightarrow> ('i,'a,'out) phrase \<Rightarrow>
    ('i,'a,'out) opt_state \<Rightarrow> ('i,'a,'out) opt_state option" where
  "opt_run B Silent st = Some st"
| "opt_run B (Store i a) st =
    (case opt_stack (opt_cells st) i of (l, n) \<Rightarrow>
      if n < B
      then Some (OptState (opt_out st) (opt_put (opt_cells st) i (a # l) (Suc n))
                  (max (opt_peak st) (Suc n)))
      else None)"
| "opt_run B (Discard i) st =
    (case opt_stack (opt_cells st) i of
        ([], n) \<Rightarrow> None
      | (x # l, n) \<Rightarrow> Some (OptState (opt_out st) (opt_put (opt_cells st) i l (n - 1)) (opt_peak st)))"
| "opt_run B (Yield c) st = Some (OptState (c # opt_out st) (opt_cells st) (opt_peak st))"
| "opt_run B (Follow p q) st = (case opt_run B p st of None \<Rightarrow> None | Some st' \<Rightarrow> opt_run B q st')"
| "opt_run B (Predict f) st = opt_run B (f (peek (opt_abs (opt_cells st)))) st"
| "opt_run B (Repeat R g p) st =
    opt_while (opt_budget B R (opt_cells st)) R g (opt_run B p) st"

definition optimized_evaluate :: "nat \<Rightarrow> ('i,'a,'out) phrase \<Rightarrow> ('i,'a) opt_store \<Rightarrow>
    ('out list \<times> ('i,'a) opt_store \<times> nat) option" where
  "optimized_evaluate B p S = (case opt_run B p (OptState [] S 0) of
      None \<Rightarrow> None | Some st \<Rightarrow> Some (rev (opt_out st), opt_cells st, opt_peak st))"

subsection \<open>Soundness\<close>

definition opt_step where
  "opt_step A B st st' \<longleftrightarrow> (\<exists>y b. opt_ok (opt_cells st') \<and> b \<le> B \<and>
     A (opt_abs (opt_cells st)) y (opt_abs (opt_cells st')) b \<and>
     opt_out st' = rev y @ opt_out st \<and> opt_peak st' = max (opt_peak st) b)"

lemma opt_decreases_iff:
  "opt_ok S \<Longrightarrow> opt_ok T \<Longrightarrow> opt_decreases R S T \<longleftrightarrow> decreases R (opt_abs S) (opt_abs T)"
  by (cases R) (simp_all add: opt_decreases_def opt_len_eq)

lemma opt_loop_sound:
  assumes body: "\<And>st st'. opt_ok (opt_cells st) \<Longrightarrow> body st = Some st' \<Longrightarrow> opt_step A B st st'"
  shows "opt_ok (opt_cells st) \<Longrightarrow> g (peek (opt_abs (opt_cells st))) \<Longrightarrow>
    opt_loop n R g body st = Some st'' \<Longrightarrow> opt_step (iterate_rule R g A) B st st''"
proof (induction n arbitrary: st)
  case 0
  then show ?case by simp
next
  case (Suc n)
  from Suc.prems(3) obtain st1 where b1: "body st = Some st1"
    by (cases "body st") (simp_all add: opt_loop.simps)
  from body[OF Suc.prems(1) b1] obtain y k where
    ok1: "opt_ok (opt_cells st1)" and kB: "k \<le> B" and A1: "A (opt_abs (opt_cells st)) y (opt_abs (opt_cells st1)) k"
    and o1: "opt_out st1 = rev y @ opt_out st" and p1: "opt_peak st1 = max (opt_peak st) k"
    unfolding opt_step_def by blast
  show ?case
  proof (cases "g (peek (opt_abs (opt_cells st1)))")
    case True
    with Suc.prems(3) b1 have dec: "opt_decreases R (opt_cells st) (opt_cells st1)"
      and rec: "opt_loop n R g body st1 = Some st''"
      by (auto simp: opt_loop.simps split: if_splits)
    from Suc.IH[OF ok1 True rec] obtain v l where
      ok2: "opt_ok (opt_cells st'')" and lB: "l \<le> B"
      and I2: "iterate_rule R g A (opt_abs (opt_cells st1)) v (opt_abs (opt_cells st'')) l"
      and o2: "opt_out st'' = rev v @ opt_out st1" and p2: "opt_peak st'' = max (opt_peak st1) l"
      unfolding opt_step_def by blast
    have "iterate_rule R g A (opt_abs (opt_cells st)) (y @ v) (opt_abs (opt_cells st'')) (max k l)"
      by (rule iterate_rule.step[OF Suc.prems(2) A1 I2])
        (use dec opt_decreases_iff[OF Suc.prems(1) ok1] in simp)
    then show ?thesis unfolding opt_step_def
      using ok2 kB lB o1 o2 p1 p2 by (auto simp: max.assoc intro!: exI[of _ "y @ v"] exI[of _ "max k l"])
  next
    case False
    with Suc.prems(3) b1 have st: "st'' = st1" by (simp add: opt_loop.simps)
    from False have "iterate_rule R g A (opt_abs (opt_cells st1)) [] (opt_abs (opt_cells st1)) 0"
      by (rule iterate_rule.exit)
    from iterate_rule.step[OF Suc.prems(2) A1 this] False
    have "iterate_rule R g A (opt_abs (opt_cells st)) (y @ []) (opt_abs (opt_cells st1)) (max k 0)"
      by simp
    then show ?thesis unfolding opt_step_def st
      using ok1 kB o1 p1 by (auto intro!: exI[of _ y] exI[of _ k])
  qed
qed

lemma opt_while_sound:
  assumes body: "\<And>st st'. opt_ok (opt_cells st) \<Longrightarrow> body st = Some st' \<Longrightarrow> opt_step A B st st'"
  shows "opt_ok (opt_cells st) \<Longrightarrow> opt_while n R g body st = Some st'' \<Longrightarrow>
    opt_step (iterate_rule R g A) B st st''"
proof -
  assume ok: "opt_ok (opt_cells st)" and w: "opt_while n R g body st = Some st''"
  show ?thesis
  proof (cases "g (peek (opt_abs (opt_cells st)))")
    case True
    with w have "opt_loop n R g body st = Some st''" by (simp add: opt_while_def)
    from opt_loop_sound[OF body ok True this] show ?thesis .
  next
    case False
    with w have "st'' = st" by (simp add: opt_while_def)
    with False ok show ?thesis unfolding opt_step_def
      by (auto intro!: exI[of _ "[]"] exI[of _ 0] iterate_rule.exit)
  qed
qed

theorem opt_run_sound:
  "opt_ok (opt_cells st) \<Longrightarrow> opt_run B p st = Some st' \<Longrightarrow> opt_step (derive p) B st st'"
proof (induction p arbitrary: st st')
  case Silent
  then show ?case by (auto simp: opt_step_def)
next
  case (Store i a)
  obtain l n where ln: "opt_stack (opt_cells st) i = (l, n)" by fastforce
  from Store.prems have nB: "n < B" and st': "st' = OptState (opt_out st)
      (opt_put (opt_cells st) i (a # l) (Suc n)) (max (opt_peak st) (Suc n))"
    by (auto simp: ln split: if_splits)
  from ln have n: "n = length l" and l: "l = opt_abs (opt_cells st) i"
    using opt_len_eq[OF Store.prems(1), of i] by (simp_all add: opt_len_def opt_abs_def)
  show ?case unfolding opt_step_def st' using nB Store.prems(1) n l
    by (auto simp: opt_abs_put opt_ok_put intro!: exI[of _ "Suc n"])
next
  case (Discard i)
  obtain l n where ln: "opt_stack (opt_cells st) i = (l, n)" by fastforce
  from Discard.prems obtain x l' where xl: "l = x # l'"
    and st': "st' = OptState (opt_out st) (opt_put (opt_cells st) i l' (n - 1)) (opt_peak st)"
    by (cases l) (auto simp: ln)
  from ln have n: "n = length l" and l: "l = opt_abs (opt_cells st) i"
    using opt_len_eq[OF Discard.prems(1), of i] by (simp_all add: opt_len_def opt_abs_def)
  from l xl have e: "opt_abs (opt_cells st) i = x # l'" by simp
  have n1: "n - 1 = length l'" using n xl by simp
  have t: "l' = tl (opt_abs (opt_cells st) i)" using e by simp
  have ok': "opt_ok (opt_put (opt_cells st) i l' (n - 1))"
    by (rule opt_ok_put[OF Discard.prems(1) n1])
  show ?case unfolding opt_step_def st' using ok' l xl
    by (auto simp: opt_abs_put t[symmetric])
next
  case (Yield c)
  then show ?case by (auto simp: opt_step_def)
next
  case (Follow p q)
  from Follow.prems obtain st1 where r1: "opt_run B p st = Some st1" and r2: "opt_run B q st1 = Some st'"
    by (cases "opt_run B p st") auto
  from Follow.IH(1)[OF Follow.prems(1) r1] obtain y1 b1 where
    ok1: "opt_ok (opt_cells st1)" and b1B: "b1 \<le> B" and d1: "derive p (opt_abs (opt_cells st)) y1 (opt_abs (opt_cells st1)) b1"
    and o1: "opt_out st1 = rev y1 @ opt_out st" and p1: "opt_peak st1 = max (opt_peak st) b1"
    unfolding opt_step_def by blast
  from Follow.IH(2)[OF ok1 r2] obtain y2 b2 where
    ok2: "opt_ok (opt_cells st')" and b2B: "b2 \<le> B" and d2: "derive q (opt_abs (opt_cells st1)) y2 (opt_abs (opt_cells st')) b2"
    and o2: "opt_out st' = rev y2 @ opt_out st1" and p2: "opt_peak st' = max (opt_peak st1) b2"
    unfolding opt_step_def by blast
  have "derive (p ;; q) (opt_abs (opt_cells st)) (y1 @ y2) (opt_abs (opt_cells st')) (max b1 b2)"
    using d1 d2 by (simp only: derive.simps) blast
  then show ?case unfolding opt_step_def
    using ok2 b1B b2B o1 o2 p1 p2
    by (intro exI[of _ "y1 @ y2"] exI[of _ "max b1 b2"]) (simp add: max.assoc)
next
  case (Predict f)
  from Predict.prems have "opt_run B (f (peek (opt_abs (opt_cells st)))) st = Some st'" by simp
  from Predict.IH[OF rangeI Predict.prems(1) this] show ?case
    unfolding opt_step_def by simp
next
  case (Repeat R g p)
  from Repeat.prems have w: "opt_while (opt_budget B R (opt_cells st)) R g (opt_run B p) st = Some st'" by simp
  from opt_while_sound[OF _ Repeat.prems(1) w] Repeat.IH show ?case by simp
qed

subsection \<open>Completeness\<close>

lemma iterate_len:
  assumes hyp: "\<And>s u t k i. A s u t k \<Longrightarrow> length (t i) \<le> max (length (s i)) k"
  shows "iterate_rule R g A s y t b \<Longrightarrow> length (t i) \<le> max (length (s i)) b"
proof (induction rule: iterate_rule.induct)
  case (exit s)
  then show ?case by simp
next
  case (step s u t k v w l)
  from hyp[OF step.hyps(2), of i] step.IH show ?case by (simp add: max_def; linarith)
qed

lemma derive_len_all: "derive p s y t b \<Longrightarrow> \<forall>i. length (t i) \<le> max (length (s i)) b"
proof (induction p arbitrary: s y t b)
  case Silent
  then show ?case by simp
next
  case (Store j a)
  then show ?case by (auto simp: max_def)
next
  case (Discard j)
  then show ?case by (auto simp: max_def)
next
  case (Yield c)
  then show ?case by simp
next
  case (Follow p q)
  then obtain u v r k l where d1: "derive p s u r k" and d2: "derive q r v t l" and "b = max k l" by auto
  note h1 = Follow.IH(1)[OF d1] and h2 = Follow.IH(2)[OF d2]
  show ?case
  proof
    fix i
    from h1[rule_format, of i] h2[rule_format, of i] \<open>b = max k l\<close> show "length (t i) \<le> max (length (s i)) b"
      by presburger
  qed
next
  case (Predict f)
  then show ?case by (simp add: Predict.IH[OF rangeI])
next
  case (Repeat R g p)
  have hyp: "\<And>s u t k i. derive p s u t k \<Longrightarrow> length (t i) \<le> max (length (s i)) k"
    using Repeat.IH by blast
  from Repeat.prems have it: "iterate_rule R g (derive p) s y t b" by simp
  show ?case
  proof (rule allI)
    fix i
    show "length (t i) \<le> max (length (s i)) b" by (rule iterate_len[where A="derive p" and i=i and R=R and g=g and s=s and y=y and t=t and b=b]; (fact hyp | fact it))
  qed
qed

lemma derive_len: "derive p s y t b \<Longrightarrow> length (t i) \<le> max (length (s i)) b"
  using derive_len_all by blast

definition opt_allow :: "nat \<Rightarrow> 'i loop_rank \<Rightarrow> ('i,'a) store \<Rightarrow> nat" where
  "opt_allow B R s = (case R of
      Consume i \<Rightarrow> Suc (length (s i))
    | Accumulate i \<Rightarrow> Suc (B - length (s i))
    | Consume2 i j \<Rightarrow> Suc (length (s i) + length (s j)))"

lemma opt_budget_allow: "opt_ok S \<Longrightarrow> opt_budget B R S = opt_allow B R (opt_abs S)"
  by (cases R) (simp_all add: opt_budget_def opt_allow_def opt_len_eq)

lemma opt_allow_less:
  assumes len: "\<And>i. length (t i) \<le> max (length (s i)) k" and dec: "decreases R s t" and kB: "k \<le> B"
  shows "opt_allow B R t < opt_allow B R s"
proof (cases R)
  case (Consume i)
  with dec show ?thesis by (simp add: opt_allow_def)
next
  case (Accumulate i)
  with dec have "length (s i) < length (t i)" by simp
  moreover from len[of i] have "length (t i) \<le> max (length (s i)) k" .
  ultimately have "length (t i) \<le> B" using kB by (simp add: max_def split: if_splits)
  with Accumulate dec show ?thesis by (simp add: opt_allow_def)
next
  case (Consume2 i j)
  with dec show ?thesis by (simp add: opt_allow_def)
qed

lemma opt_while_complete:
  assumes body: "\<And>st s' u k. opt_ok (opt_cells st) \<Longrightarrow> A (opt_abs (opt_cells st)) u s' k \<Longrightarrow> k \<le> B \<Longrightarrow>
      \<exists>st1. body st = Some st1 \<and> opt_ok (opt_cells st1) \<and> opt_abs (opt_cells st1) = s' \<and>
        opt_out st1 = rev u @ opt_out st \<and> opt_peak st1 = max (opt_peak st) k"
    and len: "\<And>s u t k i. A s u t k \<Longrightarrow> length (t i) \<le> max (length (s i)) k"
  shows "iterate_rule R g A s y t b \<Longrightarrow> opt_ok (opt_cells st) \<Longrightarrow> opt_abs (opt_cells st) = s \<Longrightarrow>
    b \<le> B \<Longrightarrow> (g (peek s) \<longrightarrow> opt_allow B R s \<le> n) \<Longrightarrow>
    \<exists>st'. opt_while n R g body st = Some st' \<and> opt_ok (opt_cells st') \<and> opt_abs (opt_cells st') = t \<and>
      opt_out st' = rev y @ opt_out st \<and> opt_peak st' = max (opt_peak st) b"
proof (induction arbitrary: st n rule: iterate_rule.induct)
  case (exit s)
  then show ?case by (auto simp: opt_while_def)
next
  case (step s u t k v w l)
  from step.prems(4) step.hyps(1) have "opt_allow B R s \<le> n" by simp
  then obtain m where n: "n = Suc m" by (cases n) (simp_all add: opt_allow_def split: loop_rank.splits)
  have kB: "k \<le> B" and lB: "l \<le> B" using step.prems(3) by simp_all
  from body[OF step.prems(1) _ kB] step.prems(2) step.hyps(2)
  obtain st1 where b1: "body st = Some st1" and ok1: "opt_ok (opt_cells st1)"
    and a1: "opt_abs (opt_cells st1) = t" and o1: "opt_out st1 = rev u @ opt_out st"
    and p1: "opt_peak st1 = max (opt_peak st) k" by blast
  have fuel: "g (peek t) \<longrightarrow> opt_allow B R t \<le> m"
  proof
    assume gt: "g (peek t)"
    with step.hyps(4) have dec: "decreases R s t" by simp
    have "opt_allow B R t < opt_allow B R s"
      by (rule opt_allow_less[OF _ dec kB]) (rule len[OF step.hyps(2)])
    with \<open>opt_allow B R s \<le> n\<close> n show "opt_allow B R t \<le> m" by simp
  qed
  from step.IH[OF ok1 a1 lB fuel] obtain st2 where
    w2: "opt_while m R g body st1 = Some st2" and ok2: "opt_ok (opt_cells st2)"
    and a2: "opt_abs (opt_cells st2) = w" and o2: "opt_out st2 = rev v @ opt_out st1"
    and p2: "opt_peak st2 = max (opt_peak st1) l" by blast
  have run: "opt_while n R g body st = Some st2"
  proof (cases "g (peek t)")
    case True
    with step.hyps(4) have dec: "decreases R s t" by simp
    with opt_decreases_iff[OF step.prems(1) ok1] a1 step.prems(2) have d: "opt_decreases R (opt_cells st) (opt_cells st1)"
      by simp
    from True w2 a1 have "opt_loop m R g body st1 = Some st2" by (simp add: opt_while_def)
    with True step.hyps(1) step.prems(2) a1 b1 d n show ?thesis by (simp add: opt_while_def opt_loop.simps)
  next
    case False
    with w2 a1 have "st2 = st1" by (simp add: opt_while_def)
    with False step.hyps(1) step.prems(2) a1 b1 n show ?thesis by (simp add: opt_while_def opt_loop.simps)
  qed
  show ?case using run ok2 a2 o1 o2 p1 p2 by (auto simp: max.assoc intro!: exI[of _ st2])
qed

theorem opt_run_complete:
  "derive p s y t b \<Longrightarrow> opt_ok (opt_cells st) \<Longrightarrow> opt_abs (opt_cells st) = s \<Longrightarrow> b \<le> B \<Longrightarrow>
    \<exists>st'. opt_run B p st = Some st' \<and> opt_ok (opt_cells st') \<and> opt_abs (opt_cells st') = t \<and>
      opt_out st' = rev y @ opt_out st \<and> opt_peak st' = max (opt_peak st) b"
proof (induction p arbitrary: s y t b st)
  case Silent
  then show ?case by auto
next
  case (Store i a)
  obtain l n where ln: "opt_stack (opt_cells st) i = (l, n)" by fastforce
  have a: "opt_abs (opt_cells st) i = s i" by (rule fun_cong[OF Store.prems(3)])
  have l: "l = s i" using a ln by (simp add: opt_abs_def)
  have n: "n = length l" using opt_len_eq[OF Store.prems(2), of i] ln
    by (simp add: opt_len_def opt_abs_def)
  from Store.prems(1) have y: "y = []" and t: "t = s(i := a # s i)" and b: "b = Suc (length (s i))" by simp_all
  from Store.prems(4) b n l have nB: "n < B" by simp
  have "opt_ok (opt_put (opt_cells st) i (a # l) (Suc n))"
    by (rule opt_ok_put[OF Store.prems(2)]) (simp add: n)
  then show ?case using ln nB y t b n l Store.prems(2,3)
    by (auto simp: opt_abs_put max_def)
next
  case (Discard i)
  obtain l n where ln: "opt_stack (opt_cells st) i = (l, n)" by fastforce
  have a: "opt_abs (opt_cells st) i = s i" by (rule fun_cong[OF Discard.prems(3)])
  have l: "l = s i" using a ln by (simp add: opt_abs_def)
  have n: "n = length l" using opt_len_eq[OF Discard.prems(2), of i] ln
    by (simp add: opt_len_def opt_abs_def)
  from Discard.prems(1) have y: "y = []" and ne: "s i \<noteq> []" and t: "t = s(i := tl (s i))" and b: "b = 0"
    by simp_all
  from ne l have lne: "l \<noteq> []" by simp
  then obtain x l' where xl: "l = x # l'" by (metis list.exhaust)
  have "opt_ok (opt_put (opt_cells st) i l' (n - 1))"
    by (rule opt_ok_put[OF Discard.prems(2)]) (simp add: n xl)
  then show ?case using ln y t b xl l Discard.prems(2,3)
    by (auto simp: opt_abs_put)
next
  case (Yield c)
  then show ?case by auto
next
  case (Follow p q)
  from Follow.prems(1) obtain u v r k l where d1: "derive p s u r k" and d2: "derive q r v t l"
    and y: "y = u @ v" and b: "b = max k l" by auto
  from Follow.IH(1)[OF d1 Follow.prems(2,3)] Follow.prems(4) b obtain st1 where
    r1: "opt_run B p st = Some st1" and ok1: "opt_ok (opt_cells st1)" and a1: "opt_abs (opt_cells st1) = r"
    and o1: "opt_out st1 = rev u @ opt_out st" and p1: "opt_peak st1 = max (opt_peak st) k" by auto
  from Follow.IH(2)[OF d2 ok1 a1] Follow.prems(4) b obtain st2 where
    r2: "opt_run B q st1 = Some st2" and ok2: "opt_ok (opt_cells st2)" and a2: "opt_abs (opt_cells st2) = t"
    and o2: "opt_out st2 = rev v @ opt_out st1" and p2: "opt_peak st2 = max (opt_peak st1) l" by auto
  show ?case using r1 r2 ok2 a2 o1 o2 p1 p2 y b by (auto simp: max.assoc)
next
  case (Predict f)
  from Predict.prems(1) have "derive (f (peek s)) s y t b" by simp
  from Predict.IH[OF rangeI this Predict.prems(2,3,4)] Predict.prems(3) show ?case by auto
next
  case (Repeat R g p)
  from Repeat.prems(1) have it: "iterate_rule R g (derive p) s y t b" by simp
  have bodyh: "\<And>st s' u k. opt_ok (opt_cells st) \<Longrightarrow> derive p (opt_abs (opt_cells st)) u s' k \<Longrightarrow> k \<le> B \<Longrightarrow>
      \<exists>st1. opt_run B p st = Some st1 \<and> opt_ok (opt_cells st1) \<and> opt_abs (opt_cells st1) = s' \<and>
        opt_out st1 = rev u @ opt_out st \<and> opt_peak st1 = max (opt_peak st) k"
    using Repeat.IH by blast
  have lenh: "\<And>s u t k i. derive p s u t k \<Longrightarrow> length (t i) \<le> max (length (s i)) k"
    by (rule derive_len)
  have "\<exists>st'. opt_while (opt_allow B R s) R g (opt_run B p) st = Some st' \<and>
      opt_ok (opt_cells st') \<and> opt_abs (opt_cells st') = t \<and> opt_out st' = rev y @ opt_out st \<and>
      opt_peak st' = max (opt_peak st) b"
    by (rule opt_while_complete[where A="derive p" and body="opt_run B p" and n="opt_allow B R s" and B=B and R=R and g=g and s=s and y=y and t=t and b=b and st=st];
        (fact bodyh | fact lenh | fact it | fact Repeat.prems(2) | fact Repeat.prems(3) | fact Repeat.prems(4) | simp))
  moreover have "opt_budget B R (opt_cells st) = opt_allow B R s"
    using opt_budget_allow[OF Repeat.prems(2), of B R] Repeat.prems(3) by simp
  ultimately show ?case by auto
qed

subsection \<open>Agreement with the derivation calculus\<close>

theorem optimized_evaluate_sound:
  assumes "opt_ok S" and "optimized_evaluate B p S = Some (y, T, b)"
  shows "derive p (opt_abs S) y (opt_abs T) b \<and> b \<le> B \<and> opt_ok T"
proof -
  from assms(2) obtain st where r: "opt_run B p (OptState [] S 0) = Some st"
    and eq: "y = rev (opt_out st)" "T = opt_cells st" "b = opt_peak st"
    by (auto simp: optimized_evaluate_def split: option.splits)
  from opt_run_sound[OF _ r] assms(1) obtain y' b' where
    "opt_ok (opt_cells st)" "b' \<le> B" "derive p (opt_abs S) y' (opt_abs (opt_cells st)) b'"
    "opt_out st = rev y' @ []" "opt_peak st = max 0 b'"
    unfolding opt_step_def by auto
  with eq show ?thesis by simp
qed

theorem optimized_evaluate_complete:
  assumes "opt_ok S" and "derive p (opt_abs S) y t b" and "b \<le> B"
  shows "\<exists>T. optimized_evaluate B p S = Some (y, T, b) \<and> opt_abs T = t \<and> opt_ok T"
proof -
  from opt_run_complete[OF assms(2) _ _ assms(3), of "OptState [] S 0"] assms(1) obtain st where
    "opt_run B p (OptState [] S 0) = Some st" "opt_ok (opt_cells st)" "opt_abs (opt_cells st) = t"
    "opt_out st = rev y @ []" "opt_peak st = max 0 b" by auto
  then show ?thesis by (auto simp: optimized_evaluate_def)
qed

corollary optimized_evaluate_iff:
  "opt_ok S \<Longrightarrow> (\<exists>T. optimized_evaluate B p S = Some (y, T, b)) \<longleftrightarrow>
    b \<le> B \<and> (\<exists>t. derive p (opt_abs S) y t b)"
  using optimized_evaluate_sound optimized_evaluate_complete by blast

corollary optimized_evaluate_agrees:
  assumes ok: "opt_ok S" and fit: "fits B (opt_abs S)"
  shows "optimized_evaluate B p S = Some (y, T, b) \<Longrightarrow> evaluate B p (opt_abs S) = Some (y, opt_abs T, b)"
    and "evaluate B p (opt_abs S) = Some (y, t, b) \<Longrightarrow>
      \<exists>T. optimized_evaluate B p S = Some (y, T, b) \<and> opt_abs T = t"
proof -
  assume "optimized_evaluate B p S = Some (y, T, b)"
  from optimized_evaluate_sound[OF ok this] evaluate_complete[OF _ fit]
  show "evaluate B p (opt_abs S) = Some (y, opt_abs T, b)" by blast
next
  assume "evaluate B p (opt_abs S) = Some (y, t, b)"
  from evaluate_sound[OF this] optimized_evaluate_complete[OF ok]
  show "\<exists>T. optimized_evaluate B p S = Some (y, T, b) \<and> opt_abs T = t" by blast
qed

subsection \<open>Execution of a grammar\<close>

definition optimized_run :: "('v,'i,'a,'inp,'out) grammar \<Rightarrow> 'inp list \<Rightarrow> 'out list option" where
  "optimized_run G xs = (case optimized_evaluate (multiplier G * (length xs + 1) - 2) (start_phrase G)
        (opt_of_lanes [(raw_lane G, map (raw_code G) xs)]) of
      None \<Rightarrow> None | Some (y, _, _) \<Rightarrow> Some y)"

definition optimized_execute :: "('v,'i,'a,'inp,'out) grammar \<Rightarrow> 'inp list \<Rightarrow> 'out list option" where
  "optimized_execute G xs = (if well_formed G then optimized_run G xs else None)"

lemma opt_certified_wf: "certified G \<Longrightarrow> well_formed G"
  by (simp add: certified_def)

lemma opt_abs_input:
  "opt_abs (opt_of_lanes [(raw_lane G, map (raw_code G) xs)]) = input_attributes G xs"
  by (rule ext) (subst opt_abs_of_lanes, simp add: input_attributes_def)

lemma optimized_run_generates:
  assumes cert: "certified G"
  shows "optimized_run G xs = Some ys \<longleftrightarrow> generates G xs ys"
proof
  note wf = opt_certified_wf[OF cert]
  have ok: "opt_ok (opt_of_lanes [(raw_lane G, map (raw_code G) xs)])" by (rule opt_ok_of_lanes)
  assume "optimized_run G xs = Some ys"
  then obtain T b where ev: "optimized_evaluate (multiplier G * (length xs + 1) - 2) (start_phrase G)
      (opt_of_lanes [(raw_lane G, map (raw_code G) xs)]) = Some (ys, T, b)"
    by (auto simp: optimized_run_def split: option.splits)
  from optimized_evaluate_sound[OF ok ev, unfolded opt_abs_input]
  have "derive (start_phrase G) (input_attributes G xs) ys (opt_abs T) b" by simp
  then have "meaning G (input_attributes G xs) ys (opt_abs T) b" by (simp add: start_expansion)
  then have "translates G xs ys (max (length xs) b)" using wf unfolding translates_def by blast
  then show "generates G xs ys" unfolding generates_def by blast
next
  note wf = opt_certified_wf[OF cert]
  have ok: "opt_ok (opt_of_lanes [(raw_lane G, map (raw_code G) xs)])" by (rule opt_ok_of_lanes)
  assume "generates G xs ys"
  then obtain b0 where tr: "translates G xs ys b0" unfolding generates_def by blast
  from cert obtain zs c where tz: "translates G xs zs c" and cb: "c + 2 \<le> multiplier G * (length xs + 1)"
    unfolding certified_def by blast
  from translates_unique[OF tr tz] have "ys = zs" "b0 = c" by simp_all
  from tr obtain t k where m: "meaning G (input_attributes G xs) ys t k" and b0: "b0 = max (length xs) k"
    unfolding translates_def by blast
  have kB: "k \<le> multiplier G * (length xs + 1) - 2" using cb \<open>b0 = c\<close> b0 by simp
  from m have "derive (start_phrase G) (opt_abs (opt_of_lanes [(raw_lane G, map (raw_code G) xs)])) ys t k"
    by (subst opt_abs_input) (simp add: start_expansion)
  from optimized_evaluate_complete[OF ok this kB]
  show "optimized_run G xs = Some ys" by (auto simp: optimized_run_def)
qed

theorem optimized_run_total:
  assumes "certified G" shows "\<exists>ys. optimized_run G xs = Some ys"
proof -
  from assms obtain ys b where "translates G xs ys b" unfolding certified_def by blast
  then have "generates G xs ys" unfolding generates_def by blast
  then show ?thesis using optimized_run_generates[OF assms] by blast
qed

theorem optimized_execute_correct:
  assumes cert: "certified G"
  shows "optimized_execute G xs = execute G xs"
proof -
  from execute_total[OF cert] obtain ys where e: "execute G xs = Some ys" by blast
  from execute_correct[OF cert] e have "generates G xs ys" by blast
  then have "optimized_run G xs = Some ys" using optimized_run_generates[OF cert] by blast
  with e opt_certified_wf[OF cert] show ?thesis by (simp add: optimized_execute_def)
qed

end
