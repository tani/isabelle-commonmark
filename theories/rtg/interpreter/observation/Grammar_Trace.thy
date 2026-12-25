theory Grammar_Trace
  imports RTG.Optimized_Evaluation
begin

section \<open>Observing a run stage by stage\<close>

text \<open>A trace records the stores met while a grammar runs. It adds no rule
  to the grammar. A pipeline is a list of stages whose phrases are the
  expansions of the nonterminals entered in order; a stage may be a
  repetition that is unrolled so that every round is observed. An
  observation is taken by a view of the store, for example selected lanes,
  and carries the output written by the stage or round. Observations are
  the intermediate attributes of the unique derivation and are used by no
  later step of the run.\<close>

datatype ('v,'r,'out) visit = Visit (visit_rule: 'v) (visit_from: 'r) (visit_to: 'r) (visit_out: "'out list")

datatype ('v,'i,'a,'out) stage =
    Whole 'v "('i,'a,'out) phrase"
  | Unrolled 'v "'i loop_rank" "('i,'a) tops \<Rightarrow> bool" "('i,'a,'out) phrase"

primrec stage_phrase :: "('v,'i,'a,'out) stage \<Rightarrow> ('i,'a,'out) phrase" where
  "stage_phrase (Whole x p) = p"
| "stage_phrase (Unrolled x R g p) = Repeat R g p"

primrec pipeline :: "('v,'i,'a,'out) stage list \<Rightarrow> ('i,'a,'out) phrase" where
  "pipeline [] = Silent"
| "pipeline (s # ss) = (stage_phrase s ;; pipeline ss)"

section \<open>The observed derivation\<close>

text \<open>A round of a repetition observes the store before it, the store after
  it and its output. The last test, which stops the repetition, is no round.\<close>

inductive rounds_rel ::
  "'v \<Rightarrow> 'i loop_rank \<Rightarrow> (('i,'a) tops \<Rightarrow> bool) \<Rightarrow> ('i,'a,'out) translation \<Rightarrow>
    (('i,'a) store \<Rightarrow> 'r) \<Rightarrow> ('i,'a) store \<Rightarrow> 'out list \<Rightarrow> ('i,'a) store \<Rightarrow> nat \<Rightarrow>
    ('v,'r,'out) visit list \<Rightarrow> bool"
  for x R g A wa where
    exit: "\<not> g (peek s) \<Longrightarrow> rounds_rel x R g A wa s [] s 0 []"
  | step: "g (peek s) \<Longrightarrow> A s u t k \<Longrightarrow> rounds_rel x R g A wa t v w l vs \<Longrightarrow>
      (g (peek t) \<Longrightarrow> decreases R s t) \<Longrightarrow>
      rounds_rel x R g A wa s (u @ v) w (max k l) (Visit x (wa s) (wa t) u # vs)"

inductive pipeline_rel ::
  "(('i,'a) store \<Rightarrow> 'r) \<Rightarrow> ('v,'i,'a,'out) stage list \<Rightarrow> ('i,'a) store \<Rightarrow> 'out list \<Rightarrow>
    ('i,'a) store \<Rightarrow> nat \<Rightarrow> ('v,'r,'out) visit list \<Rightarrow> bool" for wa where
    nil: "pipeline_rel wa [] s [] s 0 []"
  | whole: "derive p s u r k \<Longrightarrow> pipeline_rel wa ss r v t l vs \<Longrightarrow>
      pipeline_rel wa (Whole x p # ss) s (u @ v) t (max k l) (Visit x (wa s) (wa r) u # vs)"
  | unrolled: "rounds_rel x R g (derive p) wa s u r k vs0 \<Longrightarrow> pipeline_rel wa ss r v t l vs \<Longrightarrow>
      pipeline_rel wa (Unrolled x R g p # ss) s (u @ v) t (max k l) (vs0 @ vs)"

lemma rounds_rel_iterate:
  "rounds_rel x R g A wa s y t b vs \<Longrightarrow> iterate_rule R g A s y t b"
  by (induction rule: rounds_rel.induct) (auto intro: iterate_rule.intros)

lemma iterate_rounds_rel:
  "iterate_rule R g A s y t b \<Longrightarrow> \<exists>vs. rounds_rel x R g A wa s y t b vs"
proof (induction rule: iterate_rule.induct)
  case (exit s)
  then show ?case by (auto intro: rounds_rel.exit)
next
  case (step s u t k v w l)
  then show ?case by (auto intro: rounds_rel.step)
qed

lemma rounds_rel_exit_inv:
  "rounds_rel x R g A wa s y' t' b' vs' \<Longrightarrow> \<not> g (peek s) \<Longrightarrow> y' = [] \<and> t' = s \<and> b' = 0 \<and> vs' = []"
  by (auto elim: rounds_rel.cases)

lemma rounds_rel_step_inv:
  assumes "rounds_rel x R g A wa s y' t' b' vs'" "g (peek s)"
  shows "\<exists>u t1 k v l vs1. A s u t1 k \<and> rounds_rel x R g A wa t1 v t' l vs1 \<and> y' = u @ v \<and>
      b' = max k l \<and> vs' = Visit x (wa s) (wa t1) u # vs1"
  using assms by (cases rule: rounds_rel.cases) blast+

lemma rounds_rel_unique:
  assumes A: "deterministic A"
  shows "rounds_rel x R g A wa s y t b vs \<Longrightarrow> rounds_rel x R g A wa s y' t' b' vs' \<Longrightarrow>
    y = y' \<and> t = t' \<and> b = b' \<and> vs = vs'"
proof (induction arbitrary: y' t' b' vs' rule: rounds_rel.induct)
  case (exit s)
  from rounds_rel_exit_inv[OF exit.prems exit.hyps] show ?case by simp
next
  case (step s u t k v w l vs)
  from rounds_rel_step_inv[OF step.prems step.hyps(1)] obtain u' t1 k' v' l' vs1 where
      d: "A s u' t1 k'" and r: "rounds_rel x R g A wa t1 v' t' l' vs1"
    and o: "y' = u' @ v'" "b' = max k' l'" "vs' = Visit x (wa s) (wa t1) u' # vs1" by blast
  from A step.hyps(2) d have eq: "u = u'" "t = t1" "k = k'" unfolding deterministic_def by blast+
  from step.IH[of v' t' l' vs1] r eq o show ?case by simp
qed

lemma pipeline_rel_nil_inv:
  "pipeline_rel wa [] s y t b vs \<Longrightarrow> y = [] \<and> t = s \<and> b = 0 \<and> vs = []"
  by (auto elim: pipeline_rel.cases)

lemma pipeline_rel_whole_inv:
  assumes "pipeline_rel wa (Whole x p # ss) s y t b vs"
  shows "\<exists>u r k v l vs1. derive p s u r k \<and> pipeline_rel wa ss r v t l vs1 \<and> y = u @ v \<and>
      b = max k l \<and> vs = Visit x (wa s) (wa r) u # vs1"
  using assms by (cases rule: pipeline_rel.cases) (blast+)

lemma pipeline_rel_unrolled_inv:
  assumes "pipeline_rel wa (Unrolled x R g p # ss) s y t b vs"
  shows "\<exists>u r k vs0 v l vs1. rounds_rel x R g (derive p) wa s u r k vs0 \<and> pipeline_rel wa ss r v t l vs1 \<and>
      y = u @ v \<and> b = max k l \<and> vs = vs0 @ vs1"
  using assms by (cases rule: pipeline_rel.cases) (blast+)

theorem pipeline_rel_derive:
  "pipeline_rel wa ss s y t b vs \<Longrightarrow> derive (pipeline ss) s y t b"
proof (induction rule: pipeline_rel.induct)
  case (nil s)
  then show ?case by simp
next
  case (whole p s u r k ss v t l vs x)
  then show ?case by (simp only: pipeline.simps stage_phrase.simps derive.simps) blast
next
  case (unrolled x R g p s u r k vs0 ss v t l vs)
  from rounds_rel_iterate[OF unrolled.hyps(1)] unrolled.IH show ?case
    by (simp only: pipeline.simps stage_phrase.simps derive.simps) blast
qed

theorem derive_pipeline_rel:
  "derive (pipeline ss) s y t b \<Longrightarrow> \<exists>vs. pipeline_rel wa ss s y t b vs"
proof (induction ss arbitrary: s y t b)
  case Nil
  then show ?case by (auto intro: pipeline_rel.nil)
next
  case (Cons st ss)
  from Cons.prems obtain u v r k l where first: "derive (stage_phrase st) s u r k"
    and rest: "derive (pipeline ss) r v t l" and out: "y = u @ v" "b = max k l"
    by (simp only: pipeline.simps derive.simps) blast
  from Cons.IH[OF rest] obtain vs where tail: "pipeline_rel wa ss r v t l vs" by blast
  show ?case
  proof (cases st)
    case (Whole x p)
    with first have "derive p s u r k" by simp
    from pipeline_rel.whole[OF this tail, of x] show ?thesis using out Whole by blast
  next
    case (Unrolled x R g p)
    with first have "iterate_rule R g (derive p) s u r k" by simp
    from iterate_rounds_rel[OF this, of x wa] obtain vs0 where "rounds_rel x R g (derive p) wa s u r k vs0"
      by blast
    from pipeline_rel.unrolled[OF this tail] show ?thesis using out Unrolled by blast
  qed
qed

theorem pipeline_rel_unique:
  "pipeline_rel wa ss s y t b vs \<Longrightarrow> pipeline_rel wa ss s y' t' b' vs' \<Longrightarrow>
    y = y' \<and> t = t' \<and> b = b' \<and> vs = vs'"
proof (induction arbitrary: y' t' b' vs' rule: pipeline_rel.induct)
  case (nil s)
  from pipeline_rel_nil_inv[OF nil.prems] show ?case by simp
next
  case (whole p s u r k ss v t l vs x)
  from pipeline_rel_whole_inv[OF whole.prems] obtain u' r' k' v' l' vs1 where
      d: "derive p s u' r' k'" and r: "pipeline_rel wa ss r' v' t' l' vs1"
    and o: "y' = u' @ v'" "b' = max k' l'" "vs' = Visit x (wa s) (wa r') u' # vs1" by blast
  from derive_deterministic[of p] whole.hyps(1) d have eq: "u = u'" "r = r'" "k = k'"
    unfolding deterministic_def by blast+
  from whole.IH[of v' t' l' vs1] r eq o show ?case by simp
next
  case (unrolled x R g p s u r k vs0 ss v t l vs)
  from pipeline_rel_unrolled_inv[OF unrolled.prems] obtain u' r' k' vs0' v' l' vs1 where
      d: "rounds_rel x R g (derive p) wa s u' r' k' vs0'" and r: "pipeline_rel wa ss r' v' t' l' vs1"
    and o: "y' = u' @ v'" "b' = max k' l'" "vs' = vs0' @ vs1" by blast
  from rounds_rel_unique[OF derive_deterministic unrolled.hyps(1) d]
  have eq: "u = u'" "r = r'" "k = k'" "vs0 = vs0'" by blast+
  from unrolled.IH[of v' t' l' vs1] r eq o show ?case by simp
qed

section \<open>Running the pipeline on the finite store\<close>

text \<open>Unrolled stages are executed with the evaluator's fuel \<open>2*B+1\<close> and its
  rank test, accumulating the visits and the output in reverse so that the
  loop is tail recursive. Every other stage is one call of the optimized
  evaluator.\<close>

primrec trace_rounds ::
  "nat \<Rightarrow> 'v \<Rightarrow> 'i loop_rank \<Rightarrow> (('i,'a) tops \<Rightarrow> bool) \<Rightarrow> ('i,'a,'out) phrase \<Rightarrow>
    (('i,'a) opt_store \<Rightarrow> 'r) \<Rightarrow> nat \<Rightarrow> ('i,'a) opt_store \<Rightarrow> 'out list \<Rightarrow> nat \<Rightarrow>
    ('v,'r,'out) visit list \<Rightarrow>
    ('out list \<times> ('i,'a) opt_store \<times> nat \<times> ('v,'r,'out) visit list) option" where
  "trace_rounds B x R g p w 0 S ys bk vs =
    (if g (peek (opt_abs S)) then None else Some (rev ys, S, bk, rev vs))"
| "trace_rounds B x R g p w (Suc n) S ys bk vs =
    (if g (peek (opt_abs S)) then
       (case optimized_evaluate B p S of
          None \<Rightarrow> None
        | Some (u, T, k) \<Rightarrow>
            if g (peek (opt_abs T)) \<and> \<not> opt_decreases R S T then None
            else trace_rounds B x R g p w n T (rev u @ ys) (max k bk) (Visit x (w S) (w T) u # vs))
     else Some (rev ys, S, bk, rev vs))"

primrec trace_pipeline ::
  "nat \<Rightarrow> (('i,'a) opt_store \<Rightarrow> 'r) \<Rightarrow> ('v,'i,'a,'out) stage list \<Rightarrow> ('i,'a) opt_store \<Rightarrow>
    ('out list \<times> ('i,'a) opt_store \<times> nat \<times> ('v,'r,'out) visit list) option" where
  "trace_pipeline B w [] S = Some ([], S, 0, [])"
| "trace_pipeline B w (st # ss) S =
    (case st of
       Whole x p \<Rightarrow>
         (case optimized_evaluate B p S of
            None \<Rightarrow> None
          | Some (u, T, k) \<Rightarrow>
              (case trace_pipeline B w ss T of
                 None \<Rightarrow> None
               | Some (v, U, l, vs) \<Rightarrow> Some (u @ v, U, max k l, Visit x (w S) (w T) u # vs)))
     | Unrolled x R g p \<Rightarrow>
         (case trace_rounds B x R g p w (2 * B + 1) S [] 0 [] of
            None \<Rightarrow> None
          | Some (u, T, k, vs0) \<Rightarrow>
              (case trace_pipeline B w ss T of
                 None \<Rightarrow> None
               | Some (v, U, l, vs) \<Rightarrow> Some (u @ v, U, max k l, vs0 @ vs))))"

section \<open>Agreement of the executable trace with the derivation\<close>

locale observer =
  fixes wa :: "('i,'a) store \<Rightarrow> 'r" and w :: "('i,'a) opt_store \<Rightarrow> 'r"
  assumes view: "opt_ok S \<Longrightarrow> w S = wa (opt_abs S)"
begin

lemma trace_rounds_sound:
  assumes S: "opt_ok S" and bk: "bk \<le> B"
    and run: "trace_rounds B x R g p w n S ys bk vs = Some (y, T, b, vs')"
  shows "\<exists>y0 b0 vs0. rounds_rel x R g (derive p) wa (opt_abs S) y0 (opt_abs T) b0 vs0 \<and>
    y = rev ys @ y0 \<and> b = max bk b0 \<and> vs' = rev vs @ vs0 \<and> b0 \<le> B \<and> opt_ok T"
  using S bk run
proof (induction n arbitrary: S ys bk vs y T b vs')
  case 0
  then have "\<not> g (peek (opt_abs S))" "y = rev ys" "T = S" "b = bk" "vs' = rev vs"
    by (auto split: if_splits)
  with 0 show ?case by (auto intro: rounds_rel.exit)
next
  case (Suc n)
  show ?case
  proof (cases "g (peek (opt_abs S))")
    case False
    with Suc.prems have "y = rev ys" "T = S" "b = bk" "vs' = rev vs" by simp_all
    with False Suc.prems show ?thesis by (auto intro: rounds_rel.exit)
  next
    case True
    from Suc.prems(3) True obtain u U k where ev: "optimized_evaluate B p S = Some (u, U, k)"
      by (cases "optimized_evaluate B p S") auto
    from optimized_evaluate_sound[OF Suc.prems(1) ev]
    have der: "derive p (opt_abs S) u (opt_abs U) k" and k: "k \<le> B" and U: "opt_ok U" by simp_all
    from Suc.prems(3) True ev
    have dec: "g (peek (opt_abs U)) \<Longrightarrow> opt_decreases R S U"
      and rec: "trace_rounds B x R g p w n U (rev u @ ys) (max k bk) (Visit x (w S) (w U) u # vs) =
         Some (y, T, b, vs')"
      by (auto split: if_splits)
    from Suc.IH[OF U _ rec] Suc.prems(2) k
    obtain y0 b0 vs0 where tail: "rounds_rel x R g (derive p) wa (opt_abs U) y0 (opt_abs T) b0 vs0"
      and o: "y = rev (rev u @ ys) @ y0" "b = max (max k bk) b0"
      "vs' = rev (Visit x (w S) (w U) u # vs) @ vs0" "b0 \<le> B" "opt_ok T" by auto
    have "g (peek (opt_abs U)) \<Longrightarrow> decreases R (opt_abs S) (opt_abs U)"
      using dec opt_decreases_iff[OF Suc.prems(1) U] by simp
    from rounds_rel.step[OF True der tail this]
    have "rounds_rel x R g (derive p) wa (opt_abs S) (u @ y0) (opt_abs T) (max k b0)
      (Visit x (wa (opt_abs S)) (wa (opt_abs U)) u # vs0)" .
    then show ?thesis using o view[OF Suc.prems(1)] view[OF U] k
      by (auto simp: max.assoc max.left_commute)
  qed
qed

lemma trace_rounds_complete:
  assumes run: "rounds_rel x R g (derive p) wa s y t b vs"
  shows "opt_abs S = s \<Longrightarrow> opt_ok S \<Longrightarrow> fits B s \<Longrightarrow> b \<le> B \<Longrightarrow> bk \<le> B \<Longrightarrow>
    (g (peek s) \<Longrightarrow> rank_value B R s < n) \<Longrightarrow>
    \<exists>T. trace_rounds B x R g p w n S ys bk vacc =
          Some (rev ys @ y, T, max bk b, rev vacc @ vs) \<and> opt_abs T = t \<and> opt_ok T"
  using run
proof (induction arbitrary: S n ys bk vacc rule: rounds_rel.induct)
  case (exit s)
  from exit.prems show ?case by (cases n) (auto simp: exit.hyps)
next
  case (step s u t k v w' l vs1)
  from step.prems(6) step.hyps(1) have lt: "rank_value B R s < n" by blast
  then obtain m where n: "n = Suc m" by (cases n) auto
  from step.prems(4) have k: "k \<le> B" and l: "l \<le> B" by simp_all
  have d: "derive p (opt_abs S) u t k" using step.hyps(2) step.prems(1) by simp
  from optimized_evaluate_complete[OF step.prems(2) d k]
  obtain U where ev: "optimized_evaluate B p S = Some (u, U, k)" and U: "opt_abs U = t"
    and Uok: "opt_ok U" by blast
  from derive_fits[OF step.hyps(2) step.prems(3) k] have fit: "fits B t" .
  have dec: "\<not> (g (peek (opt_abs U)) \<and> \<not> opt_decreases R S U)"
    using step.hyps(4) opt_decreases_iff[OF step.prems(2) Uok] step.prems(1) U by auto
  have rank: "g (peek t) \<Longrightarrow> rank_value B R t < m"
  proof -
    assume gt: "g (peek t)"
    from rank_value_drop[OF fit step.hyps(4)[OF gt]] lt n show "rank_value B R t < m" by simp
  qed
  have bk': "max k bk \<le> B" using k step.prems(5) by simp
  from step.IH[where S=U and n=m and ys="rev u @ ys" and bk="max k bk"
      and vacc="Visit x (w S) (w U) u # vacc", OF U Uok fit l bk' rank]
  obtain T where rec: "trace_rounds B x R g p w m U (rev u @ ys) (max k bk) (Visit x (w S) (w U) u # vacc) =
        Some (rev (rev u @ ys) @ v, T, max (max k bk) l, rev (Visit x (w S) (w U) u # vacc) @ vs1)"
      and T: "opt_abs T = w'" "opt_ok T" by blast
  have vS: "w S = wa s" and vU: "w U = wa t" using view step.prems(1,2) Uok U by simp_all
  have gS: "g (peek (opt_abs S))" using step.hyps(1) step.prems(1) by simp
  show ?case using gS ev dec rec T n vS vU
    by (auto simp: n max.assoc max.left_commute)
qed

lemma trace_pipeline_sound:
  assumes "opt_ok S" and "trace_pipeline B w ss S = Some (y, T, b, vs)"
  shows "pipeline_rel wa ss (opt_abs S) y (opt_abs T) b vs \<and> b \<le> B \<and> opt_ok T"
  using assms
proof (induction ss arbitrary: S y T b vs)
  case Nil
  then show ?case by (auto intro: pipeline_rel.nil)
next
  case (Cons st ss)
  show ?case
  proof (cases st)
    case (Whole x p)
    from Cons.prems(2) Whole obtain u U k where ev: "optimized_evaluate B p S = Some (u, U, k)"
      by (auto split: option.splits)
    from optimized_evaluate_sound[OF Cons.prems(1) ev]
    have der: "derive p (opt_abs S) u (opt_abs U) k" and k: "k \<le> B" and Uok: "opt_ok U" by simp_all
    from Cons.prems(2) Whole ev obtain v V l vs1 where
        rec: "trace_pipeline B w ss U = Some (v, V, l, vs1)"
      and o: "y = u @ v" "T = V" "b = max k l" "vs = Visit x (w S) (w U) u # vs1"
      by (auto split: option.splits)
    from Cons.IH[OF Uok rec] have tail: "pipeline_rel wa ss (opt_abs U) v (opt_abs V) l vs1"
      and l: "l \<le> B" and V: "opt_ok V" by simp_all
    from pipeline_rel.whole[OF der tail, of x] view[OF Cons.prems(1)] view[OF Uok] show ?thesis
      using o k l V Whole by auto
  next
    case (Unrolled x R g p)
    from Cons.prems(2) Unrolled obtain u U k vs0 where
        ev: "trace_rounds B x R g p w (2 * B + 1) S [] 0 [] = Some (u, U, k, vs0)"
      by (auto split: option.splits)
    from trace_rounds_sound[OF Cons.prems(1) _ ev] obtain y0 b0 vs00 where
        rr: "rounds_rel x R g (derive p) wa (opt_abs S) y0 (opt_abs U) b0 vs00"
      and o1: "u = y0" "k = b0" "vs0 = vs00" and b0: "b0 \<le> B" and Uok: "opt_ok U" by auto
    from Cons.prems(2) Unrolled ev obtain v V l vs1 where
        rec: "trace_pipeline B w ss U = Some (v, V, l, vs1)"
      and o: "y = u @ v" "T = V" "b = max k l" "vs = vs0 @ vs1"
      by (auto split: option.splits)
    from Cons.IH[OF Uok rec] have tail: "pipeline_rel wa ss (opt_abs U) v (opt_abs V) l vs1"
      and l: "l \<le> B" and V: "opt_ok V" by simp_all
    from pipeline_rel.unrolled[OF rr tail] show ?thesis using o o1 b0 l V Unrolled by auto
  qed
qed

lemma trace_pipeline_complete:
  assumes "pipeline_rel wa ss s y t b vs"
  shows "opt_abs S = s \<Longrightarrow> opt_ok S \<Longrightarrow> fits B s \<Longrightarrow> b \<le> B \<Longrightarrow>
    \<exists>T. trace_pipeline B w ss S = Some (y, T, b, vs) \<and> opt_abs T = t \<and> opt_ok T"
  using assms
proof (induction arbitrary: S rule: pipeline_rel.induct)
  case (nil s)
  then show ?case by simp
next
  case (whole p s u r k ss v t l vs x)
  from whole.prems(4) have k: "k \<le> B" and l: "l \<le> B" by simp_all
  have d: "derive p (opt_abs S) u r k" using whole.hyps(1) whole.prems(1) by simp
  from optimized_evaluate_complete[OF whole.prems(2) d k]
  obtain U where ev: "optimized_evaluate B p S = Some (u, U, k)" and U: "opt_abs U = r"
    and Uok: "opt_ok U" by blast
  from derive_fits[OF whole.hyps(1) whole.prems(3) k] have fit: "fits B r" .
  from whole.IH[OF U Uok fit l] obtain T where rec: "trace_pipeline B w ss U = Some (v, T, l, vs)"
    and "opt_abs T = t" "opt_ok T" by blast
  with ev rec view[OF whole.prems(2)] view[OF Uok] U whole.prems(1) show ?case by auto
next
  case (unrolled x R g p s u r k vs0 ss v t l vs)
  from unrolled.prems(4) have k: "k \<le> B" and l: "l \<le> B" by simp_all
  have rank: "g (peek s) \<Longrightarrow> rank_value B R s < 2 * B + 1"
    using rank_value_bound[OF unrolled.prems(3), of R] by simp
  from trace_rounds_complete[where ys="[]" and bk=0 and vacc="[]", OF unrolled.hyps(1)
      unrolled.prems(1,2,3) k zero_le rank]
  obtain U where ev: "trace_rounds B x R g p w (2 * B + 1) S [] 0 [] = Some (u, U, max 0 k, vs0)"
    and U: "opt_abs U = r" and Uok: "opt_ok U" by auto
  from rounds_rel_iterate[OF unrolled.hyps(1)] have it: "iterate_rule R g (derive p) s u r k" .
  have "derive (Repeat R g p) s u r k" using it by simp
  from derive_fits[OF this unrolled.prems(3) k] have fit: "fits B r" .
  from unrolled.IH[OF U Uok fit l] obtain T where rec: "trace_pipeline B w ss U = Some (v, T, l, vs)"
    and "opt_abs T = t" "opt_ok T" by blast
  with ev rec U unrolled.prems(1) show ?case by auto
qed

end

section \<open>Tracing a grammar\<close>

text \<open>The stages of a grammar are justified by an equation between its
  start phrase and the pipeline. Soundness is unconditional. Completeness
  uses the certificate, which supplies the cap that the run needs, exactly
  as in @{const execute}.\<close>

definition trace_start :: "('v,'i,'a,'inp,'out) grammar \<Rightarrow> 'inp list \<Rightarrow> ('i,'a) opt_store" where
  "trace_start G xs = opt_of_lanes [(raw_lane G, map (raw_code G) xs)]"

definition trace_cap :: "('v,'i,'a,'inp,'out) grammar \<Rightarrow> 'inp list \<Rightarrow> nat" where
  "trace_cap G xs = multiplier G * (length xs + 1) - 2"

definition staged :: "('v,'i,'a,'inp,'out) grammar \<Rightarrow> ('v,'i,'a,'out) stage list \<Rightarrow> bool" where
  "staged G ss \<longleftrightarrow> (\<forall>s y t b. derive (start_phrase G) s y t b = derive (pipeline ss) s y t b)"

definition trace_run ::
  "(('i,'a) opt_store \<Rightarrow> 'r) \<Rightarrow> ('v,'i,'a,'o) stage list \<Rightarrow>
    ('v,'i,'a,'inp,'out) grammar \<Rightarrow> 'inp list \<Rightarrow> ('o list \<times> ('v,'r,'o) visit list) option" where
  "trace_run w ss G xs =
    (case trace_pipeline (trace_cap G xs) w ss (trace_start G xs) of
       Some (y, _, _, vs) \<Rightarrow> Some (y, vs) | None \<Rightarrow> None)"

definition trace_with ::
  "(('i,'a) opt_store \<Rightarrow> 'r) \<Rightarrow> ('v,'i,'a,'o) stage list \<Rightarrow>
    ('v,'i,'a,'inp,'out) grammar \<Rightarrow> 'inp list \<Rightarrow> ('o list \<times> ('v,'r,'o) visit list) option" where
  "trace_with w ss G xs = (if well_formed G then trace_run w ss G xs else None)"

abbreviation trace_grammar where "trace_grammar \<equiv> trace_with"

lemma trace_start_abs: "opt_abs (trace_start G xs) = input_attributes G xs"
  unfolding trace_start_def by (rule opt_abs_input)

lemma trace_start_ok: "opt_ok (trace_start G xs)"
  unfolding trace_start_def by (rule opt_ok_of_lanes)

lemma certified_cap:
  assumes cert: "certified G" and d: "derive (start_phrase G) (input_attributes G xs) ys t b"
  shows "b \<le> trace_cap G xs" and "fits (trace_cap G xs) (input_attributes G xs)"
proof -
  note ok = cert[unfolded certified_def, THEN conjunct1]
  from d have "meaning G (input_attributes G xs) ys t b" by (simp add: start_expansion)
  with ok have tr: "translates G xs ys (max (length xs) b)" unfolding translates_def by blast
  from cert[unfolded certified_def] obtain zs c where
      tr': "translates G xs zs c" and cap: "c + 2 \<le> multiplier G * (length xs + 1)" by blast
  from translates_unique[OF tr tr'] have eq: "max (length xs) b = c" by simp
  have bB: "max (length xs) b \<le> trace_cap G xs" using cap eq by (simp add: trace_cap_def)
  show "b \<le> trace_cap G xs" using bB by simp
  show "fits (trace_cap G xs) (input_attributes G xs)"
    using bB by (auto simp: fits_def input_attributes_def)
qed

context observer
begin

theorem trace_run_sound:
  assumes run: "trace_run w ss G xs = Some (ys, vs)"
  shows "\<exists>t b. pipeline_rel wa ss (input_attributes G xs) ys t b vs"
proof -
  from run obtain T b where
      p: "trace_pipeline (trace_cap G xs) w ss (trace_start G xs) = Some (ys, T, b, vs)"
    unfolding trace_run_def by (auto split: option.splits prod.splits)
  from trace_pipeline_sound[OF trace_start_ok p]
  show "\<exists>t b. pipeline_rel wa ss (input_attributes G xs) ys t b vs"
    by (auto simp: trace_start_abs)
qed

theorem trace_run_complete:
  assumes cert: "certified G"
    and d: "derive (start_phrase G) (input_attributes G xs) ys0 t0 b"
    and rel: "pipeline_rel wa ss (input_attributes G xs) ys t b vs"
  shows "trace_run w ss G xs = Some (ys, vs)"
proof -
  note cap = certified_cap[OF cert d]
  from trace_pipeline_complete[OF rel trace_start_abs trace_start_ok cap(2) cap(1)]
  obtain T where "trace_pipeline (trace_cap G xs) w ss (trace_start G xs) = Some (ys, T, b, vs)" by blast
  then show ?thesis unfolding trace_run_def by simp
qed

theorem trace_grammar_sound:
  assumes ok: "well_formed G" and st: "staged G ss" and run: "trace_run w ss G xs = Some (ys, vs)"
  shows "\<exists>t b. pipeline_rel wa ss (input_attributes G xs) ys t b vs \<and> generates G xs ys"
proof -
  from trace_run_sound[OF run] obtain t b where rel: "pipeline_rel wa ss (input_attributes G xs) ys t b vs"
    by blast
  from pipeline_rel_derive[OF rel] st have "derive (start_phrase G) (input_attributes G xs) ys t b"
    unfolding staged_def by simp
  then have "meaning G (input_attributes G xs) ys t b" by (simp add: start_expansion)
  then have "translates G xs ys (max (length xs) b)" unfolding translates_def using ok by blast
  with rel show ?thesis unfolding generates_def by blast
qed

theorem trace_grammar_complete:
  assumes cert: "certified G" and st: "staged G ss"
    and rel: "pipeline_rel wa ss (input_attributes G xs) ys t b vs"
  shows "trace_run w ss G xs = Some (ys, vs)"
proof -
  from pipeline_rel_derive[OF rel] st have "derive (start_phrase G) (input_attributes G xs) ys t b"
    unfolding staged_def by simp
  from trace_run_complete[OF cert this rel] show ?thesis .
qed

end

section \<open>Logging the writes of selected lanes\<close>

text \<open>Observing the stores between stages loses what a stage consumes
  internally. A logged phrase additionally outputs, for the selected lanes,
  every push and every removal. Its derivations are those of the
  original phrase, with the same stores and the same peak, and the output
  of the original is the projection of the output of the logged phrase.
  Replaying the log from the first store gives the lane of the last store,
  so a prefix of the log determines the lane at the corresponding moment.\<close>

datatype ('i,'a) lane_event = Wrote 'i 'a | Dropped 'i 'a

primrec output_part :: "('out + 'e) list \<Rightarrow> 'out list" where
  "output_part [] = []"
| "output_part (x # xs) = (case x of Inl c \<Rightarrow> c # output_part xs | Inr e \<Rightarrow> output_part xs)"

primrec log_part :: "('out + 'e) list \<Rightarrow> 'e list" where
  "log_part [] = []"
| "log_part (x # xs) = (case x of Inl c \<Rightarrow> log_part xs | Inr e \<Rightarrow> e # log_part xs)"

lemma output_part_append [simp]: "output_part (xs @ ys) = output_part xs @ output_part ys"
  by (induction xs) (auto split: sum.splits)

lemma log_part_append [simp]: "log_part (xs @ ys) = log_part xs @ log_part ys"
  by (induction xs) (auto split: sum.splits)

primrec instrument :: "('i \<Rightarrow> bool) \<Rightarrow> ('i,'a,'out) phrase \<Rightarrow>
    ('i,'a,'out + ('i,'a) lane_event) phrase" where
  "instrument sel Silent = Silent"
| "instrument sel (Store i a) =
    (if sel i then Yield (Inr (Wrote i a)) ;; Store i a else Store i a)"
| "instrument sel (Discard i) =
    (if sel i then Predict (\<lambda>v. case v i of None \<Rightarrow> Silent | Some a \<Rightarrow> Yield (Inr (Dropped i a))) ;; Discard i
     else Discard i)"
| "instrument sel (Yield c) = Yield (Inl c)"
| "instrument sel (p ;; q) = (instrument sel p ;; instrument sel q)"
| "instrument sel (Predict f) = Predict (\<lambda>v. instrument sel (f v))"
| "instrument sel (Repeat R g p) = Repeat R g (instrument sel p)"

primrec replay_lane :: "'i \<Rightarrow> ('i,'a) lane_event list \<Rightarrow> 'a list \<Rightarrow> 'a list option" where
  "replay_lane i [] st = Some st"
| "replay_lane i (e # es) st = (case e of
      Wrote j a \<Rightarrow> replay_lane i es (if j = i then a # st else st)
    | Dropped j a \<Rightarrow> (if j = i then (case st of [] \<Rightarrow> None | x # xs \<Rightarrow> replay_lane i es xs)
                     else replay_lane i es st))"

lemma replay_append:
  "replay_lane i (l1 @ l2) st = (case replay_lane i l1 st of None \<Rightarrow> None | Some st' \<Rightarrow> replay_lane i l2 st')"
  by (induction l1 arbitrary: st) (auto split: lane_event.splits list.splits)

lemma instrument_iterate_sound:
  assumes A: "\<And>s y' t b. A' s y' t b \<Longrightarrow> A s (output_part y') t b"
  shows "iterate_rule R g A' s y' t b \<Longrightarrow> iterate_rule R g A s (output_part y') t b"
proof (induction rule: iterate_rule.induct)
  case (exit s)
  then show ?case by (auto intro: iterate_rule.exit)
next
  case (step s u t k v w l)
  from iterate_rule.step[OF step.hyps(1) A[OF step.hyps(2)] step.IH step.hyps(4)]
  show ?case by simp
qed

lemma instrument_iterate_complete:
  assumes A: "\<And>s y t b. A s y t b \<Longrightarrow> \<exists>y'. A' s y' t b \<and> output_part y' = y"
  shows "iterate_rule R g A s y t b \<Longrightarrow> \<exists>y'. iterate_rule R g A' s y' t b \<and> output_part y' = y"
proof (induction rule: iterate_rule.induct)
  case (exit s)
  then show ?case by (auto intro: iterate_rule.exit)
next
  case (step s u t k v w l)
  from A[OF step.hyps(2)] step.IH obtain u' v' where "A' s u' t k" "output_part u' = u"
    "iterate_rule R g A' t v' w l" "output_part v' = v" by blast
  with iterate_rule.step[OF step.hyps(1) this(1) this(3) step.hyps(4)] show ?case
    by (auto intro: exI[of _ "u' @ v'"])
qed

lemma instrument_sound:
  "derive (instrument sel p) s y' t b \<Longrightarrow> derive p s (output_part y') t b"
proof (induction p arbitrary: s y' t b)
  case Silent
  then show ?case by simp
next
  case (Store i a)
  then show ?case by (cases "sel i") auto
next
  case (Discard i)
  then show ?case by (cases "sel i"; cases "s i") (auto simp: peek_def)
next
  case (Yield c)
  then show ?case by simp
next
  case (Follow p q)
  from Follow.prems obtain u v r k l where p: "derive (instrument sel p) s u r k"
    and q: "derive (instrument sel q) r v t l" and "y' = u @ v" "b = max k l" by auto
  from Follow.IH(1)[OF p] Follow.IH(2)[OF q] \<open>y' = u @ v\<close> \<open>b = max k l\<close> show ?case
    by (simp only: derive.simps output_part_append) blast
next
  case (Predict f)
  then show ?case using Predict.IH[OF rangeI] by simp
next
  case (Repeat R g p)
  from Repeat.prems have "iterate_rule R g (derive (instrument sel p)) s y' t b" by simp
  from instrument_iterate_sound[where A="derive p" and A'="derive (instrument sel p)", OF Repeat.IH this]
  show ?case by simp
qed

lemma instrument_complete:
  "derive p s y t b \<Longrightarrow> \<exists>y'. derive (instrument sel p) s y' t b \<and> output_part y' = y"
proof (induction p arbitrary: s y t b)
  case Silent
  then show ?case by auto
next
  case (Store i a)
  then show ?case by (cases "sel i") auto
next
  case (Discard i)
  then show ?case by (cases "sel i"; cases "s i") (auto simp: peek_def)
next
  case (Yield c)
  then show ?case by auto
next
  case (Follow p q)
  from Follow.prems obtain u v r k l where "derive p s u r k" "derive q r v t l" "y = u @ v" "b = max k l"
    by auto
  with Follow.IH obtain u' v' where "derive (instrument sel p) s u' r k" "output_part u' = u"
    "derive (instrument sel q) r v' t l" "output_part v' = v" by blast
  then have "derive (instrument sel (p ;; q)) s (u' @ v') t b" "output_part (u' @ v') = y"
    using \<open>y = u @ v\<close> \<open>b = max k l\<close> by (simp_all only: instrument.simps derive.simps output_part_append) blast
  then show ?case by blast
next
  case (Predict f)
  then show ?case using Predict.IH[OF rangeI] by simp
next
  case (Repeat R g p)
  from Repeat.prems have "iterate_rule R g (derive p) s y t b" by simp
  from instrument_iterate_complete[where A="derive p" and A'="derive (instrument sel p)", OF Repeat.IH this]
  show ?case by auto
qed

text \<open>A phrase is faithful when the log of any of its derivations replays
  from the first store to the last store on every selected lane.\<close>

definition faithful :: "('i \<Rightarrow> bool) \<Rightarrow> ('i,'a,'out + ('i,'a) lane_event) phrase \<Rightarrow> bool" where
  "faithful sel p \<longleftrightarrow> (\<forall>s y t b i. derive p s y t b \<longrightarrow> sel i \<longrightarrow>
      replay_lane i (log_part y) (s i) = Some (t i))"

lemma instrument_iterate_faithful:
  assumes A: "\<forall>s y t b. A s y t b \<longrightarrow> replay_lane i (log_part y) (s i) = Some (t i)"
  shows "iterate_rule R g A s y t b \<Longrightarrow> replay_lane i (log_part y) (s i) = Some (t i)"
proof (induction rule: iterate_rule.induct)
  case (exit s)
  then show ?case by simp
next
  case (step s u t k v w l)
  from A step.hyps(2) have "replay_lane i (log_part u) (s i) = Some (t i)" by blast
  with step.IH show ?case by (simp add: replay_append)
qed

lemma instrument_faithful: "faithful sel (instrument sel p)"
  unfolding faithful_def
proof (induction p)
  case Silent
  then show ?case by simp
next
  case (Store j a)
  show ?case
  proof (intro allI impI)
    fix s y t b i assume d: "derive (instrument sel (Store j a)) s y t b" and sel: "sel i"
    show "replay_lane i (log_part y) (s i) = Some (t i)"
    proof (cases "sel j")
      case True
      with d have "y = [Inr (Wrote j a)]" "t = s(j := a # s j)" by auto
      then show ?thesis by simp
    next
      case False
      with d sel have "y = []" "t = s(j := a # s j)" "i \<noteq> j" by auto
      then show ?thesis by simp
    qed
  qed
next
  case (Discard j)
  show ?case
  proof (intro allI impI)
    fix s y t b i assume d: "derive (instrument sel (Discard j)) s y t b" and sel: "sel i"
    show "replay_lane i (log_part y) (s i) = Some (t i)"
    proof (cases "sel j")
      case True
      with d obtain x xs where "s j = x # xs" "y = [Inr (Dropped j x)]" "t = s(j := xs)"
        by (cases "s j") (auto simp: peek_def)
      then show ?thesis by (cases "i = j") simp_all
    next
      case False
      with d sel have "y = []" "t = s(j := tl (s j))" "i \<noteq> j" by auto
      then show ?thesis by simp
    qed
  qed
next
  case (Yield c)
  then show ?case by auto
next
  case (Follow p q)
  show ?case
  proof (intro allI impI)
    fix s y t b i assume d: "derive (instrument sel (p ;; q)) s y t b" and sel: "sel i"
    from d obtain u v r k l where p: "derive (instrument sel p) s u r k"
      and q: "derive (instrument sel q) r v t l" and y: "y = u @ v" by auto
    from Follow.IH(1) p sel have "replay_lane i (log_part u) (s i) = Some (r i)" by blast
    moreover from Follow.IH(2) q sel have "replay_lane i (log_part v) (r i) = Some (t i)" by blast
    ultimately show "replay_lane i (log_part y) (s i) = Some (t i)" by (simp add: y replay_append)
  qed
next
  case (Predict f)
  show ?case
  proof (intro allI impI)
    fix s y t b i assume d: "derive (instrument sel (Predict f)) s y t b" and sel: "sel i"
    from d have "derive (instrument sel (f (peek s))) s y t b" by simp
    with Predict.IH[OF rangeI, of "peek s"] sel show "replay_lane i (log_part y) (s i) = Some (t i)" by blast
  qed
next
  case (Repeat R g p)
  show ?case
  proof (intro allI impI)
    fix s y t b i assume d: "derive (instrument sel (Repeat R g p)) s y t b" and sel: "sel i"
    from d have it: "iterate_rule R g (derive (instrument sel p)) s y t b" by simp
    have A: "\<forall>s y t b. derive (instrument sel p) s y t b \<longrightarrow>
        replay_lane i (log_part y) (s i) = Some (t i)" using Repeat.IH sel by blast
    from instrument_iterate_faithful[OF A it] show "replay_lane i (log_part y) (s i) = Some (t i)" .
  qed
qed

subsection \<open>Logged stages\<close>

primrec instrument_stage :: "('i \<Rightarrow> bool) \<Rightarrow> ('v,'i,'a,'out) stage \<Rightarrow>
    ('v,'i,'a,'out + ('i,'a) lane_event) stage" where
  "instrument_stage sel (Whole x p) = Whole x (instrument sel p)"
| "instrument_stage sel (Unrolled x R g p) = Unrolled x R g (instrument sel p)"

primrec stage_body :: "('v,'i,'a,'out) stage \<Rightarrow> ('i,'a,'out) phrase" where
  "stage_body (Whole x p) = p"
| "stage_body (Unrolled x R g p) = p"

lemma pipeline_instrument:
  "pipeline (map (instrument_stage sel) ss) = instrument sel (pipeline ss)"
proof (induction ss)
  case Nil
  then show ?case by simp
next
  case (Cons st ss)
  then show ?case by (cases st) simp_all
qed

text \<open>Every observed step of a logged pipeline carries the log of its own
  derivation, which replays from the store before the step to the store
  after it.\<close>

lemma rounds_rel_replay:
  assumes f: "faithful sel p"
  shows "rounds_rel x R g (derive p) wa s y t b vs \<Longrightarrow> \<forall>v \<in> set vs. \<exists>s0 s1.
      wa s0 = visit_from v \<and> wa s1 = visit_to v \<and>
      (\<forall>i. sel i \<longrightarrow> replay_lane i (log_part (visit_out v)) (s0 i) = Some (s1 i))"
proof (induction rule: rounds_rel.induct)
  case (exit s)
  then show ?case by simp
next
  case (step s u t k v w l vs)
  from f step.hyps(2) have "\<forall>i. sel i \<longrightarrow> replay_lane i (log_part u) (s i) = Some (t i)"
    unfolding faithful_def by blast
  with step.IH show ?case by (auto intro: exI[of _ s] exI[of _ t])
qed

lemma stage_body_instrument [simp]:
  "stage_body (instrument_stage sel st) = instrument sel (stage_body st)"
  by (cases st) simp_all

theorem pipeline_rel_replay:
  "pipeline_rel wa ss s y t b vs \<Longrightarrow> \<forall>st \<in> set ss. faithful sel (stage_body st) \<Longrightarrow>
    \<forall>v \<in> set vs. \<exists>s0 s1. wa s0 = visit_from v \<and> wa s1 = visit_to v \<and>
      (\<forall>i. sel i \<longrightarrow> replay_lane i (log_part (visit_out v)) (s0 i) = Some (s1 i))"
proof (induction rule: pipeline_rel.induct)
  case (nil s)
  then show ?case by simp
next
  case (whole p s u r k ss v t l vs x)
  from whole.prems have fp: "faithful sel p" and fr: "\<forall>st \<in> set ss. faithful sel (stage_body st)" by auto
  from fp whole.hyps(1) have "\<forall>i. sel i \<longrightarrow> replay_lane i (log_part u) (s i) = Some (r i)"
    unfolding faithful_def by blast
  with whole.IH[OF fr] show ?case by (auto intro: exI[of _ s] exI[of _ r])
next
  case (unrolled x R g p s u r k vs0 ss v t l vs)
  from unrolled.prems have fp: "faithful sel p" and fr: "\<forall>st \<in> set ss. faithful sel (stage_body st)" by auto
  from rounds_rel_replay[OF fp unrolled.hyps(1)] unrolled.IH[OF fr] show ?case by auto
qed

theorem logged_pipeline_replay:
  assumes "pipeline_rel wa (map (instrument_stage sel) ss) s y t b vs"
  shows "\<forall>v \<in> set vs. \<exists>s0 s1. wa s0 = visit_from v \<and> wa s1 = visit_to v \<and>
      (\<forall>i. sel i \<longrightarrow> replay_lane i (log_part (visit_out v)) (s0 i) = Some (s1 i))"
  by (rule pipeline_rel_replay[OF assms]) (auto simp: instrument_faithful)

subsection \<open>Tracing a grammar with logged stages\<close>

definition trace_logged ::
  "(('i,'a) opt_store \<Rightarrow> 'r) \<Rightarrow> ('i \<Rightarrow> bool) \<Rightarrow> ('v,'i,'a,'out) stage list \<Rightarrow>
    ('v,'i,'a,'inp,'out) grammar \<Rightarrow> 'inp list \<Rightarrow>
    ('out list \<times> ('v,'r,'out + ('i,'a) lane_event) visit list) option" where
  "trace_logged w sel ss G xs =
    (case trace_run w (map (instrument_stage sel) ss) G xs of
       None \<Rightarrow> None | Some (y, vs) \<Rightarrow> Some (output_part y, vs))"

context observer
begin

theorem trace_logged_sound:
  assumes ok: "well_formed G" and st: "staged G ss" and run: "trace_logged w sel ss G xs = Some (ys, vs)"
  shows "\<exists>y' t b. pipeline_rel wa (map (instrument_stage sel) ss) (input_attributes G xs) y' t b vs \<and>
    output_part y' = ys \<and> generates G xs ys"
proof -
  from run obtain y' where run': "trace_run w (map (instrument_stage sel) ss) G xs = Some (y', vs)"
    and ys: "ys = output_part y'" unfolding trace_logged_def by (auto split: option.splits)
  from trace_run_sound[OF run'] obtain t b where
      rel: "pipeline_rel wa (map (instrument_stage sel) ss) (input_attributes G xs) y' t b vs" by blast
  from pipeline_rel_derive[OF rel] have "derive (instrument sel (pipeline ss)) (input_attributes G xs) y' t b"
    by (simp add: pipeline_instrument)
  from instrument_sound[OF this] st have "derive (start_phrase G) (input_attributes G xs) ys t b"
    unfolding staged_def ys by simp
  then have "meaning G (input_attributes G xs) ys t b" by (simp add: start_expansion)
  then have "translates G xs ys (max (length xs) b)" unfolding translates_def using ok by blast
  with rel ys show ?thesis unfolding generates_def by blast
qed

theorem trace_logged_complete:
  assumes cert: "certified G" and st: "staged G ss" and gen: "generates G xs ys"
  shows "\<exists>vs. trace_logged w sel ss G xs = Some (ys, vs)"
proof -
  from gen obtain b0 where "translates G xs ys b0" unfolding generates_def by blast
  then obtain t k where m: "meaning G (input_attributes G xs) ys t k" unfolding translates_def by blast
  then have d: "derive (pipeline ss) (input_attributes G xs) ys t k"
    using st by (simp add: start_expansion staged_def)
  from instrument_complete[OF d, of sel] obtain y' where
      d': "derive (instrument sel (pipeline ss)) (input_attributes G xs) y' t k" and ys: "output_part y' = ys"
    by blast
  then have d'': "derive (pipeline (map (instrument_stage sel) ss)) (input_attributes G xs) y' t k"
    by (simp add: pipeline_instrument)
  from derive_pipeline_rel[OF d''] obtain vs where
      rel: "pipeline_rel wa (map (instrument_stage sel) ss) (input_attributes G xs) y' t k vs" by blast
  from m have "derive (start_phrase G) (input_attributes G xs) ys t k" by (simp add: start_expansion)
  from trace_run_complete[OF cert this rel] show ?thesis
    unfolding trace_logged_def using ys by auto
qed

end

end
