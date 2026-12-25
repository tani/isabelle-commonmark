theory Scaling
  imports RTG_Arithmetic.Depth_Hierarchy RTG_Examples.Squaring RTG.Optimized_Evaluation "HOL-Library.Code_Target_Nat"
begin

section \<open>Counting visits of the optimized evaluator\<close>

text \<open>The dispatch program on the lowered start phrase spends one transition
  on every phrase node and one transition on every test of a ranked repetition.
  The evaluator below returns that number together with the output, the final
  store and the peak height. It is structurally the optimized evaluator of
  @{text Optimization.thy}; the projection lemmas show that its output and peak
  agree with @{const optimized_evaluate}.\<close>

primrec count_loop ::
  "nat \<Rightarrow> 'i loop_rank \<Rightarrow> (('i,'a) tops \<Rightarrow> bool) \<Rightarrow>
    (('i,'a,'out) opt_state \<Rightarrow> (nat \<times> ('i,'a,'out) opt_state) option) \<Rightarrow>
    ('i,'a,'out) opt_state \<Rightarrow> (nat \<times> ('i,'a,'out) opt_state) option" where
  "count_loop 0 R g step state = None"
| "count_loop (Suc n) R g step state =
    (case step state of
      None \<Rightarrow> None
    | Some (c, nod) \<Rightarrow>
        if g (peek (opt_abs (opt_cells nod)))
        then (if opt_decreases R (opt_cells state) (opt_cells nod)
              then (case count_loop n R g step nod of
                None \<Rightarrow> None
              | Some (d, final) \<Rightarrow> Some (c + d + 1, final))
              else None)
        else Some (c + 1, nod))"

definition count_while ::
  "nat \<Rightarrow> 'i loop_rank \<Rightarrow> (('i,'a) tops \<Rightarrow> bool) \<Rightarrow>
    (('i,'a,'out) opt_state \<Rightarrow> (nat \<times> ('i,'a,'out) opt_state) option) \<Rightarrow>
    ('i,'a,'out) opt_state \<Rightarrow> (nat \<times> ('i,'a,'out) opt_state) option" where
  "count_while n R g step state =
    (if g (peek (opt_abs (opt_cells state)))
     then (case count_loop n R g step state of
       None \<Rightarrow> None
     | Some (c, final) \<Rightarrow> Some (Suc c, final))
     else Some (1, state))"

primrec count_run ::
  "nat \<Rightarrow> ('i,'a,'out) phrase \<Rightarrow> ('i,'a,'out) opt_state \<Rightarrow>
    (nat \<times> ('i,'a,'out) opt_state) option" where
  "count_run B Silent state = Some (1, state)"
| "count_run B (Store i a) state =
    (case opt_stack (opt_cells state) i of
      (l, n) \<Rightarrow> if n < B
        then Some (1, OptState (opt_out state) (opt_put (opt_cells state) i (a # l) (Suc n))
          (max (opt_peak state) (Suc n)))
        else None)"
| "count_run B (Discard i) state =
    (case opt_stack (opt_cells state) i of
      ([], n) \<Rightarrow> None
    | (x # l, n) \<Rightarrow> Some (1, OptState (opt_out state)
        (opt_put (opt_cells state) i l (n - 1)) (opt_peak state)))"
| "count_run B (Yield c) state =
    Some (1, OptState (c # opt_out state) (opt_cells state) (opt_peak state))"
| "count_run B (Follow p q) state =
    (case count_run B p state of
      None \<Rightarrow> None
    | Some (c, middle) \<Rightarrow>
        (case count_run B q middle of
          None \<Rightarrow> None
        | Some (d, final) \<Rightarrow> Some (c + d + 1, final)))"
| "count_run B (Predict f) state =
    (case count_run B (f (peek (opt_abs (opt_cells state)))) state of
      None \<Rightarrow> None
    | Some (c, final) \<Rightarrow> Some (Suc c, final))"
| "count_run B (Repeat R g p) state =
    count_while (opt_budget B R (opt_cells state)) R g (count_run B p) state"

definition count_evaluate ::
  "nat \<Rightarrow> ('i,'a,'out) phrase \<Rightarrow> ('i,'a) opt_store \<Rightarrow>
    (nat \<times> 'out list \<times> ('i,'a) opt_store \<times> nat) option" where
  "count_evaluate B p S =
    (case count_run B p (OptState [] S 0) of
      None \<Rightarrow> None
    | Some (c, final) \<Rightarrow> Some (c, rev (opt_out final), opt_cells final, opt_peak final))"

subsection \<open>Projection to the optimized evaluator\<close>

lemma count_loop_sound:
  assumes step: "\<And>state c nod. step state = Some (c, nod) \<Longrightarrow> step' state = Some nod"
  shows "count_loop n R g step state = Some (c, final) \<Longrightarrow>
    opt_loop n R g step' state = Some final"
proof (induction n arbitrary: state c final)
  case 0
  then show ?case by simp
next
  case (Suc n)
  from Suc.prems obtain c1 nod where b: "step state = Some (c1, nod)"
    and rest: "(if g (peek (opt_abs (opt_cells nod)))
      then (if opt_decreases R (opt_cells state) (opt_cells nod)
            then (case count_loop n R g step nod of
              None \<Rightarrow> None
            | Some (d, final') \<Rightarrow> Some (c1 + d + 1, final'))
            else None)
      else Some (c1 + 1, nod)) = Some (c, final)"
    by (cases "step state") (auto simp: count_loop.simps)
  have b': "step' state = Some nod" using step[OF b] .
  show ?case
  proof (cases "g (peek (opt_abs (opt_cells nod)))")
    case gtrue: True
    show ?thesis
    proof (cases "opt_decreases R (opt_cells state) (opt_cells nod)")
      case dtrue: True
      from gtrue dtrue rest
      have c: "(case count_loop n R g step nod of
            None \<Rightarrow> None | Some (d, final') \<Rightarrow> Some (c1 + d + 1, final')) = Some (c, final)"
        by simp
      from c obtain d final' where rec: "count_loop n R g step nod = Some (d, final')"
        and ceq: "c = c1 + d + 1" and feq: "final = final'"
        by (cases "count_loop n R g step nod") (auto split: option.splits)
      have l: "opt_loop n R g step' nod = Some final'"
        using Suc.IH[OF rec] .
      from gtrue dtrue b' l feq show ?thesis by (simp add: opt_loop.simps)
    next
      case dfalse: False
      with gtrue rest show ?thesis by simp
    qed
  next
    case gfalse: False
    with rest show ?thesis by (simp add: b')
  qed
qed

lemma count_loop_complete:
  assumes step: "\<And>state nod. step' state = Some nod \<Longrightarrow> \<exists>c. step state = Some (c, nod)"
  shows "opt_loop n R g step' state = Some final \<Longrightarrow>
    \<exists>c. count_loop n R g step state = Some (c, final)"
proof (induction n arbitrary: state final)
  case 0
  then show ?case by simp
next
  case (Suc n)
  from Suc.prems obtain nod where b': "step' state = Some nod"
    and rest: "(if g (peek (opt_abs (opt_cells nod)))
      then (if opt_decreases R (opt_cells state) (opt_cells nod)
            then opt_loop n R g step' nod else None)
      else Some nod) = Some final"
    by (cases "step' state") (auto simp: opt_loop.simps)
  obtain c1 where b: "step state = Some (c1, nod)" using step[OF b'] by blast
  show ?case
  proof (cases "g (peek (opt_abs (opt_cells nod)))")
    case gtrue: True
    show ?thesis
    proof (cases "opt_decreases R (opt_cells state) (opt_cells nod)")
      case dtrue: True
      from gtrue dtrue rest have l: "opt_loop n R g step' nod = Some final" by simp
      from Suc.IH[OF l] obtain d where rec: "count_loop n R g step nod = Some (d, final)" by blast
      with b gtrue dtrue have "count_loop (Suc n) R g step state = Some (c1 + d + 1, final)"
        by (simp add: count_loop.simps)
      then show ?thesis by blast
    next
      case dfalse: False
      with gtrue rest show ?thesis by simp
    qed
  next
    case gfalse: False
    with rest have "final = nod" by simp
    with b gfalse show ?thesis by (intro exI[of _ "c1 + 1"]) (simp add: count_loop.simps)
  qed
qed

lemma count_while_sound:
  assumes step: "\<And>state c nod. step state = Some (c, nod) \<Longrightarrow> step' state = Some nod"
  shows "count_while n R g step state = Some (c, final) \<Longrightarrow>
    opt_while n R g step' state = Some final"
proof -
  assume w: "count_while n R g step state = Some (c, final)"
  show ?thesis
  proof (cases "g (peek (opt_abs (opt_cells state)))")
    case True
    with w obtain d where l: "count_loop n R g step state = Some (d, final)"
      by (auto simp: count_while_def split: option.splits)
    have "opt_loop n R g step' state = Some final"
      by (rule count_loop_sound[OF step l])
    with True show ?thesis by (simp add: opt_while_def)
  next
    case False
    with w have "final = state" by (simp add: count_while_def split: if_splits)
    with False show ?thesis by (simp add: opt_while_def)
  qed
qed

lemma count_while_complete:
  assumes step: "\<And>state nod. step' state = Some nod \<Longrightarrow> \<exists>c. step state = Some (c, nod)"
  shows "opt_while n R g step' state = Some final \<Longrightarrow>
    \<exists>c. count_while n R g step state = Some (c, final)"
proof -
  assume w: "opt_while n R g step' state = Some final"
  show ?thesis
  proof (cases "g (peek (opt_abs (opt_cells state)))")
    case True
    with w have l: "opt_loop n R g step' state = Some final" by (simp add: opt_while_def)
    have ex: "\<exists>c. count_loop n R g step state = Some (c, final)"
      by (rule count_loop_complete[OF step l])
    then obtain c where "count_loop n R g step state = Some (c, final)" by blast
    with True show ?thesis by (intro exI[of _ "Suc c"]) (simp add: count_while_def)
  next
    case False
    with w have "final = state" by (simp add: opt_while_def split: if_splits)
    with False show ?thesis by (auto simp: count_while_def intro!: exI[of _ 1])
  qed
qed

lemma count_run_sound:
  "count_run B p state = Some (c, final) \<Longrightarrow> opt_run B p state = Some final"
proof (induction p arbitrary: state c final)
  case Silent then show ?case by simp
next
  case (Store i a)
  then show ?case by (auto simp: count_run.simps split: prod.splits if_splits)
next
  case (Discard i)
  then show ?case by (auto simp: count_run.simps split: prod.splits list.splits)
next
  case (Yield c)
  then show ?case by simp
next
  case (Follow p q)
  from Follow.prems obtain c1 middle d where r1: "count_run B p state = Some (c1, middle)"
    and r2: "count_run B q middle = Some (d, final)"
    and sum: "c = c1 + d + 1"
    by (cases "count_run B p state") (auto split: option.splits)
  show ?case using Follow.IH(1)[OF r1] Follow.IH(2)[OF r2]
    by (auto simp: opt_run.simps split: option.splits)
next
  case (Predict f)
  from Predict.prems have h: "(case count_run B (f (peek (opt_abs (opt_cells state)))) state of
      None \<Rightarrow> None | Some (c0, fin) \<Rightarrow> Some (Suc c0, fin)) = Some (c, final)"
    by (simp add: count_run.simps)
  from h obtain c0 where r: "count_run B (f (peek (opt_abs (opt_cells state)))) state
      = Some (c0, final)"
    by (cases "count_run B (f (peek (opt_abs (opt_cells state)))) state")
      (auto split: option.splits)
  have "opt_run B (f (peek (opt_abs (opt_cells state)))) state = Some final"
    by (rule Predict.IH[OF rangeI r])
  then show ?case by (simp add: opt_run.simps)
next
  case (Repeat R g p)
  have sound: "\<And>s c nod. count_run B p s = Some (c, nod) \<Longrightarrow> opt_run B p s = Some nod"
    using Repeat.IH by blast
  have w: "count_while (opt_budget B R (opt_cells state)) R g (count_run B p) state
      = Some (c, final)"
    using Repeat.prems by (simp add: count_run.simps)
  have "opt_while (opt_budget B R (opt_cells state)) R g (opt_run B p) state = Some final"
    by (rule count_while_sound[OF sound w])
  then show ?case by (simp add: opt_run.simps)
qed

lemma count_run_complete:
  "opt_run B p state = Some final \<Longrightarrow> \<exists>c. count_run B p state = Some (c, final)"
proof (induction p arbitrary: state final)
  case Silent then show ?case by (intro exI[of _ 1]) simp
next
  case (Store i a)
  then show ?case by (auto simp: count_run.simps split: prod.splits if_splits intro!: exI[of _ 1])
next
  case (Discard i)
  then show ?case by (auto simp: count_run.simps split: prod.splits list.splits intro!: exI[of _ 1])
next
  case (Yield c)
  then show ?case by (intro exI[of _ 1]) simp
next
  case (Follow p q)
  from Follow.prems obtain middle where r1: "opt_run B p state = Some middle"
    and r2: "opt_run B q middle = Some final" by (cases "opt_run B p state") auto
  obtain c1 where c1: "count_run B p state = Some (c1, middle)" using Follow.IH(1)[OF r1] by blast
  obtain c2 where c2: "count_run B q middle = Some (c2, final)" using Follow.IH(2)[OF r2] by blast
  show ?case using c1 c2 by (intro exI[of _ "c1 + c2 + 1"]) (simp add: count_run.simps)
next
  case (Predict f)
  from Predict.prems have r: "opt_run B (f (peek (opt_abs (opt_cells state)))) state = Some final"
    by (simp add: opt_run.simps)
  have ex: "\<exists>c. count_run B (f (peek (opt_abs (opt_cells state)))) state = Some (c, final)"
    by (rule Predict.IH[OF rangeI r])
  then obtain c where "count_run B (f (peek (opt_abs (opt_cells state)))) state = Some (c, final)"
    by blast
  then show ?case by (intro exI[of _ "Suc c"]) simp
next
  case (Repeat R g p)
  have w: "opt_while (opt_budget B R (opt_cells state)) R g (opt_run B p) state = Some final"
    using Repeat.prems by (simp add: opt_run.simps)
  have comp: "\<And>s s'. opt_run B p s = Some s' \<Longrightarrow> \<exists>c. count_run B p s = Some (c, s')"
    using Repeat.IH by blast
  have ex: "\<exists>c. count_while (opt_budget B R (opt_cells state)) R g (count_run B p) state
      = Some (c, final)"
    by (rule count_while_complete[OF comp w])
  then obtain c where "count_while (opt_budget B R (opt_cells state)) R g (count_run B p) state
      = Some (c, final)" by blast
  then show ?case by (intro exI[of _ c]) (simp add: count_run.simps)
qed

theorem count_evaluate_projection:
  "case count_evaluate B p S of
    None \<Rightarrow> optimized_evaluate B p S = None
  | Some (c, y, T, k) \<Rightarrow> optimized_evaluate B p S = Some (y, T, k)"
proof -
  show ?thesis
  proof (cases "count_run B p (OptState [] S 0)")
    case None
    have o: "opt_run B p (OptState [] S 0) = None"
    proof (cases "opt_run B p (OptState [] S 0)")
      case None then show ?thesis .
    next
      case (Some final)
      then obtain c where "count_run B p (OptState [] S 0) = Some (c, final)"
        using count_run_complete[of B p "OptState [] S 0"] by blast
      with None show ?thesis by simp
    qed
    with None show ?thesis by (simp add: count_evaluate_def optimized_evaluate_def)
  next
    case (Some cf)
    obtain c final where cf: "cf = (c, final)" by (cases cf)
    with Some have r: "count_run B p (OptState [] S 0) = Some (c, final)" by simp
    have o: "opt_run B p (OptState [] S 0) = Some final" by (rule count_run_sound[OF r])
    with Some cf o show ?thesis by (simp add: count_evaluate_def optimized_evaluate_def)
  qed
qed

section \<open>The synthetic families\<close>

definition subset_initial :: "nat \<Rightarrow> (bool,bool) opt_store" where
  "subset_initial n = opt_of_lanes [(False, replicate n True), (True, [])]"

definition subset_steps :: "nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat \<times> nat) option" where
  "subset_steps h n =
    (case count_evaluate (multiplier (subset_grammar h) * (n + 1) - 2)
       (start_phrase (subset_grammar h)) (subset_initial n) of
       None \<Rightarrow> None
     | Some (c, y, _, k) \<Rightarrow> Some (c, length y, k))"

definition squaring_initial :: "nat \<Rightarrow> (sq_lane,unit) opt_store" where
  "squaring_initial n = opt_of_lanes [(Source, replicate n ()), (Mirror, []), (Counter, [])]"

definition squaring_steps :: "nat \<Rightarrow> (nat \<times> nat \<times> nat) option" where
  "squaring_steps n =
    (case count_evaluate (3 * (n + 1) - 2)
       (start_phrase (squaring_grammar :: (sq_name, sq_lane, unit, unit, unit) grammar))
       (squaring_initial n) of
       None \<Rightarrow> None
     | Some (c, y, _, k) \<Rightarrow> Some (c, length y, k))"


section \<open>Export\<close>

text \<open>The two families are exported with the counting evaluator and their
  start phrases, for a literal check of the dispatch count.\<close>

definition subset_phrase :: "nat \<Rightarrow> (bool,bool,unit) phrase" where
  "subset_phrase h = start_phrase (subset_grammar h)"

definition squaring_phrase :: "nat \<Rightarrow> (sq_lane,unit,unit) phrase" where
  "squaring_phrase n = start_phrase (squaring_grammar :: (sq_name, sq_lane, unit, unit, unit) grammar)"

definition subset_work :: "nat \<Rightarrow> nat" where
  "subset_work h = grammar_work (subset_grammar h)"

definition subset_multiplier :: "nat \<Rightarrow> nat" where
  "subset_multiplier h = multiplier (subset_grammar h)"

export_code subset_steps squaring_steps subset_phrase squaring_phrase
  subset_work subset_multiplier
  in Scala module_name Scaling file_prefix Scaling

ML \<open>
  val endpoints = @{thms count_evaluate_projection}
  val _ = if null (Thm_Deps.all_oracles endpoints) andalso forall (null o Thm.hyps_of) endpoints
          then () else error "Unexpected proof dependency"
\<close>

end
