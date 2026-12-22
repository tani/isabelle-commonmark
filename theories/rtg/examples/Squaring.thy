theory Squaring
  imports RTG.Grammar_Resources
begin

section \<open>Quadratic repetition of a word over a finite alphabet\<close>

text \<open>A second application of the grammar and tape theory. The word $x$ of
  length $n$ over an arbitrary alphabet is mapped to the concatenation of $n$
  copies of $x$. The grammar uses three stack lanes: the input, its mirror
  image and a counter with one mark per input letter. Every letter is allowed
  and none is interpreted; the input, cell and output alphabets coincide.\<close>

definition square_word :: "'c list \<Rightarrow> 'c list" where
  "square_word xs = concat (replicate (length xs) xs)"

theorem squaring_length: "length (square_word xs) = length xs ^ 2"
  by (simp add: square_word_def length_concat power2_eq_square sum_list_replicate)

datatype sq_lane = Source | Mirror | Counter

instance sq_lane :: finite
proof
  show "finite (UNIV :: sq_lane set)"
    by (rule finite_subset[of _ "{Source, Mirror, Counter}"], rule subsetI, case_tac x, simp_all)
qed

datatype sq_name = Square | Tally | Rounds | Replay | Rewind

definition has :: "sq_lane \<Rightarrow> (sq_lane, 'c) tops \<Rightarrow> bool" where
  "has i v \<longleftrightarrow> v i \<noteq> None"

text \<open>The loop bodies pop the visible letter and move it to another lane. The
  observation binds that letter, so that it can be emitted or copied.\<close>

definition tally_step :: "(sq_name, sq_lane, 'c, 'c) rhs" where
  "tally_step = Observe (\<lambda>v. case v Source of None \<Rightarrow> Terminal Epsilon
     | Some c \<Rightarrow> Terminal (DropTop Source) \<cdot> Terminal (Save Mirror c) \<cdot> Terminal (Save Counter c))"

definition replay_step :: "(sq_name, sq_lane, 'c, 'c) rhs" where
  "replay_step = Observe (\<lambda>v. case v Source of None \<Rightarrow> Terminal Epsilon
     | Some c \<Rightarrow> Terminal (DropTop Source) \<cdot> Terminal (EmitScalar c) \<cdot> Terminal (Save Mirror c))"

definition rewind_step :: "(sq_name, sq_lane, 'c, 'c) rhs" where
  "rewind_step = Observe (\<lambda>v. case v Mirror of None \<Rightarrow> Terminal Epsilon
     | Some c \<Rightarrow> Terminal (DropTop Mirror) \<cdot> Terminal (Save Source c))"

definition round_step :: "(sq_name, sq_lane, 'c, 'c) rhs" where
  "round_step = Terminal (DropTop Counter) \<cdot> Call Replay \<cdot> Call Rewind"

definition sq_rules :: "(sq_name, sq_lane, 'c, 'c) rulebook" where
  "sq_rules =
    [(Square, Call Tally \<cdot> Call Rewind \<cdot> Call Rounds),
     (Tally, Many (Consume Source) (has Source) tally_step),
     (Rounds, Many (Consume Counter) (has Counter) round_step),
     (Replay, Many (Consume Source) (has Source) replay_step),
     (Rewind, Many (Consume Mirror) (has Mirror) rewind_step)]"

lemma steps_call_free [simp]:
  "mentions tally_step = {}" "mentions replay_step = {}" "mentions rewind_step = {}"
  unfolding tally_step_def replay_step_def rewind_step_def by (auto split: option.splits)

lemma sq_scoped: "scoped sq_rules"
  by (simp add: sq_rules_def round_step_def)

definition sq_meaning :: "sq_name \<Rightarrow> (sq_lane, 'c, 'c) translation" where
  "sq_meaning = rule_meaning sq_rules"

lemma sq_satisfies: "satisfies (sq_meaning :: sq_name \<Rightarrow> (sq_lane, 'c, 'c) translation) sq_rules"
  unfolding sq_meaning_def by (rule rule_meaning_satisfies[OF sq_scoped])

lemma sq_equations:
  "(sq_meaning Square :: (sq_lane, 'c, 'c) translation) = interpret_rhs sq_meaning (Call Tally \<cdot> Call Rewind \<cdot> Call Rounds)"
  "(sq_meaning Tally :: (sq_lane, 'c, 'c) translation) = iterate_rule (Consume Source) (has Source) (interpret_rhs sq_meaning tally_step)"
  "(sq_meaning Rounds :: (sq_lane, 'c, 'c) translation) = iterate_rule (Consume Counter) (has Counter) (interpret_rhs sq_meaning round_step)"
  "(sq_meaning Replay :: (sq_lane, 'c, 'c) translation) = iterate_rule (Consume Source) (has Source) (interpret_rhs sq_meaning replay_step)"
  "(sq_meaning Rewind :: (sq_lane, 'c, 'c) translation) = iterate_rule (Consume Mirror) (has Mirror) (interpret_rhs sq_meaning rewind_step)"
  using sq_satisfies[where 'c='c] by (simp_all add: satisfies_def sq_rules_def)

section \<open>The three stacks as an explicit triple\<close>

definition st :: "'c list \<Rightarrow> 'c list \<Rightarrow> 'c list \<Rightarrow> (sq_lane, 'c) store" where
  "st xs ys cs = (\<lambda>i. case i of Source \<Rightarrow> xs | Mirror \<Rightarrow> ys | Counter \<Rightarrow> cs)"

lemma st_lanes [simp]:
  "st xs ys cs Source = xs" "st xs ys cs Mirror = ys" "st xs ys cs Counter = cs"
  by (simp_all add: st_def)

lemma st_update [simp]:
  "(st xs ys cs)(Source := zs) = st zs ys cs"
  "(st xs ys cs)(Mirror := zs) = st xs zs cs"
  "(st xs ys cs)(Counter := zs) = st xs ys zs"
  by (auto simp: st_def fun_eq_iff split: sq_lane.splits)

lemma st_peek [simp]:
  "peek (st (c # xs) ys cs) Source = Some c"
  "peek (st [] ys cs) Source = None"
  "peek (st xs (c # ys) cs) Mirror = Some c"
  "peek (st xs [] cs) Mirror = None"
  "peek (st xs ys (c # cs)) Counter = Some c"
  "peek (st xs ys []) Counter = None"
  by (simp_all add: peek_def)

lemma tally_body:
  "interpret_rhs E tally_step (st (c # xs) ys cs) [] (st xs (c # ys) (c # cs))
     (max (Suc (length ys)) (Suc (length cs)))"
  by (simp add: tally_step_def)

lemma replay_body:
  "interpret_rhs E replay_step (st (c # xs) ys cs) [c] (st xs (c # ys) cs) (Suc (length ys))"
  by (simp add: replay_step_def)

lemma rewind_body:
  "interpret_rhs E rewind_step (st xs (c # ys) cs) [] (st (c # xs) ys cs) (Suc (length xs))"
  by (simp add: rewind_step_def)

section \<open>The three loops\<close>

text \<open>Each loop is analysed by induction on the stack it consumes. The
  peak is bounded by the input length plus what is already stored.\<close>

lemma tally_loop:
  "\<exists>k. k \<le> length xs + max (length ys) (length cs) \<and>
     iterate_rule (Consume Source) (has Source) (interpret_rhs sq_meaning tally_step)
       (st xs ys cs) [] (st [] (rev xs @ ys) (rev xs @ cs)) k"
proof (induction xs arbitrary: ys cs)
  case Nil
  show ?case
    by (simp only: rev.simps append_Nil list.size, rule exI[of _ 0], rule conjI, simp,
      rule iterate_rule.exit, simp add: has_def)
next
  case (Cons c xs)
  obtain k where bound: "k \<le> length xs + max (length (c # ys)) (length (c # cs))"
    and rest: "iterate_rule (Consume Source) (has Source) (interpret_rhs sq_meaning tally_step)
       (st xs (c # ys) (c # cs)) [] (st [] (rev xs @ c # ys) (rev xs @ c # cs)) k"
    using Cons.IH by blast
  have "iterate_rule (Consume Source) (has Source) (interpret_rhs sq_meaning tally_step)
      (st (c # xs) ys cs) ([] @ []) (st [] (rev xs @ c # ys) (rev xs @ c # cs))
      (max (max (Suc (length ys)) (Suc (length cs))) k)"
    by (rule iterate_rule.step[OF _ tally_body rest]) (simp_all add: has_def)
  then show ?case using bound by (intro exI[of _ "max (max (Suc (length ys)) (Suc (length cs))) k"]) auto
qed

lemma replay_loop:
  "\<exists>k. k \<le> length xs + length ys \<and>
     iterate_rule (Consume Source) (has Source) (interpret_rhs sq_meaning replay_step)
       (st xs ys cs) xs (st [] (rev xs @ ys) cs) k"
proof (induction xs arbitrary: ys)
  case Nil
  show ?case
    by (simp only: rev.simps append_Nil list.size, rule exI[of _ 0], rule conjI, simp,
      rule iterate_rule.exit, simp add: has_def)
next
  case (Cons c xs)
  obtain k where bound: "k \<le> length xs + length (c # ys)"
    and rest: "iterate_rule (Consume Source) (has Source) (interpret_rhs sq_meaning replay_step)
       (st xs (c # ys) cs) xs (st [] (rev xs @ c # ys) cs) k"
    using Cons.IH by blast
  have "iterate_rule (Consume Source) (has Source) (interpret_rhs sq_meaning replay_step)
      (st (c # xs) ys cs) ([c] @ xs) (st [] (rev xs @ c # ys) cs) (max (Suc (length ys)) k)"
    by (rule iterate_rule.step[OF _ replay_body rest]) (simp_all add: has_def)
  then show ?case using bound by (intro exI[of _ "max (Suc (length ys)) k"]) auto
qed

lemma rewind_loop:
  "\<exists>k. k \<le> length ys + length xs \<and>
     iterate_rule (Consume Mirror) (has Mirror) (interpret_rhs sq_meaning rewind_step)
       (st xs ys cs) [] (st (rev ys @ xs) [] cs) k"
proof (induction ys arbitrary: xs)
  case Nil
  show ?case
    by (simp only: rev.simps append_Nil list.size, rule exI[of _ 0], rule conjI, simp,
      rule iterate_rule.exit, simp add: has_def)
next
  case (Cons c ys)
  obtain k where bound: "k \<le> length ys + length (c # xs)"
    and rest: "iterate_rule (Consume Mirror) (has Mirror) (interpret_rhs sq_meaning rewind_step)
       (st (c # xs) ys cs) [] (st (rev ys @ c # xs) [] cs) k"
    using Cons.IH by blast
  have "iterate_rule (Consume Mirror) (has Mirror) (interpret_rhs sq_meaning rewind_step)
      (st xs (c # ys) cs) ([] @ []) (st (rev ys @ c # xs) [] cs) (max (Suc (length xs)) k)"
    by (rule iterate_rule.step[OF _ rewind_body rest]) (simp_all add: has_def)
  then show ?case using bound by (intro exI[of _ "max (Suc (length xs)) k"]) auto
qed

section \<open>The named productions\<close>

lemma tally_meaning:
  "\<exists>k. k \<le> length xs + max (length ys) (length cs) \<and>
     sq_meaning Tally (st xs ys cs) [] (st [] (rev xs @ ys) (rev xs @ cs)) k"
  unfolding sq_equations(2) by (rule tally_loop)

lemma replay_meaning:
  "\<exists>k. k \<le> length xs + length ys \<and>
     sq_meaning Replay (st xs ys cs) xs (st [] (rev xs @ ys) cs) k"
  unfolding sq_equations(4) by (rule replay_loop)

lemma rewind_meaning:
  "\<exists>k. k \<le> length ys + length xs \<and>
     sq_meaning Rewind (st xs ys cs) [] (st (rev ys @ xs) [] cs) k"
  unfolding sq_equations(5) by (rule rewind_loop)

lemma interpret_cat:
  "interpret_rhs E p s u r k \<Longrightarrow> interpret_rhs E q r v t l \<Longrightarrow>
    interpret_rhs E (p \<cdot> q) s (u @ v) t (max k l)"
  by (simp only: interpret_rhs.simps, blast)

text \<open>A round consumes one counter mark, emits the word once and restores it.\<close>

lemma rounds_meaning:
  "\<exists>k. k \<le> length xs \<and>
     sq_meaning Rounds (st xs [] cs) (concat (replicate (length cs) xs)) (st xs [] []) k"
proof (induction cs)
  case Nil
  show ?case unfolding sq_equations(3)
    by (rule exI[of _ 0], simp, rule iterate_rule.exit, simp add: has_def)
next
  case (Cons c cs)
  obtain k where bound: "k \<le> length xs"
    and rest: "iterate_rule (Consume Counter) (has Counter) (interpret_rhs sq_meaning round_step)
       (st xs [] cs) (concat (replicate (length cs) xs)) (st xs [] []) k"
    using Cons.IH unfolding sq_equations(3) by blast
  obtain k1 where b1: "k1 \<le> length xs"
    and r1: "sq_meaning Replay (st xs [] cs) xs (st [] (rev xs) cs) k1"
    using replay_meaning[of xs "[]" cs] by auto
  obtain k2 where b2: "k2 \<le> length xs"
    and r2: "sq_meaning Rewind (st [] (rev xs) cs) [] (st xs [] cs) k2"
    using rewind_meaning[of "rev xs" "[]" cs] by auto
  have drop: "interpret_rhs sq_meaning (Terminal (DropTop Counter)) (st xs [] (c # cs)) []
      (st xs [] cs) 0" by simp
  have call1: "interpret_rhs sq_meaning (Call Replay) (st xs [] cs) xs (st [] (rev xs) cs) k1"
    using r1 by simp
  have call2: "interpret_rhs sq_meaning (Call Rewind) (st [] (rev xs) cs) [] (st xs [] cs) k2"
    using r2 by simp
  have body: "interpret_rhs sq_meaning round_step (st xs [] (c # cs)) ([] @ (xs @ [])) (st xs [] cs)
      (max 0 (max k1 k2))"
    unfolding round_step_def by (rule interpret_cat[OF drop interpret_cat[OF call1 call2]])
  have "iterate_rule (Consume Counter) (has Counter) (interpret_rhs sq_meaning round_step)
      (st xs [] (c # cs)) (([] @ (xs @ [])) @ concat (replicate (length cs) xs)) (st xs [] [])
      (max (max 0 (max k1 k2)) k)"
    by (rule iterate_rule.step[OF _ body rest]) (simp_all add: has_def)
  then show ?case unfolding sq_equations(3) using bound b1 b2
    by (intro exI[of _ "max (max 0 (max k1 k2)) k"]) auto
qed

lemma square_meaning:
  "\<exists>k. k \<le> length xs \<and>
     sq_meaning Square (st xs [] []) (square_word xs) (st xs [] []) k"
proof -
  obtain k1 where b1: "k1 \<le> length xs"
    and r1: "sq_meaning Tally (st xs [] []) [] (st [] (rev xs) (rev xs)) k1"
    using tally_meaning[of xs "[]" "[]"] by auto
  obtain k2 where b2: "k2 \<le> length xs"
    and r2: "sq_meaning Rewind (st [] (rev xs) (rev xs)) [] (st xs [] (rev xs)) k2"
    using rewind_meaning[of "rev xs" "[]" "rev xs"] by auto
  obtain k3 where b3: "k3 \<le> length xs"
    and r3: "sq_meaning Rounds (st xs [] (rev xs)) (square_word xs) (st xs [] []) k3"
    using rounds_meaning[of xs "rev xs"] by (auto simp: square_word_def)
  have "interpret_rhs sq_meaning (Call Tally \<cdot> Call Rewind \<cdot> Call Rounds) (st xs [] [])
      ([] @ ([] @ square_word xs)) (st xs [] []) (max k1 (max k2 k3))"
    by (rule interpret_cat[OF _ interpret_cat[OF _ _]]) (use r1 r2 r3 in simp_all)
  then show ?thesis unfolding sq_equations(1) using b1 b2 b3
    by (intro exI[of _ "max k1 (max k2 k3)"]) auto
qed

section \<open>The grammar and its certificate\<close>

text \<open>The multiplier three is the smallest admissible one. The letter
  itself is the cell symbol of the three lanes, so the raw encoding is the
  identity and the alphabet is finite whenever the given one is.\<close>

definition squaring_grammar :: "(sq_name, sq_lane, 'c, 'c, 'c) grammar" where
  "squaring_grammar = Grammar 3 Source id Square sq_rules"

lemma squaring_well_formed: "well_formed squaring_grammar"
  by (simp add: well_formed_def squaring_grammar_def sq_scoped sq_rules_def round_step_def)

lemma squaring_input: "input_attributes squaring_grammar xs = st xs [] []"
  by (auto simp: input_attributes_def squaring_grammar_def st_def fun_eq_iff split: sq_lane.splits)

lemma squaring_meaning: "meaning squaring_grammar = sq_meaning Square"
  by (simp add: meaning_def squaring_grammar_def sq_meaning_def)

lemma squaring_translates: "translates squaring_grammar xs (square_word xs) (length xs)"
proof -
  obtain k where bound: "k \<le> length xs"
    and run: "sq_meaning Square (st xs [] []) (square_word xs) (st xs [] []) k"
    using square_meaning by blast
  show ?thesis unfolding translates_def squaring_meaning squaring_input
    by (rule conjI[OF squaring_well_formed], rule exI[of _ "st xs [] []"], rule exI[of _ k])
      (use run bound in \<open>auto simp: max_def\<close>)
qed

theorem squaring_certified:
  "certified (squaring_grammar :: (sq_name, sq_lane, 'c::finite, 'c, 'c) grammar)"
  unfolding certified_def
proof (intro conjI allI)
  show "well_formed (squaring_grammar :: (sq_name, sq_lane, 'c, 'c, 'c) grammar)" by (rule squaring_well_formed)
  show "\<exists>ys b. translates squaring_grammar xs ys b \<and> b + 2 \<le> multiplier (squaring_grammar :: (sq_name, sq_lane, 'c, 'c, 'c) grammar) * (length xs + 1)" for xs :: "'c list"
    using squaring_translates[of xs] by (intro exI[of _ "square_word xs"] exI[of _ "length xs"]) (simp add: squaring_grammar_def)
qed

theorem squaring_output:
  "generates (squaring_grammar :: (sq_name, sq_lane, 'c::finite, 'c, 'c) grammar) xs ys
    \<longleftrightarrow> ys = square_word xs"
proof
  assume "generates squaring_grammar xs ys"
  moreover have "generates squaring_grammar xs (square_word xs)"
    using squaring_translates unfolding generates_def by blast
  ultimately show "ys = square_word xs" by (rule generates_unique)
next
  show "ys = square_word xs \<Longrightarrow> generates squaring_grammar xs ys"
    using squaring_translates unfolding generates_def by blast
qed

section \<open>The compiled machine\<close>

text \<open>One fixed finite table of local instructions, determined by the
  grammar alone, computes the squaring for every input word, within the
  polynomial time bound of the grammar and with the three tracks of its
  columns as the only workspace.\<close>

theorem squaring_machine:
  "computes (compile_grammar (squaring_grammar :: (sq_name, sq_lane, 'c::finite, 'c, 'c) grammar)) xs ys
    \<longleftrightarrow> ys = square_word xs"
  by (simp only: compile_correct[OF squaring_certified] squaring_output)

theorem squaring_resources:
  defines "M \<equiv> compile_grammar (squaring_grammar :: (sq_name, sq_lane, 'c::finite, 'c, 'c) grammar)"
  shows "proper M \<and> factor M = 3 \<and>
    finite_control (controls M) UNIV UNIV (local_table M) \<and>
    finite (finite_table (controls M) UNIV (local_table M)) \<and>
    (\<forall>xs t. reachL (local_table M) (initial M xs) t \<longrightarrow>
       alphabet_ok (controls M) UNIV UNIV t \<and> tape_size t = 3 * (length xs + 1)) \<and>
    (\<forall>xs. \<exists>m z. m \<le> grammar_coefficient (squaring_grammar :: (sq_name, sq_lane, 'c, 'c, 'c) grammar) *
       (length xs + 1) ^ grammar_degree (squaring_grammar :: (sq_name, sq_lane, 'c, 'c, 'c) grammar) \<and>
       stepsL (local_table M) m (initial M xs) z \<and> control z = Accept \<and>
       stepL (local_table M) z = None \<and> result z = square_word xs) \<and>
    (\<forall>xs ys. computes M xs ys \<longleftrightarrow> ys = square_word xs)"
  using grammar_resources[OF squaring_certified[where 'c='c]] unfolding M_def squaring_output
  by (simp add: squaring_grammar_def)

section \<open>Optimal nesting depth\<close>

theorem squaring_depth:
  "grammar_nesting (squaring_grammar :: (sq_name, sq_lane, 'c::finite, 'c, 'c) grammar) = 2"
proof -
  have zero: "phrase_nesting (expand_rhs F (Observe f)) = 0"
    if "\<And>v. phrase_nesting (expand_rhs F (f v)) = 0" for F :: "sq_name \<Rightarrow> (sq_lane, 'c, 'c) phrase" and f
    by (simp add: that)
  have step: "phrase_nesting (expand_rhs F tally_step) = 0"
    "phrase_nesting (expand_rhs F replay_step) = 0"
    "phrase_nesting (expand_rhs F rewind_step) = 0" for F :: "sq_name \<Rightarrow> (sq_lane, 'c, 'c) phrase"
    unfolding tally_step_def replay_step_def rewind_step_def
    by (rule zero; simp split: option.splits)+
  show ?thesis
    unfolding grammar_nesting_def squaring_grammar_def sq_rules_def round_step_def
    by (simp add: step Let_def)
qed

theorem squaring_minimal:
  fixes G :: "('v,'i::finite,'a::finite,'c::finite,'c) grammar"
  assumes cert: "certified G" and outputs: "\<And>x. generates G x (square_word x)"
  shows "grammar_nesting (squaring_grammar :: (sq_name, sq_lane, 'c, 'c, 'c) grammar)
    \<le> grammar_nesting G"
  unfolding squaring_depth
proof (rule quadratic_depth[OF cert, where a=2])
  fix m :: nat assume m: "0 < m"
  let ?x = "replicate m (undefined :: 'c)"
  have small: "length ?x + 1 \<le> 2 * m" using m by (simp; linarith)
  have large: "m * m \<le> length (square_word ?x)"
    by (simp only: squaring_length length_replicate power2_eq_square order_refl)
  show "\<exists>xs ys. generates G xs ys \<and> length xs + 1 \<le> 2 * m \<and> m * m \<le> length ys"
    using outputs[of ?x] small large by blast
qed

end
