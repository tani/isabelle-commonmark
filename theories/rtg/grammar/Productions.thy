theory Productions
  imports Phrase_Semantics
begin

section \<open>Finite production systems\<close>

text \<open>A terminal is a single attribute or output action. Guarded alternatives
  choose between two branches. An observation also binds data, for example
  the current symbol, for use in the selected right-hand side.\<close>

datatype ('i,'a,'out) terminal_action = Epsilon | Save 'i 'a | DropTop 'i | EmitScalar 'out

primrec atom_phrase :: "('i,'a,'out) terminal_action \<Rightarrow> ('i,'a,'out) phrase" where
  "atom_phrase Epsilon = Silent"
| "atom_phrase (Save i a) = Store i a"
| "atom_phrase (DropTop i) = Discard i"
| "atom_phrase (EmitScalar c) = Yield c"

datatype ('v,'i,'a,'out) rhs =
    Terminal "('i,'a,'out) terminal_action"
  | Call 'v
  | Observe "('i,'a) tops \<Rightarrow> ('v,'i,'a,'out) rhs"
  | Cat "('v,'i,'a,'out) rhs" "('v,'i,'a,'out) rhs" (infixr \<open>\<cdot>\<close> 61)
  | Alternative "('i,'a) tops \<Rightarrow> bool" "('v,'i,'a,'out) rhs" "('v,'i,'a,'out) rhs"
  | Many "'i loop_rank" "('i,'a) tops \<Rightarrow> bool" "('v,'i,'a,'out) rhs"

type_synonym ('v,'i,'a,'out) rulebook = "('v \<times> ('v,'i,'a,'out) rhs) list"

primrec mentions :: "('v,'i,'a,'out) rhs \<Rightarrow> 'v set" where
  "mentions (Terminal p) = {}"
| "mentions (Call x) = {x}"
| "mentions (Observe f) = (\<Union>v. mentions (f v))"
| "mentions (Cat p q) = mentions p \<union> mentions q"
| "mentions (Alternative g p q) = mentions p \<union> mentions q"
| "mentions (Many R g p) = mentions p"

text \<open>The list order witnesses acyclicity: a name occurs exactly once
  and calls only later names. Ranked repetition needs no cyclic call.\<close>

primrec scoped :: "('v,'i,'a,'out) rulebook \<Rightarrow> bool" where
  "scoped [] = True"
| "scoped (r#rs) = (fst r \<notin> fst ` set rs \<and> mentions (snd r) \<subseteq> fst ` set rs \<and> scoped rs)"

section \<open>Interpretation of productions by relations\<close>

primrec interpret_rhs :: "('v \<Rightarrow> ('i,'a,'out) translation) \<Rightarrow> ('v,'i,'a,'out) rhs \<Rightarrow> ('i,'a,'out) translation" where
  "interpret_rhs E (Terminal a) = derive (atom_phrase a)"
| "interpret_rhs E (Call x) = E x"
| "interpret_rhs E (Observe f) = (\<lambda>s. interpret_rhs E (f (peek s)) s)"
| "interpret_rhs E (Cat p q) = (\<lambda>s y t b. \<exists>u v r k l.
     interpret_rhs E p s u r k \<and> interpret_rhs E q r v t l \<and> y = u @ v \<and> b = max k l)"
| "interpret_rhs E (Alternative g p q) =
     (\<lambda>s. if g (peek s) then interpret_rhs E p s else interpret_rhs E q s)"
| "interpret_rhs E (Many R g p) = iterate_rule R g (interpret_rhs E p)"

primrec rule_meaning :: "('v,'i,'a,'out) rulebook \<Rightarrow> 'v \<Rightarrow> ('i,'a,'out) translation" where
  "rule_meaning [] = (\<lambda>_. derive Silent)"
| "rule_meaning (r#rs) = (rule_meaning rs)(fst r := interpret_rhs (rule_meaning rs) (snd r))"

section \<open>Elimination of nonterminals\<close>

primrec expand_rhs :: "('v \<Rightarrow> ('i,'a,'out) phrase) \<Rightarrow> ('v,'i,'a,'out) rhs \<Rightarrow> ('i,'a,'out) phrase" where
  "expand_rhs F (Terminal a) = atom_phrase a"
| "expand_rhs F (Call x) = F x"
| "expand_rhs F (Observe f) = Predict (\<lambda>v. expand_rhs F (f v))"
| "expand_rhs F (Cat p q) = (expand_rhs F p ;; expand_rhs F q)"
| "expand_rhs F (Alternative g p q) = Predict (\<lambda>v. if g v then expand_rhs F p else expand_rhs F q)"
| "expand_rhs F (Many R g p) = Repeat R g (expand_rhs F p)"

fun expand_rules :: "('v,'i,'a,'out) rulebook \<Rightarrow> 'v \<Rightarrow> ('i,'a,'out) phrase" where
  "expand_rules [] = (\<lambda>_. Silent)"
| "expand_rules ((x,p)#rs) = (let F = expand_rules rs in F(x := expand_rhs F p))"

lemma expand_head:
  "expand_rules ((x,p)#rs) x = expand_rhs (expand_rules rs) p"
  by (simp add: Let_def)

lemma expand_tail:
  "x \<noteq> y \<Longrightarrow> expand_rules ((x,p)#rs) y = expand_rules rs y"
  by (simp add: Let_def)

lemma expand_rhs_correct:
  "derive (expand_rhs F p) = interpret_rhs (derive \<circ> F) p"
proof (induction p)
  case (Observe f)
  show ?case by (simp add: Observe.IH[OF rangeI])
next
  case (Alternative g p q)
  show ?case by (rule ext) (simp add: Alternative.IH split: if_splits)
qed simp_all

lemma compose_update: "f \<circ> g(i := v) = (f \<circ> g)(i := f v)"
  by (rule ext) simp

theorem expand_rules_correct:
  "derive \<circ> expand_rules rs = rule_meaning rs"
proof (induction rs)
  case Nil then show ?case by (simp add: fun_eq_iff)
next
  case (Cons a rs)
  obtain x p where a: "a = (x,p)" by (cases a)
  show ?case unfolding a expand_rules.simps rule_meaning.simps Let_def
    by (simp only: fst_conv snd_conv compose_update expand_rhs_correct Cons.IH)
qed

section \<open>Embedding local scanner expressions\<close>

text \<open>A local scanner supplies no nonterminal definitions and no calls.
  Its control structure becomes grammar syntax, not a terminal payload.\<close>

primrec inline_rhs :: "('i,'a,'out) phrase \<Rightarrow> ('v,'i,'a,'out) rhs" where
  "inline_rhs Silent = Terminal Epsilon"
| "inline_rhs (Store i a) = Terminal (Save i a)"
| "inline_rhs (Discard i) = Terminal (DropTop i)"
| "inline_rhs (Yield c) = Terminal (EmitScalar c)"
| "inline_rhs (p ;; q) = (inline_rhs p \<cdot> inline_rhs q)"
| "inline_rhs (Predict f) = Observe (\<lambda>v. inline_rhs (f v))"
| "inline_rhs (Repeat R g p) = Many R g (inline_rhs p)"

lemma mentions_inline [simp]: "mentions (inline_rhs p) = {}"
proof (induction p)
  case (Predict f)
  show ?case by (simp add: Predict.IH[OF rangeI])
qed simp_all

lemma expand_inline [simp]: "expand_rhs F (inline_rhs p) = p"
proof (induction p)
  case (Predict f)
  show ?case by (simp add: Predict.IH[OF rangeI])
qed simp_all

declare inline_rhs.simps [simp del]

section \<open>Raw input and translation\<close>

text \<open>A grammar starts with the input word on one designated attribute.
  The injective code preserves the alphabet; there is no implicit lexical
  pass. Every transformation of the word is part of the start production.\<close>

datatype ('v,'i,'a,'inp,'out) grammar = Grammar
  (multiplier: nat) (raw_lane: 'i) (raw_code: "'inp \<Rightarrow> 'a")
  (start_symbol: 'v) (productions: "('v,'i,'a,'out) rulebook")

abbreviation start_phrase where "start_phrase G \<equiv> expand_rules (productions G) (start_symbol G)"

definition well_formed :: "('v,'i,'a,'inp,'out) grammar \<Rightarrow> bool" where
  "well_formed G \<longleftrightarrow> 3 \<le> multiplier G \<and> inj (raw_code G) \<and> scoped (productions G) \<and>
    start_symbol G \<in> fst ` set (productions G)"

definition input_attributes :: "('v,'i,'a,'inp,'out) grammar \<Rightarrow> 'inp list \<Rightarrow> ('i,'a) store" where
  "input_attributes G xs = (\<lambda>i. if i = raw_lane G then map (raw_code G) xs else [])"

definition meaning :: "('v,'i,'a,'inp,'out) grammar \<Rightarrow> ('i,'a,'out) translation" where
  "meaning G = rule_meaning (productions G) (start_symbol G)"

theorem start_expansion: "meaning G = derive (start_phrase G)"
  by (simp only: meaning_def expand_rules_correct[symmetric] comp_apply)

text \<open>The peak counts the initial raw input as well as every push. The
  scope check makes the default value of unbound symbols unobservable.\<close>

definition translates :: "('v,'i,'a,'inp,'out) grammar \<Rightarrow> 'inp list \<Rightarrow> 'out list \<Rightarrow> nat \<Rightarrow> bool" where
  "translates G xs ys b \<longleftrightarrow> well_formed G \<and>
    (\<exists>t k. meaning G (input_attributes G xs) ys t k \<and> b = max (length xs) k)"

definition generates :: "('v,'i,'a,'inp,'out) grammar \<Rightarrow> 'inp list \<Rightarrow> 'out list \<Rightarrow> bool" where
  "generates G xs ys \<longleftrightarrow> (\<exists>b. translates G xs ys b)"

end
