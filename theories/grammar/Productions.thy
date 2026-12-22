theory Productions
  imports Attributes
begin

section \<open>Deterministic transducer grammars with ranked repetition\<close>

datatype ('i,'a) phrase =
    Silent | Store 'i 'a | Discard 'i | Yield scalar
  | Follow "('i,'a) phrase" "('i,'a) phrase" (infixr \<open>;;\<close> 60)
  | Predict "('i,'a) tops \<Rightarrow> ('i,'a) phrase"
  | Repeat "'i loop_rank" "('i,'a) tops \<Rightarrow> bool" "('i,'a) phrase"

section \<open>Derivations and their space demand\<close>

text \<open>The semantic judgement relates an inherited store to an output
  word, a synthesized store and a natural number. The number is the
  greatest height written by a push, or zero if there is no push. Neither
  the tape capacity nor the compiled code occurs in these rules.\<close>

type_synonym ('i,'a) translation =
  "('i,'a) store \<Rightarrow> html \<Rightarrow> ('i,'a) store \<Rightarrow> nat \<Rightarrow> bool"

inductive iterate_rule :: "'i loop_rank \<Rightarrow> (('i,'a) tops \<Rightarrow> bool) \<Rightarrow>
    ('i,'a) translation \<Rightarrow> ('i,'a) translation" for R g A where
  exit: "\<not> g (peek s) \<Longrightarrow> iterate_rule R g A s [] s 0"
| step: "g (peek s) \<Longrightarrow> A s u t k \<Longrightarrow> iterate_rule R g A t v w l \<Longrightarrow>
    (g (peek t) \<Longrightarrow> decreases R s t) \<Longrightarrow> iterate_rule R g A s (u @ v) w (max k l)"

primrec derive :: "('i,'a) phrase \<Rightarrow> ('i,'a) translation" where
  "derive Silent = (\<lambda>s y t b. y = [] \<and> t = s \<and> b = 0)"
| "derive (Store i a) = (\<lambda>s y t b. y = [] \<and> t = s(i := a # s i) \<and> b = Suc (length (s i)))"
| "derive (Discard i) = (\<lambda>s y t b. y = [] \<and> s i \<noteq> [] \<and> t = s(i := tl (s i)) \<and> b = 0)"
| "derive (Yield c) = (\<lambda>s y t b. y = [c] \<and> t = s \<and> b = 0)"
| "derive (Follow p q) = (\<lambda>s y t b. \<exists>u v r k l. derive p s u r k \<and> derive q r v t l \<and>
      y = u @ v \<and> b = max k l)"
| "derive (Predict f) = (\<lambda>s. derive (f (peek s)) s)"
| "derive (Repeat R g p) = iterate_rule R g (derive p)"

section \<open>Finite production systems\<close>

text \<open>A terminal is a single attribute or output action. Guarded alternatives
  choose between two branches. An observation also binds data, for example
  the current scalar, for use in the selected right-hand side.\<close>

datatype ('i,'a) terminal_action = Epsilon | Save 'i 'a | DropTop 'i | EmitScalar scalar

primrec atom_phrase :: "('i,'a) terminal_action \<Rightarrow> ('i,'a) phrase" where
  "atom_phrase Epsilon = Silent"
| "atom_phrase (Save i a) = Store i a"
| "atom_phrase (DropTop i) = Discard i"
| "atom_phrase (EmitScalar c) = Yield c"

datatype ('v,'i,'a) rhs =
    Terminal "('i,'a) terminal_action"
  | Call 'v
  | Observe "('i,'a) tops \<Rightarrow> ('v,'i,'a) rhs"
  | Cat "('v,'i,'a) rhs" "('v,'i,'a) rhs" (infixr \<open>\<cdot>\<close> 61)
  | Alternative "('i,'a) tops \<Rightarrow> bool" "('v,'i,'a) rhs" "('v,'i,'a) rhs"
  | Many "'i loop_rank" "('i,'a) tops \<Rightarrow> bool" "('v,'i,'a) rhs"

type_synonym ('v,'i,'a) rulebook = "('v \<times> ('v,'i,'a) rhs) list"

primrec mentions :: "('v,'i,'a) rhs \<Rightarrow> 'v set" where
  "mentions (Terminal p) = {}"
| "mentions (Call x) = {x}"
| "mentions (Observe f) = (\<Union>v. mentions (f v))"
| "mentions (Cat p q) = mentions p \<union> mentions q"
| "mentions (Alternative g p q) = mentions p \<union> mentions q"
| "mentions (Many R g p) = mentions p"

text \<open>The list order witnesses acyclicity: a name occurs exactly once
  and calls only later names. Ranked repetition needs no cyclic call.\<close>

primrec scoped :: "('v,'i,'a) rulebook \<Rightarrow> bool" where
  "scoped [] = True"
| "scoped (r#rs) = (fst r \<notin> fst ` set rs \<and> mentions (snd r) \<subseteq> fst ` set rs \<and> scoped rs)"

section \<open>Interpretation of productions by relations\<close>

primrec interpret_rhs :: "('v \<Rightarrow> ('i,'a) translation) \<Rightarrow> ('v,'i,'a) rhs \<Rightarrow> ('i,'a) translation" where
  "interpret_rhs E (Terminal a) = derive (atom_phrase a)"
| "interpret_rhs E (Call x) = E x"
| "interpret_rhs E (Observe f) = (\<lambda>s. interpret_rhs E (f (peek s)) s)"
| "interpret_rhs E (Cat p q) = (\<lambda>s y t b. \<exists>u v r k l.
     interpret_rhs E p s u r k \<and> interpret_rhs E q r v t l \<and> y = u @ v \<and> b = max k l)"
| "interpret_rhs E (Alternative g p q) =
     (\<lambda>s. if g (peek s) then interpret_rhs E p s else interpret_rhs E q s)"
| "interpret_rhs E (Many R g p) = iterate_rule R g (interpret_rhs E p)"

primrec rule_meaning :: "('v,'i,'a) rulebook \<Rightarrow> 'v \<Rightarrow> ('i,'a) translation" where
  "rule_meaning [] = (\<lambda>_. derive Silent)"
| "rule_meaning (r#rs) = (rule_meaning rs)(fst r := interpret_rhs (rule_meaning rs) (snd r))"

section \<open>Elimination of nonterminals\<close>

primrec expand_rhs :: "('v \<Rightarrow> ('i,'a) phrase) \<Rightarrow> ('v,'i,'a) rhs \<Rightarrow> ('i,'a) phrase" where
  "expand_rhs F (Terminal a) = atom_phrase a"
| "expand_rhs F (Call x) = F x"
| "expand_rhs F (Observe f) = Predict (\<lambda>v. expand_rhs F (f v))"
| "expand_rhs F (Cat p q) = (expand_rhs F p ;; expand_rhs F q)"
| "expand_rhs F (Alternative g p q) = Predict (\<lambda>v. if g v then expand_rhs F p else expand_rhs F q)"
| "expand_rhs F (Many R g p) = Repeat R g (expand_rhs F p)"

fun expand_rules :: "('v,'i,'a) rulebook \<Rightarrow> 'v \<Rightarrow> ('i,'a) phrase" where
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

primrec inline_rhs :: "('i,'a) phrase \<Rightarrow> ('v,'i,'a) rhs" where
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

datatype ('v,'i,'a) grammar = Grammar
  (multiplier: nat) (raw_lane: 'i) (raw_code: "scalar \<Rightarrow> 'a")
  (start_symbol: 'v) (productions: "('v,'i,'a) rulebook")

abbreviation start_phrase where "start_phrase G \<equiv> expand_rules (productions G) (start_symbol G)"

definition well_formed :: "('v,'i,'a) grammar \<Rightarrow> bool" where
  "well_formed G \<longleftrightarrow> 3 \<le> multiplier G \<and> inj (raw_code G) \<and> scoped (productions G) \<and>
    start_symbol G \<in> fst ` set (productions G)"

definition input_attributes :: "('v,'i,'a) grammar \<Rightarrow> source \<Rightarrow> ('i,'a) store" where
  "input_attributes G xs = (\<lambda>i. if i = raw_lane G then map (raw_code G) xs else [])"

definition meaning :: "('v,'i,'a) grammar \<Rightarrow> ('i,'a) translation" where
  "meaning G = rule_meaning (productions G) (start_symbol G)"

theorem start_expansion: "meaning G = derive (start_phrase G)"
  by (simp only: meaning_def expand_rules_correct[symmetric] comp_apply)

text \<open>The peak counts the initial raw input as well as every push. The
  scope check makes the default value of unbound symbols unobservable.\<close>

definition translates :: "('v,'i,'a) grammar \<Rightarrow> source \<Rightarrow> html \<Rightarrow> nat \<Rightarrow> bool" where
  "translates G xs ys b \<longleftrightarrow> well_formed G \<and>
    (\<exists>t k. meaning G (input_attributes G xs) ys t k \<and> b = max (length xs) k)"

definition generates :: "('v,'i,'a) grammar \<Rightarrow> source \<Rightarrow> html \<Rightarrow> bool" where
  "generates G xs ys \<longleftrightarrow> (\<exists>b. translates G xs ys b)"

text \<open>A certificate is a source-level obligation, not an assumption that
  any machine halts. Every input needs a derivation within the declared
  linear budget, reserving two endmarkers.\<close>

definition certified :: "('v,'i,'a) grammar \<Rightarrow> bool" where
  "certified G \<longleftrightarrow> well_formed G \<and> (\<forall>xs. \<exists>ys b. translates G xs ys b \<and>
     b + 2 \<le> multiplier G * (length xs + 1))"

end
