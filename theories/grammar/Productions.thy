theory Productions
  imports Attributes Tokens
begin

section \<open>Deterministic transducer grammars with ranked repetition\<close>

text \<open>Named productions are typed HOL equations. References to other
  productions are resolved by ordinary application; an unbound name or a
  cyclic definition is not a grammar term. Only guarded repetition can
  recur on the input. Its rank witnesses progress on continuing iterations.\<close>

datatype ('i,'a) phrase =
    Silent | Store 'i 'a | Discard 'i | Yield scalar
  | Follow "('i,'a) phrase" "('i,'a) phrase" (infixr \<open>;;\<close> 60)
  | Predict "('i,'a) tops \<Rightarrow> ('i,'a) phrase"
  | Repeat "'i loop_rank" "('i,'a) tops \<Rightarrow> bool" "('i,'a) phrase"

datatype ('v,'i,'a) grammar = Grammar
  (multiplier: nat) (raw_lane: 'i) (token_lane: 'i)
  (raw_code: "scalar \<Rightarrow> 'a") (raw_decode: "'a \<Rightarrow> scalar") (token_code: "line_token \<Rightarrow> 'a")
  (start_symbol: 'v) (productions: "'v \<Rightarrow> ('i,'a) phrase")

abbreviation start_phrase where "start_phrase G \<equiv> productions G (start_symbol G)"

definition well_formed :: "('v,'i,'a) grammar \<Rightarrow> bool" where
  "well_formed G \<longleftrightarrow> 3 \<le> multiplier G \<and> raw_lane G \<noteq> token_lane G \<and> (\<forall>c. raw_decode G (raw_code G c) = c) \<and>
    inj (token_code G)"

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

section \<open>The raw input production\<close>

text \<open>Start with raw scalars and empty attributes. A CR consumes an
  immediately following LF in the same turn. The final prediction adds a
  boundary only after a nonempty unterminated line. This prefix uses the
  same grammar operations as all subsequent productions.\<close>

definition input_attributes :: "('v,'i,'a) grammar \<Rightarrow> source \<Rightarrow> ('i,'a) store" where
  "input_attributes G xs = (\<lambda>i. if i = raw_lane G then map (raw_code G) xs else [])"

definition input_token :: "scalar \<Rightarrow> line_token" where
  "input_token c = (if point c = 13 \<or> point c = 10 then LineEnd else UnitChar (scan_char c))"

definition lexical_step :: "('v,'i,'a) grammar \<Rightarrow> ('i,'a) phrase" where
  "lexical_step G = Predict (\<lambda>v. case v (raw_lane G) of None \<Rightarrow> Silent | Some a \<Rightarrow>
      let c = raw_decode G a in
        Discard (raw_lane G) ;;
        Predict (\<lambda>w. if point c = 13 \<and> map_option (point \<circ> raw_decode G) (w (raw_lane G)) = Some 10
          then Discard (raw_lane G) else Silent) ;;
        Store (token_lane G) (token_code G (input_token c)))"

definition lexical_end :: "('v,'i,'a) grammar \<Rightarrow> ('i,'a) phrase" where
  "lexical_end G = Predict (\<lambda>v. case v (token_lane G) of None \<Rightarrow> Silent | Some a \<Rightarrow>
     if a = token_code G LineEnd then Silent else Store (token_lane G) (token_code G LineEnd))"

definition lexical :: "('v,'i,'a) grammar \<Rightarrow> ('i,'a) phrase" where
  "lexical G = (Repeat (Consume (raw_lane G)) (\<lambda>v. v (raw_lane G) \<noteq> None) (lexical_step G) ;;
    lexical_end G)"

definition entry :: "('v,'i,'a) grammar \<Rightarrow> ('i,'a) phrase" where
  "entry G = (lexical G ;; start_phrase G)"

section \<open>Translation of a complete input\<close>

definition meaning :: "('v,'i,'a) grammar \<Rightarrow> ('i,'a) translation" where
  "meaning G = derive (entry G)"

text \<open>The peak counts the initial raw input as well as every push,
  including those of the lexical production.\<close>

definition translates :: "('v,'i,'a) grammar \<Rightarrow> source \<Rightarrow> html \<Rightarrow> nat \<Rightarrow> bool" where
  "translates G xs ys b \<longleftrightarrow> (\<exists>t k. meaning G (input_attributes G xs) ys t k \<and> b = max (length xs) k)"

definition generates :: "('v,'i,'a) grammar \<Rightarrow> source \<Rightarrow> html \<Rightarrow> bool" where
  "generates G xs ys \<longleftrightarrow> (\<exists>b. translates G xs ys b)"

text \<open>A certificate is a source-level obligation, not an assumption that
  any machine halts. Every input needs a derivation within the declared
  linear budget, reserving two endmarkers.\<close>

definition certified :: "('v,'i,'a) grammar \<Rightarrow> bool" where
  "certified G \<longleftrightarrow> well_formed G \<and> (\<forall>xs. \<exists>ys b. translates G xs ys b \<and>
     b + 2 \<le> multiplier G * (length xs + 1))"

end
