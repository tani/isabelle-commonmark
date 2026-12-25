theory Phrase_Semantics
  imports Stack_Attributes
begin

section \<open>Deterministic transducer grammars with ranked repetition\<close>

datatype ('i,'a,'out) phrase =
    Silent | Store 'i 'a | Discard 'i | Yield 'out
  | Follow "('i,'a,'out) phrase" "('i,'a,'out) phrase" (infixr \<open>;;\<close> 60)
  | Predict "('i,'a) tops \<Rightarrow> ('i,'a,'out) phrase"
  | Repeat "'i loop_rank" "('i,'a) tops \<Rightarrow> bool" "('i,'a,'out) phrase"

section \<open>Derivations and their space demand\<close>

text \<open>The semantic judgement relates an inherited store to an output
  word, a synthesized store and a natural number. The number is the
  greatest height written by a push, or zero if there is no push. Neither
  the tape capacity nor the compiled code occurs in these rules.\<close>

type_synonym ('i,'a,'out) translation =
  "('i,'a) store \<Rightarrow> 'out list \<Rightarrow> ('i,'a) store \<Rightarrow> nat \<Rightarrow> bool"

inductive iterate_rule :: "'i loop_rank \<Rightarrow> (('i,'a) tops \<Rightarrow> bool) \<Rightarrow>
    ('i,'a,'out) translation \<Rightarrow> ('i,'a,'out) translation" for R g A where
  exit: "\<not> g (peek s) \<Longrightarrow> iterate_rule R g A s [] s 0"
| step: "g (peek s) \<Longrightarrow> A s u t k \<Longrightarrow> iterate_rule R g A t v w l \<Longrightarrow>
    (g (peek t) \<Longrightarrow> decreases R s t) \<Longrightarrow> iterate_rule R g A s (u @ v) w (max k l)"

primrec derive :: "('i,'a,'out) phrase \<Rightarrow> ('i,'a,'out) translation" where
  "derive Silent = (\<lambda>s y t b. y = [] \<and> t = s \<and> b = 0)"
| "derive (Store i a) = (\<lambda>s y t b. y = [] \<and> t = s(i := a # s i) \<and> b = Suc (length (s i)))"
| "derive (Discard i) = (\<lambda>s y t b. y = [] \<and> s i \<noteq> [] \<and> t = s(i := tl (s i)) \<and> b = 0)"
| "derive (Yield c) = (\<lambda>s y t b. y = [c] \<and> t = s \<and> b = 0)"
| "derive (Follow p q) = (\<lambda>s y t b. \<exists>u v r k l. derive p s u r k \<and> derive q r v t l \<and>
      y = u @ v \<and> b = max k l)"
| "derive (Predict f) = (\<lambda>s. derive (f (peek s)) s)"
| "derive (Repeat R g p) = iterate_rule R g (derive p)"

end
