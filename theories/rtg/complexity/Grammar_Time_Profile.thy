theory Grammar_Time_Profile
  imports Grammar_Compilation Script_Time
begin

section \<open>Static time profile of a source grammar\<close>

text \<open>Work at tape width zero and loop nesting are measured on the
  expanded start symbol. Each use of a nonterminal contributes at its
  call site. These bounds do not depend on the particular input.\<close>

primrec phrase_work :: "('i,'a,'out) phrase \<Rightarrow> nat" where
  "phrase_work Silent = 1"
| "phrase_work (Store i a) = 1"
| "phrase_work (Discard i) = 1"
| "phrase_work (Yield c) = 1"
| "phrase_work (p ;; q) = 1 + phrase_work p + phrase_work q"
| "phrase_work (Predict f) = 1 + Max (range (\<lambda>v. phrase_work (f v)))"
| "phrase_work (Repeat R g p) = 1 + (1 + phrase_work p)"

primrec phrase_nesting :: "('i,'a,'out) phrase \<Rightarrow> nat" where
  "phrase_nesting Silent = 0"
| "phrase_nesting (Store i a) = 0"
| "phrase_nesting (Discard i) = 0"
| "phrase_nesting (Yield c) = 0"
| "phrase_nesting (p ;; q) = max (phrase_nesting p) (phrase_nesting q)"
| "phrase_nesting (Predict f) = Max (range (\<lambda>v. phrase_nesting (f v)))"
| "phrase_nesting (Repeat R g p) = Suc (phrase_nesting p)"

definition grammar_work :: "('v,'i,'a,'inp,'out) grammar \<Rightarrow> nat" where
  "grammar_work G = phrase_work (start_phrase G)"

definition grammar_nesting :: "('v,'i,'a,'inp,'out) grammar \<Rightarrow> nat" where
  "grammar_nesting G = phrase_nesting (start_phrase G)"

definition grammar_degree :: "('v,'i,'a,'inp,'out) grammar \<Rightarrow> nat" where
  "grammar_degree G = Suc (grammar_nesting G)"

definition grammar_coefficient :: "('v,'i,'a,'inp,'out) grammar \<Rightarrow> nat" where
  "grammar_coefficient G = (2 + grammar_work G) * (2 * multiplier G + 3) ^ grammar_degree G"

lemma lower_work: "work 0 (lower p) = phrase_work p"
  by (induction p) simp_all

lemma lower_nesting: "nesting (lower p) = phrase_nesting p"
  by (induction p) simp_all

lemma degree_compile: "time_degree (compile_grammar G) = grammar_degree G"
  by (simp add: time_degree_def grammar_degree_def grammar_nesting_def compile_grammar_def
      lower_nesting)

lemma coefficient_compile: "time_coefficient (compile_grammar G) = grammar_coefficient G"
  by (simp add: time_coefficient_def grammar_coefficient_def grammar_work_def compile_grammar_def
      lower_work degree_compile[unfolded compile_grammar_def] grammar_degree_def
      grammar_nesting_def lower_nesting)

end
