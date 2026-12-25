theory Grammar_Certification
  imports Bounded_Derivations Translation_Uniqueness Rulebook_Equations
begin

section \<open>Certified grammars\<close>

text \<open>A certificate is a source-level obligation, not an assumption that
  any machine halts. Every input needs a derivation within the declared
  linear budget, reserving two endmarkers.\<close>

definition certified :: "('v,'i,'a,'inp,'out) grammar \<Rightarrow> bool" where
  "certified G \<longleftrightarrow> well_formed G \<and> (\<forall>xs. \<exists>ys b. translates G xs ys b \<and>
     b + 2 \<le> multiplier G * (length xs + 1))"

section \<open>Transductions from the original input word\<close>

text \<open>The unbounded translation of a grammar is the value at the start symbol of
  the least, and for scoped rulebooks the unique, solution of its equations. The
  bounded derivation calculus agrees with the peak judgement.\<close>

lemma solution_start:
  assumes ok: "well_formed G" and sol: "satisfies E (productions G)"
  shows "E (start_symbol G) = meaning G"
  unfolding meaning_def by (rule rule_meaning_unique[OF _ sol]) (use ok in \<open>simp_all add: well_formed_def\<close>)

theorem translates_iff_solution:
  assumes ok: "well_formed G"
  shows "translates G xs ys b \<longleftrightarrow> (\<exists>E t k. satisfies E (productions G) \<and>
      E (start_symbol G) (input_attributes G xs) ys t k \<and> b = max (length xs) k)"
proof -
  have sat: "satisfies (rule_meaning (productions G)) (productions G)"
    by (rule rule_meaning_satisfies) (use ok in \<open>simp add: well_formed_def\<close>)
  show ?thesis unfolding translates_def
    using ok solution_start[OF ok] sat unfolding meaning_def by metis
qed

lemma translates_within:
  assumes ok: "well_formed G" and room: "length xs \<le> n"
  shows "(\<exists>b. translates G xs ys b \<and> b \<le> n) \<longleftrightarrow> (\<exists>t. derives n (start_phrase G) (input_attributes G xs) ys t)"
  unfolding translates_def start_expansion derives_iff using ok room by (metis max.bounded_iff)

theorem derives_start_iff_solution:
  assumes ok: "well_formed G"
  shows "(\<exists>t. derives n (start_phrase G) (input_attributes G xs) ys t) \<longleftrightarrow>
    (\<exists>E t k. satisfies E (productions G) \<and> E (start_symbol G) (input_attributes G xs) ys t k \<and> k \<le> n)"
proof -
  have sat: "satisfies (rule_meaning (productions G)) (productions G)"
    by (rule rule_meaning_satisfies) (use ok in \<open>simp add: well_formed_def\<close>)
  show ?thesis unfolding derives_iff start_expansion[symmetric]
    using solution_start[OF ok] sat unfolding meaning_def by metis
qed

end
