theory Grammar_Execution
  imports Evaluator_Correctness RTG.Grammar_Certification
begin

section \<open>Running a certified grammar\<close>

text \<open>A grammar is executed on an input word by evaluating its start phrase
  from the input attributes under the declared linear cap, which leaves room
  for both endmarkers. Soundness of the evaluator does not use the
  certificate. Totality and completeness do: the certificate provides a
  derivation within the cap for every input, and derivations are unique.\<close>

definition execute :: "('v,'i,'a,'inp,'out) grammar \<Rightarrow> 'inp list \<Rightarrow> 'out list option" where
  "execute G xs = (if well_formed G then
     (case evaluate (multiplier G * (length xs + 1) - 2) (start_phrase G) (input_attributes G xs) of
        Some (y, _, _) \<Rightarrow> Some y | None \<Rightarrow> None)
     else None)"

lemma execute_sound:
  assumes "execute G xs = Some ys"
  shows "generates G xs ys"
proof -
  from assms have ok: "well_formed G" unfolding execute_def by (auto split: if_splits)
  from assms ok obtain t b where
      run: "evaluate (multiplier G * (length xs + 1) - 2) (start_phrase G) (input_attributes G xs) =
        Some (ys, t, b)"
    unfolding execute_def by (auto split: option.splits prod.splits)
  from evaluate_sound(1)[OF run] have "derive (start_phrase G) (input_attributes G xs) ys t b" .
  then have "meaning G (input_attributes G xs) ys t b" by (simp add: start_expansion)
  then have "translates G xs ys (max (length xs) b)" unfolding translates_def using ok by blast
  then show ?thesis unfolding generates_def by blast
qed

lemma execute_complete:
  assumes cert: "certified G" and gen: "generates G xs ys"
  shows "execute G xs = Some ys"
proof -
  note ok = cert[unfolded certified_def, THEN conjunct1]
  let ?B = "multiplier G * (length xs + 1) - 2"
  from gen obtain b where tr: "translates G xs ys b" unfolding generates_def by blast
  from cert[unfolded certified_def] obtain zs c where
      tr': "translates G xs zs c" and cap: "c + 2 \<le> multiplier G * (length xs + 1)"
    by blast
  from translates_unique[OF tr tr'] have eq: "ys = zs" "b = c" by simp_all
  from tr obtain t k where run: "meaning G (input_attributes G xs) ys t k" and b: "b = max (length xs) k"
    unfolding translates_def by blast
  have bB: "b \<le> ?B" using cap eq(2) by simp
  have fit: "fits ?B (input_attributes G xs)"
    using b bB by (auto simp: fits_def input_attributes_def)
  have kB: "k \<le> ?B" using b bB by simp
  from run have "derive (start_phrase G) (input_attributes G xs) ys t k"
    by (simp add: start_expansion)
  from evaluate_complete[OF this fit kB] show ?thesis using ok unfolding execute_def by simp
qed

theorem execute_correct:
  assumes "certified G"
  shows "execute G xs = Some ys \<longleftrightarrow> generates G xs ys"
  using execute_sound execute_complete[OF assms] by blast

theorem execute_total:
  assumes cert: "certified G"
  shows "\<exists>ys. execute G xs = Some ys"
proof -
  from cert[unfolded certified_def] obtain ys b where "translates G xs ys b" by blast
  then have "generates G xs ys" unfolding generates_def by blast
  from execute_complete[OF cert this] show ?thesis by blast
qed

end
