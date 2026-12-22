theory Resources
  imports Profile
begin

section \<open>Cost of the constructed local machine\<close>

text \<open>A cell is a column of the fixed tracks. The two endmarkers count
  towards space; the write-only stream does not. Even before proving
  totality, the space invariant applies to every reachable configuration.\<close>

lemma compilation_factor: "factor (compile_grammar G) = multiplier G"
  by (simp add: compile_grammar_def)

theorem grammar_space:
  fixes G :: "('v,'i::finite,'a::finite) grammar"
  assumes ok: "well_formed G"
    and run: "reachL (local_table (compile_grammar G)) (initial (compile_grammar G) xs) t"
  shows "alphabet_ok (controls (compile_grammar G)) UNIV UNIV t"
    and "tape_size t = multiplier G * (length xs + 1)"
  using reachable_bounds[OF proper_compilation[OF ok] run] by (simp_all only: compilation_factor)

text \<open>The bound is in local transitions from the raw input, including
  normalization, sweeps, output instructions and the accepting step.
  Its constants are computed from the grammar alone.\<close>

theorem grammar_time:
  fixes G :: "('v,'i::finite,'a::finite) grammar"
  assumes cert: "certified G" and deriv: "generates G xs ys"
  defines "M \<equiv> compile_grammar G"
  obtains m z where
    "m \<le> grammar_coefficient G * (length xs + 1) ^ grammar_degree G"
    "stepsL (local_table M) m (initial M xs) z"
    "control z = Accept" "stepL (local_table M) z = None" "result z = ys"
proof -
  note ok = proper_compilation[OF certified_well_formed[OF cert]]
  show thesis
    by (rule certified_run[OF cert deriv], erule compile_polynomial[OF ok])
      (rule that[unfolded M_def], simp_all only: degree_compile coefficient_compile)
qed

text \<open>One construction, with a fixed finite table and fixed resource
  bounds, works for all inputs of a certified grammar.\<close>

theorem grammar_resources:
  fixes G :: "('v,'i::finite,'a::finite) grammar"
  assumes cert: "certified G"
  defines "M \<equiv> compile_grammar G"
  shows "proper M \<and> factor M = multiplier G \<and>
    finite_control (controls M) UNIV UNIV (local_table M) \<and>
    finite (finite_table (controls M) UNIV (local_table M)) \<and>
    (\<forall>xs t. reachL (local_table M) (initial M xs) t \<longrightarrow>
       alphabet_ok (controls M) UNIV UNIV t \<and> tape_size t = multiplier G * (length xs + 1)) \<and>
    (\<forall>xs. \<exists>m z. m \<le> grammar_coefficient G * (length xs + 1) ^ grammar_degree G \<and>
       stepsL (local_table M) m (initial M xs) z \<and> control z = Accept \<and>
       stepL (local_table M) z = None \<and> generates G xs (result z)) \<and>
    (\<forall>xs ys. computes M xs ys \<longleftrightarrow> generates G xs ys)"
proof -
  note ok = certified_well_formed[OF cert]
  have timed: "\<exists>m z. m \<le> grammar_coefficient G * (length xs + 1) ^ grammar_degree G \<and>
      stepsL (local_table M) m (initial M xs) z \<and> control z = Accept \<and>
      stepL (local_table M) z = None \<and> generates G xs (result z)" for xs
  proof -
    obtain ys where deriv: "generates G xs ys" using cert unfolding certified_def generates_def by blast
    show ?thesis unfolding M_def by (rule grammar_time[OF cert deriv]) (use deriv in blast)
  qed
  show ?thesis unfolding M_def
    by (intro conjI allI impI proper_compilation[OF ok] compilation_factor machine_finite
      machine_table_finite timed[unfolded M_def] compile_correct[OF cert] grammar_space[OF ok]) assumption+
qed

end
