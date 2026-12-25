theory Grammar_Resources
  imports Grammar_Time_Profile
begin

section \<open>Cost of the constructed local machine\<close>

text \<open>A cell is a column of the fixed tracks. The two endmarkers count
  towards space; the write-only stream does not. Even before proving
  totality, the space invariant applies to every reachable configuration.\<close>

lemma compilation_factor: "factor (compile_grammar G) = multiplier G"
  by (simp add: compile_grammar_def)

theorem grammar_space:
  fixes G :: "('v,'i::finite,'a::finite,'inp,'out::finite) grammar"
  assumes ok: "well_formed G"
    and run: "reachL (local_table (compile_grammar G)) (initial (compile_grammar G) xs) t"
  shows "alphabet_ok (controls (compile_grammar G)) UNIV UNIV t"
    and "tape_size t = multiplier G * (length xs + 1)"
  using reachable_bounds[OF proper_compilation[OF ok] run] by (simp_all only: compilation_factor)

text \<open>The bound is in local transitions from the raw input, including
  normalization, sweeps, output instructions and the accepting step.
  Its constants are computed from the grammar alone.\<close>

theorem grammar_time:
  fixes G :: "('v,'i::finite,'a::finite,'inp,'out::finite) grammar"
  assumes cert: "certified G" and deriv: "generates G xs ys"
  defines "M \<equiv> compile_grammar G"
  obtains m z where
    "m \<le> grammar_coefficient G * (length xs + 1) ^ grammar_degree G"
    "stepsL (local_table M) m (initial M xs) z"
    "control z = Accept" "stepL (local_table M) z = None" "result z = ys"
proof -
  note ok = proper_compilation[OF certified_well_formed[OF cert]]
  show thesis
    by (rule certified_run[OF cert deriv], erule runs_polynomial_time[OF ok])
      (rule that[unfolded M_def], simp_all only: degree_compile coefficient_compile)
qed

text \<open>One construction, with a fixed finite table and fixed resource
  bounds, works for all inputs of a certified grammar.\<close>

theorem grammar_resources:
  fixes G :: "('v,'i::finite,'a::finite,'inp,'out::finite) grammar"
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

section \<open>Output growth by repetition depth\<close>

text \<open>Only a dispatch can emit an output symbol. Counting those dispatches rather
  than the local transitions removes one power of the input length.\<close>

lemma output_remaining:
  fixes p :: "('i::finite,'a::finite,'out) script"
  assumes run: "runs n p s ys t" and fit: "fits n s"
  shows "length ys \<le> remaining n p s"
  using run fit
proof (induction rule: runs.induct)
  case (seq a s u t b v w)
  have mid: "fits n t" by (rule effects_fits[OF script_effects[OF seq.hyps(1)] seq.prems])
  show ?case using seq.IH(1)[OF seq.prems] seq.IH(2)[OF mid]
      remaining_seq[OF seq.prems mid, of a b] by (simp only: length_append; linarith)
next
  case (inspect f s u t)
  show ?case using inspect.IH[OF inspect.prems] remaining_inspect[where f=f, OF inspect.prems] by linarith
next
  case (more g s a u t R v w)
  have mid: "fits n t" by (rule effects_fits[OF script_effects[OF more.hyps(2)] more.prems])
  have credit: "1 + (remaining n a s + remaining n (Loop R g a) t) \<le> remaining n (Loop R g a) s"
    by (rule remaining_loop[where g=g and s=s, OF more.hyps(1) more.prems mid more.hyps(4)])
  show ?case using credit more.IH(1)[OF more.prems] more.IH(2)[OF mid]
    by (simp only: length_append; linarith)
qed simp_all

theorem grammar_output_bound:
  fixes G :: "('v,'i::finite,'a::finite,'inp,'out::finite) grammar"
  assumes cert: "certified G" and out: "generates G xs ys"
  shows "length ys \<le> grammar_work G * (2 * multiplier G * (length xs + 1)) ^ grammar_nesting G"
proof -
  let ?M = "compile_grammar G"
  let ?n = "capacity ?M xs"
  note ok = proper_compilation[OF certified_well_formed[OF cert]]
  obtain t where run: "runs ?n (body ?M) (raw_store ?M xs) ys t"
    by (rule certified_run[OF cert out])
  have width: "2 * ?n + 1 \<le> 2 * multiplier G * (length xs + 1)"
    using capacity_room[OF ok, of xs] unfolding capacity_def compilation_factor by (simp only: mult.assoc; linarith)
  have depth: "nesting (body ?M) = grammar_nesting G"
    by (simp add: compile_grammar_def grammar_nesting_def lower_nesting)
  have "length ys \<le> work ?n (body ?M)"
    by (rule order_trans[OF output_remaining[OF run raw_fits[OF ok]] remaining_bound[OF raw_fits[OF ok]]])
  also have "\<dots> \<le> work 0 (body ?M) * (2 * ?n + 1) ^ grammar_nesting G"
    by (rule work_polynomial) (simp only: depth order_refl)
  also have "\<dots> \<le> work 0 (body ?M) * (2 * multiplier G * (length xs + 1)) ^ grammar_nesting G"
    by (rule mult_left_mono, rule power_mono[OF width]) simp_all
  finally show ?thesis by (simp add: compile_grammar_def lower_work grammar_work_def)
qed

text \<open>This lower bound is about descriptions: no certified grammar of
  depth zero or one can have quadratic growth along a linear-size family.\<close>

theorem quadratic_depth:
  fixes G :: "('v,'i::finite,'a::finite,'inp,'out::finite) grammar" and a :: nat
  assumes cert: "certified G"
    and family: "\<And>m. 0 < m \<Longrightarrow> \<exists>xs ys. generates G xs ys \<and> length xs + 1 \<le> a * m \<and> m * m \<le> length ys"
  shows "2 \<le> grammar_nesting G"
proof (rule ccontr)
  assume "\<not> 2 \<le> grammar_nesting G"
  then have shallow: "grammar_nesting G \<le> 1" by simp
  let ?c = "grammar_work G * (2 * multiplier G) * a"
  let ?m = "Suc ?c"
  obtain xs ys where out: "generates G xs ys" and small: "length xs + 1 \<le> a * ?m"
    and large: "?m * ?m \<le> length ys" using family[of ?m] by auto
  have pos: "1 \<le> 2 * multiplier G * (length xs + 1)"
    using certified_well_formed[OF cert] by (simp add: well_formed_def)
  have "?m * ?m \<le> grammar_work G * (2 * multiplier G * (length xs + 1)) ^ grammar_nesting G"
    using order_trans[OF large grammar_output_bound[OF cert out]] .
  also have "\<dots> \<le> grammar_work G * (2 * multiplier G * (length xs + 1)) ^ 1"
    by (rule mult_left_mono[OF power_increasing[OF shallow pos]]) simp
  also have "\<dots> \<le> ?c * ?m"
    using mult_left_mono[OF small, of "grammar_work G * (2 * multiplier G)"]
    by (simp only: power_one_right mult.assoc)
  finally show False by simp
qed

end
