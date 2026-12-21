theory CM_Tape_Run
  imports CM_Tape_Control
begin

section \<open>Endmarked input and acceptance\<close>

text \<open>The capacity multiplier includes the two endmarkers. The raw input
  has one scalar per interior column on one track. Every other field,
  including all spare columns, starts blank.\<close>

datatype ('i,'a) transducer = Transducer
    (factor: nat) (input_track: 'i) (line_track: 'i)
    (inject_raw: "scalar \<Rightarrow> 'a") (extract_raw: "'a \<Rightarrow> scalar")
    (inject_line: "line_token \<Rightarrow> 'a") (body: "('i,'a) script")

definition capacity :: "('i,'a) transducer \<Rightarrow> source \<Rightarrow> nat" where
  "capacity M xs = factor M * (length xs + 1) - 2"

definition proper :: "('i,'a) transducer \<Rightarrow> bool" where
  "proper M \<longleftrightarrow> 3 \<le> factor M \<and> input_track M \<noteq> line_track M \<and>
       (\<forall>c. extract_raw M (inject_raw M c) = c) \<and> inj (inject_line M)"

definition raw_store :: "('i,'a) transducer \<Rightarrow> source \<Rightarrow> ('i,'a) store" where
  "raw_store M xs i = (if i = input_track M then map (inject_raw M) xs else [])"

definition line_store :: "('i,'a) transducer \<Rightarrow> line_token list \<Rightarrow> ('i,'a) store" where
  "line_store M ls i = (if i = line_track M then rev (map (inject_line M) ls) else [])"

definition code_of :: "('i,'a) transducer \<Rightarrow> (('i,'a) location,'i,'a) program" where
  "code_of M = norm_pass (input_track M) (line_track M) (inject_raw M) (extract_raw M)
      (inject_line M) [body M] dispatch"

abbreviation local_table where "local_table M \<equiv> sweep (code_of M)"
abbreviation controls where "controls M \<equiv> lift_states (locations (body M))"

definition initial :: "('i,'a) transducer \<Rightarrow> source \<Rightarrow> (('i,'a) location,'i,'a) machine_config" where
  "initial M xs = boot (capacity M xs) (Inl (Scan AtStart)) (raw_store M xs)"

definition computes :: "('i,'a) transducer \<Rightarrow> source \<Rightarrow> html \<Rightarrow> bool" where
  "computes M xs ys \<longleftrightarrow> (\<exists>t. reachL (local_table M) (initial M xs) t \<and>
    control t = Accept \<and> stepL (local_table M) t = None \<and> result t = ys)"

lemma capacity_room: "proper M \<Longrightarrow> length xs + 1 \<le> capacity M xs"
proof -
  assume "proper M"
  then have "3 * (length xs + 1) \<le> factor M * (length xs + 1)"
    by (intro mult_right_mono) (simp_all add: proper_def)
  then have "length xs + 1 + 2 \<le> factor M * (length xs + 1)"
    by (rule order_trans[rotated]) simp
  then have "length xs + 1 + 2 - 2 \<le> factor M * (length xs + 1) - 2"
    by (rule diff_le_mono)
  then show ?thesis by (simp add: capacity_def)
qed

lemma raw_fits: "proper M \<Longrightarrow> fits (capacity M xs) (raw_store M xs)"
  using capacity_room[of M xs] by (auto simp: fits_def raw_store_def)

lemma raw_column:
  "row (raw_store M xs) j i =
   (if i = input_track M \<and> j < length xs then Some (inject_raw M (xs ! j)) else None)"
  by (auto simp: row_def raw_store_def)

lemma initial_alphabet: "alphabet_ok (controls M) UNIV UNIV (initial M xs)"
  by (simp add: initial_def boot_def locations_def)

lemma machine_finite:
  fixes M :: "('i::finite,'a::finite) transducer"
  shows "finite_control (controls M) UNIV UNIV (local_table M)"
  unfolding code_of_def by (rule compiled_finite_control[OF locations_finite normalized_closed])

lemma machine_table_finite:
  fixes M :: "('i::finite,'a::finite) transducer"
  shows "finite (finite_table (controls M) UNIV (local_table M))"
  by (rule local_table_finite[OF machine_finite])

theorem reachable_bounds:
  fixes M :: "('i::finite,'a::finite) transducer"
  assumes ok: "proper M" and run: "reachL (local_table M) (initial M xs) t"
  shows "alphabet_ok (controls M) UNIV UNIV t"
    and "tape_size t = factor M * (length xs + 1)"
proof -
  show "alphabet_ok (controls M) UNIV UNIV t"
    by (rule local_alphabet_invariant[OF run machine_finite initial_alphabet])
  show "tape_size t = factor M * (length xs + 1)"
    using boot_space[OF run[unfolded initial_def]] capacity_room[OF ok, of xs]
    unfolding capacity_def by linarith
qed

lemma computes_unique:
  "computes M xs ys \<Longrightarrow> computes M xs zs \<Longrightarrow> ys = zs"
  unfolding computes_def using sweep_accept_result_unique by blast

lemma prepared_store:
  "(raw_store M xs)(input_track M := [], line_track M := rev (map (inject_line M) ls)) = line_store M ls"
  by (auto simp: fun_eq_iff raw_store_def line_store_def)

theorem compile_run:
  assumes ok: "proper M"
    and run: "runs (capacity M xs) (body M) (line_store M (line_tokens xs)) ys t"
  shows "computes M xs ys"
proof -
  have room: "length xs + 1 \<le> capacity M xs" by (rule capacity_room[OF ok])
  have pos: "0 < capacity M xs" using room by simp
  have ex: "executes (capacity M xs) (code_of M) (Inl (Scan AtStart)) (raw_store M xs) ys"
    unfolding code_of_def
    by (rule norm_pass_executes_fresh[where xs=xs])
       (use ok room effects_executes[OF script_effects[OF run]] in
           \<open>auto simp: proper_def raw_store_def prepared_store\<close>)
  from sweep_halts[OF ex pos raw_fits[OF ok]] obtain s where
    endrun: "reachL (local_table M) (initial M xs) (at_front (capacity M xs) Accept s (rev ys))"
    unfolding initial_def by blast
  show ?thesis unfolding computes_def by (rule exI[of _ "at_front (capacity M xs) Accept s (rev ys)"]) (simp add: endrun)
qed

end
