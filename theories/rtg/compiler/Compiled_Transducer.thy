theory Compiled_Transducer
  imports Script_Control_Graphs
begin

section \<open>Endmarked input and acceptance\<close>

text \<open>The capacity multiplier includes the two endmarkers. The raw input
  has one input symbol per interior column on one track. Every other field,
  including all spare columns, starts blank. The finite control is the
  dispatch of the body script, started at the address of the body alone;
  nothing is prepared before the body runs.\<close>

datatype ('i,'a,'inp,'out) transducer = Transducer
    (factor: nat) (input_track: 'i) (inject_raw: "'inp \<Rightarrow> 'a") (body: "('i,'a,'out) script")

definition capacity :: "('i,'a,'inp,'out) transducer \<Rightarrow> 'inp list \<Rightarrow> nat" where
  "capacity M xs = factor M * (length xs + 1) - 2"

definition proper :: "('i,'a,'inp,'out) transducer \<Rightarrow> bool" where
  "proper M \<longleftrightarrow> 3 \<le> factor M \<and> inj (inject_raw M)"

definition raw_store :: "('i,'a,'inp,'out) transducer \<Rightarrow> 'inp list \<Rightarrow> ('i,'a) store" where
  "raw_store M xs i = (if i = input_track M then map (inject_raw M) xs else [])"

text \<open>The table is the sweep compilation of the dispatch on addresses of
  the body. It is a definition over the transducer, so that its type
  and its meaning are determined by the transducer and not by context.\<close>

definition local_table :: "('i,'a,'inp,'out) transducer \<Rightarrow>
    ((('i,'a,'out) pc,'i,'a) sweep_state, ('i,'a) tape_cell, 'out) transition" where
  "local_table M = sweep dispatch"

definition controls :: "('i,'a,'inp,'out) transducer \<Rightarrow> (('i,'a,'out) pc,'i,'a) sweep_state set" where
  "controls M = lift_states (addresses (body M))"

definition initial :: "('i,'a,'inp,'out) transducer \<Rightarrow> 'inp list \<Rightarrow> (('i,'a,'out) pc,'i,'a,'out) machine_config" where
  "initial M xs = boot (capacity M xs) [body M] (raw_store M xs)"

definition computes :: "('i,'a,'inp,'out) transducer \<Rightarrow> 'inp list \<Rightarrow> 'out list \<Rightarrow> bool" where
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

lemma body_address: "[body M] \<in> addresses (body M)"
  by (simp add: addresses_def graph_entry)

lemma initial_alphabet: "alphabet_ok (controls M) UNIV UNIV (initial M xs)"
  by (simp add: initial_def boot_def controls_def body_address)

lemma machine_finite:
  fixes M :: "('i::finite,'a::finite,'inp,'out::finite) transducer"
  shows "finite_control (controls M) UNIV UNIV (local_table M)"
  unfolding controls_def local_table_def
  by (rule compiled_finite_control[OF addresses_finite dispatch_closed])

lemma machine_table_finite:
  fixes M :: "('i::finite,'a::finite,'inp,'out::finite) transducer"
  shows "finite (finite_table (controls M) UNIV (local_table M))"
  by (rule local_table_finite[OF machine_finite])

theorem reachable_bounds:
  fixes M :: "('i::finite,'a::finite,'inp,'out::finite) transducer"
  assumes ok: "proper M" and run: "reachL (local_table M) (initial M xs) t"
  shows "alphabet_ok (controls M) UNIV UNIV t"
    and "tape_size t = factor M * (length xs + 1)"
proof -
  show "alphabet_ok (controls M) UNIV UNIV t"
    by (rule local_alphabet_invariant[OF run machine_finite initial_alphabet])
  show "tape_size t = factor M * (length xs + 1)"
    using boot_space[OF run[unfolded initial_def local_table_def]] capacity_room[OF ok, of xs]
    unfolding capacity_def by linarith
qed

lemma computes_unique:
  "computes M xs ys \<Longrightarrow> computes M xs zs \<Longrightarrow> ys = zs"
  unfolding computes_def local_table_def using sweep_accept_result_unique by blast

theorem runs_computes:
  assumes ok: "proper M"
    and run: "runs (capacity M xs) (body M) (raw_store M xs) ys t"
  shows "computes M xs ys"
proof -
  have room: "length xs + 1 \<le> capacity M xs" by (rule capacity_room[OF ok])
  have pos: "0 < capacity M xs" using room by simp
  have ex: "executes (capacity M xs) dispatch [body M] (raw_store M xs) ys"
    by (rule effects_executes[OF script_effects[OF run]])
  from sweep_halts[OF ex pos raw_fits[OF ok]] obtain s where
    endrun: "reachL (sweep dispatch) (boot (capacity M xs) [body M] (raw_store M xs))
      (at_front (capacity M xs) Accept s (rev ys))" by blast
  show ?thesis unfolding computes_def local_table_def initial_def
    by (rule exI[of _ "at_front (capacity M xs) Accept s (rev ys)"]) (simp add: endrun)
qed

end
