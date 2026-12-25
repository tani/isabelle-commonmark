theory RTG
  imports RTG.Grammar_Resources RTG.Grammar_Contracts RTG.Well_Formedness_Code RTG.Optimized_Evaluation
begin

section \<open>From a ranked grammar to a local transducer\<close>

text \<open>A column initially has just one occupied lane. The machine model
  loads the input pointwise; in particular no attribute evaluation is
  hidden in its input encoding.\<close>

definition column_of where
 "column_of M x = Column (\<lambda>i. if i=input_track M then Some (inject_raw M x) else None)"
definition spare where
 "spare M n = replicate (factor M * (n+1) - 2 - n) (Column (\<lambda>_. None)) @ [RightEnd]"

lemma raw_layout:
 assumes h: "proper M"
 shows "initial M = raw LeftEnd (Start [body M]) (column_of M) (spare M)"
proof (rule ext)
 fix x
 have l: "length x \<le> capacity M x" using capacity_room[OF h, of x] by simp
 have eq: "cols (capacity M x) (raw_store M x) =
  map (column_of M) x @ replicate (capacity M x - length x) (Column (\<lambda>_. None))"
   apply (rule nth_equalityI)
    using l apply simp
   subgoal for i by (cases "i<length x") (auto simp: cols_def nth_append column_of_def fun_eq_iff raw_column)
   done
 show "initial M x = raw LeftEnd (Start [body M]) (column_of M) (spare M) x"
   unfolding initial_def boot_def raw_def eq by (simp add: spare_def capacity_def)
qed

definition as_lbt where
  "as_lbt M = LBT (controls M) (Start [body M]) {Accept} (local_table M)
    (factor M) LeftEnd RightEnd (Column (\<lambda>_. None)) (column_of M)"

lemma as_lbt_initial:
  "proper M \<Longrightarrow> initialL (as_lbt M) = initial M"
  by (simp add: raw_layout initialL_def raw_def as_lbt_def paddingL_def spare_def fun_eq_iff)

lemma as_lbt_valid:
  fixes M :: "('i::finite,'a::finite,'inp,'out::finite) transducer"
  assumes ok: "proper M"
  shows "validL (as_lbt M)"
proof -
  have inj: "inj (inject_raw M)" using ok by (simp add: proper_def)
  have code: "inj (column_of M)"
  proof (rule injI)
    fix x y assume "column_of M x = column_of M y"
    then have eq: "(\<lambda>i. if i=input_track M then Some (inject_raw M x) else None) =
       (\<lambda>i. if i=input_track M then Some (inject_raw M y) else None)"
      by (simp only: column_of_def tape_cell.inject)
    from fun_cong[OF eq, of "input_track M"] have "inject_raw M x = inject_raw M y" by simp
    then show "x = y" by (rule injD[OF inj])
  qed
  have start: "Start [body M] \<in> controls M" by (simp add: controls_def body_address)
  show ?thesis using ok code start machine_finite[of M]
    by (simp add: validL_def as_lbt_def proper_def; linarith)
qed

lemma as_lbt_computes:
  assumes "proper M"
  shows "computesL (as_lbt M) x y \<longleftrightarrow> computes M x y"
  unfolding computesL_def acceptingL_def as_lbt_initial[OF assms] computes_def
  by (simp add: as_lbt_def)

theorem certified_compilation:
  fixes G :: "('v,'i::finite,'a::finite,'inp,'out::finite) grammar"
  assumes cert: "certified G"
  shows "validL (as_lbt (compile_grammar G))"
    and "computesL (as_lbt (compile_grammar G)) = generates G"
proof -
  note ok = proper_compilation[OF certified_well_formed[OF cert]]
  show "validL (as_lbt (compile_grammar G))" by (rule as_lbt_valid[OF ok])
  show "computesL (as_lbt (compile_grammar G)) = generates G"
    by (intro ext) (simp only: as_lbt_computes[OF ok] compile_correct[OF cert])
qed

theorem interpreter_compiler_agreement:
  fixes G :: "('v,'i::finite,'a::finite,'inp,'out::finite) grammar"
  assumes cert: "certified G"
  shows "execute G x = Some y \<longleftrightarrow> computesL (as_lbt (compile_grammar G)) x y"
  by (simp only: execute_correct[OF cert] certified_compilation(2)[OF cert])

end
