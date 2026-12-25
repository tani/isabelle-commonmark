theory Index_Set_Reductions imports Effective_Selection begin

section \<open>Summary for a single coded table\<close>
text \<open>Each pair consists of a counter instruction list and a finite
mask of reporting addresses. In particular these reductions do not ask for
an arbitrary function on infinite stores as input.\<close>

definition listed where "listed a = codeC (fst (prod_decode a))"
definition emitsC where "emitsC a pc = (pc \<in> set_decode (snd (prod_decode a)))"
abbreviation fire where "fire a \<equiv> alarms (listed a) 1 (emitsC a)"
abbreviation bit_index where "bit_index a \<equiv> binary_gate (listed a) 1 (emitsC a)"
abbreviation rr_index where "rr_index a i \<equiv> delayedG (listed a) 1 (emitsC a) i"
abbreviation delta_index where "delta_index a i \<equiv> delayed (listed a) 1 (emitsC a) i"

theorem counter_second:
 fixes a :: nat
 assumes fr: "fresh_pairs ((u,v)#l)" and k: "k<Suc (length l)"
 defines "G \<equiv> pulseG (listed a) 1 u v l (emitsC a)"
 shows "certified G" "grammar_nesting G=Suc (length l)"
       "minimizes_to G k = (\<exists>b. \<forall>t\<ge>b. \<not>fire a t)"
       "certified (bit_index a)" "grammar_nesting (bit_index a)=1"
       "unary_dfa (\<lambda>n. execute (bit_index a) (replicate n ()) = Some [True]) =
        (\<exists>b. \<forall>t\<ge>b. \<not>fire a t)"
  unfolding G_def
  by (rule pulse_semantics(1)[OF fr], rule pulse_depth,
      subst minimize_counter[OF fr k], rule finite_exceptions,
      rule binary_gate_regular_iff(1), rule binary_gate_regular_iff(2), subst binary_gate_regular_iff(3), rule finite_exceptions)

theorem counter_third:
 "certified (rr_index a i)" "grammar_nesting (rr_index a i)=1"
 "reflects_unary (outlen (rr_index a i)) =
   (\<forall>p>0. \<exists>b. \<forall>n\<ge>b. p dvd amount (listed a) 1 (emitsC a) i n)"
 "builds (toolsC (delta_index a i) stagesC) (outlen (rr_index a i)) =
   (\<exists>t B. total_code (toolsC (delta_index a i) stagesC) t B \<and> modulus (delta_index a i) B)"
proof -
 show "certified (rr_index a i)" by (rule shift_grammar_correct(1))
 show "grammar_nesting (rr_index a i)=1" by (rule shift_depth)
 show "reflects_unary (outlen (rr_index a i)) =
   (\<forall>p>0. \<exists>b. \<forall>n\<ge>b. p dvd amount (listed a) 1 (emitsC a) i n)"
   by (simp only: counter_reflection_iff eventual_def)
 show "builds (toolsC (delta_index a i) stagesC) (outlen (rr_index a i)) =
   (\<exists>t B. total_code (toolsC (delta_index a i) stagesC) t B \<and> modulus (delta_index a i) B)"
   by (subst shift_grammar_correct(2), rule effective_modulus[OF sparse_sample persistentC])
qed

ML \<open>
  val audited = @{thms cofinite_complete_matrix injury_recursive_iff machine_builds_iff defeat_deciders
      defeat_selectors earlier unfold_machine run_index_control_bound nonhalting_to_certification
      paired_reductions paired_second selector_normal_form runC_correct trap_certified_iff
      minimize_counter binary_gate_regular_iff counter_reflection_iff effective_modulus counter_second counter_third}
  val _ = if null (Thm_Deps.all_oracles audited) andalso forall (null o Thm.hyps_of) audited
    then () else error "Unexpected proof dependency"
\<close>
end
