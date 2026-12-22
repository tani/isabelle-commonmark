theory Lower_Bounds
  imports Tape.Resources Tape_Lower Streaming Inverse_Image Length_Profile
begin

section \<open>Lower bounds for CommonMark transducers\<close>

lemma exact_reach:
 "reachL d s t \<Longrightarrow> \<exists>k. stepsL d k s t"
 by (induction rule: reachL.induct) (blast intro: stepsL.intros)+

text \<open>The semantic premise is precisely the forward direction of
the original totality result. Running time is measured from the actual
raw-input layout, with no preparatory pass, and ends at a stuck state.\<close>
theorem rendering_costs:
 fixes M :: "('i::finite,'t::finite) transducer"
 assumes h: "proper M" "\<And>x. computes M x (convert x)"
 shows "\<exists>cost C K. (\<forall>x. answers (local_table M) (initial M) cost x) \<and>
   (\<forall>N\<ge>26. \<exists>x. length x = N \<and> N^2 \<le> 100 * cost x) \<and>
   (\<forall>N\<ge>K. \<exists>x\<in>family. length x=N \<and> length (convert x) \<le> 14*N \<and> N^3 \<le> C * (cost x)^2)"
proof -
 have e: "\<forall>x. \<exists>k t. stepsL (local_table M) k (initial M x) t \<and>
       stepL (local_table M) t=None \<and> result t=convert x"
   using h(2) unfolding computes_def by (meson exact_reach)
 obtain cost where c: "\<And>x. answers (local_table M) (initial M) cost x"
   unfolding answers_def using choice[OF e] by blast
 let ?Q = "controls M"
 show ?thesis
  apply (rule exI[of _ cost], rule exI[of _ "4*(sizeN ?Q 2)^3"], rule exI[of _ "sizeN ?Q 1"])
  using tape_rates(2,3)[OF h(1) c] c by blast
qed

subsection \<open>A lower bound on descriptions of CommonMark\<close>

theorem rendering_depth:
  fixes G :: "('v,'i::finite,'a::finite) grammar"
  assumes cert: "certified G" and renders: "\<And>x. generates G x (convert x)"
  shows "2 \<le> grammar_nesting G"
proof (rule quadratic_depth[OF cert, where a=14])
  fix m :: nat assume m: "0 < m"
  show "\<exists>xs ys. generates G xs ys \<and> length xs + 1 \<le> 14 * m \<and> m * m \<le> length ys"
    by (intro exI[of _ "links m"] exI[of _ "convert (links m)"] conjI renders quadratic_output(2))
      (use m in \<open>simp only: quadratic_output(1); linarith\<close>)
qed

subsection \<open>Dependency audit\<close>

ML \<open>
  val endpoints = @{thms quadratic_output quadratic_time quadratic_worst
    streaming_states stream_bits input_regular output_regular nonsemilinear
    regular_observation no_input_dfa allowed_dfa inverse_separation run_observation splice sum_cuts
    fibre_bound no_affine_bound length_nonsemilinear single_tape tape_rates rendering_costs rendering_depth};
  val _ = if null (Thm_Deps.all_oracles endpoints) andalso forall (null o Thm.hyps_of) endpoints
          then writeln "Lower bounds: no oracles or local hypotheses"
          else error "Untrusted dependency or local hypothesis";
\<close>

end
