theory Lower_Bounds
  imports LBT.LBT_Resources RTG.Grammar_Resources RTG.Compiled_Transducer Tape_Lower Streaming Inverse_Image Length_Profile
begin

section \<open>Lower bounds for CommonMark transducers\<close>

text \<open>The semantic premise is precisely the forward direction of
the original totality result. Running time is measured from the actual
raw-input layout, with no preparatory pass, and ends at a stuck state.\<close>
theorem rendering_time_bounds:
 fixes M :: "('i::finite,'t::finite,scalar,scalar) transducer"
 assumes h: "proper M" "\<And>x. computes M x (convert x)"
 shows "\<exists>cost C K. (\<forall>x. answers (local_table M) (initial M) cost x) \<and>
   (\<forall>N\<ge>26. \<exists>x. length x = N \<and> N^2 \<le> 100 * cost x) \<and>
   (\<forall>N\<ge>K. \<exists>x\<in>family. length x=N \<and> length (convert x) \<le> 14*N \<and> N^3 \<le> C * (cost x)^2)"
proof -
 have e: "\<forall>x. \<exists>k t. stepsL (local_table M) k (initial M x) t \<and>
       stepL (local_table M) t=None \<and> result t=convert x"
   using h(2) unfolding computes_def by (meson reachL_stepsL)
 obtain cost where c: "\<And>x. answers (local_table M) (initial M) cost x"
   unfolding answers_def using choice[OF e] by blast
 let ?Q = "controls M"
 show ?thesis
  apply (rule exI[of _ cost], rule exI[of _ "4*(sizeN ?Q 2)^3"], rule exI[of _ "sizeN ?Q 1"])
  using transducer_time_bounds(2,3)[OF h(1) c] c by blast
qed

subsection \<open>A lower bound on descriptions of CommonMark\<close>

theorem rendering_depth:
  fixes G :: "('v,'i::finite,'a::finite,scalar,scalar) grammar"
  assumes cert: "certified G" and renders: "\<And>x. generates G x (convert x)"
  shows "2 \<le> grammar_nesting G"
proof (rule quadratic_depth[OF cert, where a=14])
  fix m :: nat assume m: "0 < m"
  show "\<exists>xs ys. generates G xs ys \<and> length xs + 1 \<le> 14 * m \<and> m * m \<le> length ys"
    by (intro exI[of _ "links m"] exI[of _ "convert (links m)"] conjI renders quadratic_output(2))
      (use m in \<open>simp only: quadratic_output(1); linarith\<close>)
qed

subsection \<open>Statements about the specification\<close>

text \<open>The premises below mention only the relation @{const commonmark}.
By @{thm commonmark_convert} they are equivalent to the statements above
about @{const convert}; there is no separate determinism assumption.\<close>

theorem rendering_time_bounds_spec:
 fixes M :: "('i::finite,'t::finite,scalar,scalar) transducer"
 assumes h: "proper M" "\<And>x y. computes M x y \<longleftrightarrow> commonmark x y"
 shows "\<exists>cost C K. (\<forall>x. answers_spec (local_table M) (initial M) cost x) \<and>
   (\<forall>N\<ge>26. \<exists>x. length x = N \<and> N^2 \<le> 100 * cost x) \<and>
   (\<forall>N\<ge>K. \<exists>x\<in>family. length x=N \<and> (\<forall>y. commonmark x y \<longrightarrow> length y \<le> 14*N) \<and>
      N^3 \<le> C * (cost x)^2)"
proof -
 have renders: "\<And>x. computes M x (convert x)" using h(2) commonmark_convert by blast
 obtain cost C K where r: "\<forall>x. answers (local_table M) (initial M) cost x"
   "\<forall>N\<ge>26. \<exists>x. length x = N \<and> N^2 \<le> 100 * cost x"
   "\<forall>N\<ge>K. \<exists>x\<in>family. length x=N \<and> length (convert x) \<le> 14*N \<and> N^3 \<le> C * (cost x)^2"
   using rendering_time_bounds[OF h(1) renders] by blast
 show ?thesis
 proof (rule exI[of _ cost], rule exI[of _ C], rule exI[of _ K], intro conjI)
   show "\<forall>x. answers_spec (local_table M) (initial M) cost x"
     using r(1) answers_spec_iff by blast
   show "\<forall>N\<ge>26. \<exists>x. length x = N \<and> N^2 \<le> 100 * cost x" by (rule r(2))
   show "\<forall>N\<ge>K. \<exists>x\<in>family. length x=N \<and> (\<forall>y. commonmark x y \<longrightarrow> length y \<le> 14*N) \<and>
      N^3 \<le> C * (cost x)^2"
     using r(3) by (simp add: commonmark_convert)
 qed
qed

theorem rendering_depth_spec:
  fixes G :: "('v,'i::finite,'a::finite,scalar,scalar) grammar"
  assumes cert: "certified G" and renders: "\<And>x y. generates G x y \<longleftrightarrow> commonmark x y"
  shows "2 \<le> grammar_nesting G"
  by (rule rendering_depth[OF cert]) (use renders commonmark_convert in blast)

subsection \<open>Every local transducer for the specification\<close>

text \<open>No compiler, lane structure or grammar is assumed. Both bounds are
  for accepting runs of the same machine, but their witnesses need not
  coincide. The second family has only linear output.\<close>

theorem commonmark_lbt_lower:
  fixes M :: "('q,'t,scalar,scalar) lbt"
  assumes valid: "validL M"
    and spec: "\<And>x y. computesL M x y \<longleftrightarrow> commonmark x y"
  shows "\<forall>N\<ge>26. \<exists>x y k. length x = N \<and> timeL M x k y \<and> N^2 \<le> 100*k"
    and "\<exists>C K. \<forall>N\<ge>K. \<exists>x y k. length x = N \<and> timeL M x k y \<and>
      length y \<le> 14*N \<and> N^3 \<le> C*k^2"
proof -
  have total: "\<forall>x. \<exists>k. timeL M x k (convert x)"
    by (simp add: computesL_time[symmetric] spec commonmark_convert)
  obtain cost where run: "\<And>x. timeL M x (cost x) (convert x)"
    using choice[OF total] by blast
  show "\<forall>N\<ge>26. \<exists>x y k. length x = N \<and> timeL M x k y \<and> N^2 \<le> 100*k"
  proof (intro allI impI)
    fix N :: nat assume "26 \<le> N"
    then obtain x where n: "length x = N" and large: "N^2 \<le> 100 * length (convert x)"
      using quadratic_worst by blast
    have "N^2 \<le> 100 * cost x"
      by (rule order_trans[OF large mult_left_mono[OF output_timeL[OF run]]]) simp
    with n run[of x] show "\<exists>x y k. length x = N \<and> timeL M x k y \<and> N^2 \<le> 100*k" by blast
  qed
  have fc: "finite_control (statesL M) UNIV UNIV (tableL M)"
    using valid by (simp add: validL_def)
  have ans: "answers_spec (tableL M) (initialL M) cost x" for x
    using run[of x] unfolding answers_spec_iff answers_def timeL_def acceptingL_def by blast
  let ?C = "4 * (sizeN (statesL M) 2)^3"
  show "\<exists>C K. \<forall>N\<ge>K. \<exists>x y k. length x = N \<and> timeL M x k y \<and>
      length y \<le> 14*N \<and> N^3 \<le> C*k^2"
  proof (rule exI[of _ ?C], rule exI[of _ "sizeN (statesL M) 1"], intro allI impI)
    fix N assume big: "sizeN (statesL M) 1 \<le> N"
    obtain x where n: "length x = N" and small: "length (convert x) \<le> 14*N"
      and long: "N^3 \<le> ?C * (cost x)^2"
      using single_tape_time_bound_spec[OF fc initialL_alphabet[OF valid, unfolded initialL_def]
          _ big, where cost=cost] ans[unfolded initialL_def] spec_self by blast
    show "\<exists>x y k. length x = N \<and> timeL M x k y \<and> length y \<le> 14*N \<and> N^3 \<le> ?C*k^2"
      using n run[of x] small long by blast
  qed
qed

subsection \<open>Dependency audit\<close>

ML \<open>
  val endpoints = @{thms reference_derivation reference_unique rectangular_output_spec backtick_runs_derives
    stream_derivations quadratic_output quadratic_time quadratic_worst
    streaming_states stream_bits input_regular output_regular nonsemilinear
    regular_observation no_input_dfa allowed_dfa inverse_separation backtick_runs_observation passes_splice crossing_lower_bound
    fibre_bound no_affine_bound length_nonsemilinear single_tape_time_bound transducer_time_bounds rendering_time_bounds rendering_depth
    quadratic_output_spec quadratic_worst_spec quadratic_time_spec backtick_runs_observation_spec stream_outputs_spec
    streaming_states_spec stream_bits_spec no_input_dfa_spec inverse_separation_spec regular_observation_spec
    length_nonsemilinear_spec no_affine_bound_spec single_tape_time_bound_spec transducer_time_bounds_spec rendering_time_bounds_spec rendering_depth_spec commonmark_lbt_lower};
  val _ = if null (Thm_Deps.all_oracles endpoints) andalso forall (null o Thm.hyps_of) endpoints
          then writeln "Lower bounds: no oracles or local hypotheses"
          else error "Untrusted dependency or local hypothesis";
\<close>

end
