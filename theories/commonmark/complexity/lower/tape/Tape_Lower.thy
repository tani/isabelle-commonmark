theory Tape_Lower
  imports Grid_Size_Growth RTG.RTG LBT.LBT_Resources Reference_Growth
begin

section \<open>Step counts in the local tape model\<close>

theorem quadratic_time:
 assumes "stepsL d k s t" "result s=[]" "result t=convert (links n)"
 shows "n*n \<le> k"
 using output_steps[OF assms(1)] quadratic_output(2)[of n] assms by simp

definition answers where "answers d start cost x \<longleftrightarrow>
  (\<exists>t. stepsL d (cost x) (start x) t \<and> stepL d t=None \<and> result t=convert x)"

definition answers_spec where "answers_spec d start cost x \<longleftrightarrow>
  (\<exists>t. stepsL d (cost x) (start x) t \<and> stepL d t=None \<and> commonmark x (result t))"

lemma answers_spec_iff: "answers_spec d start cost x \<longleftrightarrow> answers d start cost x"
  by (metis answers_spec_def answers_def commonmark_convert)

theorem quadratic_time_spec:
 assumes "stepsL d k s t" "result s=[]" "commonmark (links n) (result t)"
 shows "n*n \<le> k"
proof -
  have "result t = convert (links n)" using assms(3) commonmark_convert by metis
  then show ?thesis using quadratic_time[OF assms(1,2)] by blast
qed

text \<open>Only correctness on the binary run family at the given length is required.\<close>
theorem single_tape_time_bound:
 fixes d :: "('q,'t,scalar) transition"
 assumes fc: "finite_control Q A B d"
 and ok: "\<And>x. alphabet_ok Q A B (raw z q enc pad x)"
 and run: "\<And>x. length x=N \<Longrightarrow> x\<in>family \<Longrightarrow> answers d (raw z q enc pad) cost x"
 and big: "sizeN Q 1 \<le> N"
 shows "\<exists>x. length x=N \<and> x\<in>range (\<lambda>ns. a#Backtick_Runs.runs ns) \<and> testCM x \<and> length (convert x) \<le> 14*N \<and>
   N^3 \<le> (4 * (sizeN Q 2)^3) * (cost x)^2"
proof -
 let ?s = "raw z q enc pad"
 obtain k where k: "0<k" "sizeN Q k \<le> N" "N \<le> sizeN Q 2 * (k*k)"
    using sizeN_scale[OF big] by blast
 have fin: "finite Q" using fc by (simp add: finite_control_def)
 have y: "\<exists>es. crossing_walk cmark d (?s x) es \<and> snd ` set es \<subseteq> Q \<and> length es \<le> cost x"
   if cond: "length x=N" "x\<in>family" "testCM x" for x
 proof -
   obtain t where t: "stepsL d (cost x) (?s x) t" "stepL d t=None" "result t=convert x"
    using run[OF cond(1,2)] unfolding answers_def by blast
   have w: "crossing_walk cmark d t []" by (rule crossing_walk.stop[OF t(2)]) (use that t in \<open>simp add: testCM_def\<close>)
   show ?thesis using walk_backward[OF fc ok t(1) w] by auto
 qed
 have no: "testCM x" if cond: "length x=N" "x\<in>family" "passes cmark d (?s x)" for x
 proof -
   obtain t where t: "stepsL d (cost x) (?s x) t" "stepL d t=None" "result t=convert x"
    using run[OF cond(1,2)] unfolding answers_def by blast
   show ?thesis using walk_forward[OF t(1) that(3)] pristine t(3) unfolding testCM_def passes_def by metis
 qed
 have hard: "\<exists>x. length x=N \<and> x\<in>range (\<lambda>ns. a#Backtick_Runs.runs ns) \<and> testCM x \<and> length (convert x) \<le> 14*N \<and>
   k*k*k \<le> 2 * cost x"
    by (rule restricted_grid[OF fin k(1,2), where d=d and z=z and q=q and enc=enc and pad=pad])
      (auto intro: y no)
 then show ?thesis using exponent[OF k(3)] by blast
qed

section \<open>The original local transition and initial configuration\<close>

theorem transducer_time_bounds:
 fixes M :: "('i::finite,'t::finite,scalar,scalar) transducer"
 assumes p: "proper M"
 and ans: "\<And>s. answers (local_table M) (initial M) cost s"
 shows "n*n \<le> cost (links n)"
  and "26\<le>N \<Longrightarrow> \<exists>x. length x=N \<and> N^2 \<le> 100 * cost x"
  and "sizeN (controls M) 1 \<le> N \<Longrightarrow>
     \<exists>x. length x=N \<and> x\<in>family \<and> testCM x \<and> length (convert x) \<le> 14*N \<and>
      N^3 \<le> (4 * (sizeN (controls M) 2)^3) * (cost x)^2"
proof -
 have low: "length (convert x) \<le> cost x" for x
 proof -
  obtain t where t: "stepsL (local_table M) (cost x) (initial M x) t" "result t=convert x"
    using ans[of x] unfolding answers_def by blast
  show ?thesis using output_steps[OF t(1)] by (simp add: t(2) initial_def boot_def)
 qed
 show "n*n \<le> cost (links n)" using quadratic_output(2)[of n] low[of "links n"] by simp
 show "26\<le>N \<Longrightarrow> \<exists>x. length x=N \<and> N^2 \<le> 100 * cost x"
 proof -
   assume "26\<le>N"
   then obtain x where xx: "length x=N" "N^2 \<le> 100*length (convert x)" using quadratic_worst by blast
   show "\<exists>x. length x=N \<and> N^2 \<le> 100*cost x"
     by (intro exI[of _ x] conjI xx(1) order_trans[OF xx(2)] mult_left_mono low) simp
 qed
 show "sizeN (controls M) 1 \<le> N \<Longrightarrow>
     \<exists>x. length x=N \<and> x\<in>family \<and> testCM x \<and> length (convert x) \<le> 14*N \<and>
      N^3 \<le> (4 * (sizeN (controls M) 2)^3) * (cost x)^2"
   apply (rule single_tape_time_bound[where d="local_table M" and z=LeftEnd and q="Start [body M]"
      and enc="column_of M" and pad="spare M" and A=UNIV and B=UNIV])
    apply (rule machine_finite)
   unfolding raw_layout[OF p, symmetric]
   apply (rule initial_alphabet)
   apply (rule ans)
   by assumption
qed

subsection \<open>Statements about the specification\<close>

theorem single_tape_time_bound_spec:
 fixes d :: "('q,'t,scalar) transition"
 assumes fc: "finite_control Q A B d"
 and ok: "\<And>x. alphabet_ok Q A B (raw z q enc pad x)"
 and run: "\<And>x. length x=N \<Longrightarrow> x\<in>family \<Longrightarrow> answers_spec d (raw z q enc pad) cost x"
 and big: "sizeN Q 1 \<le> N"
 shows "\<exists>x. length x=N \<and> x\<in>range (\<lambda>ns. a#Backtick_Runs.runs ns) \<and>
   (\<forall>y. commonmark x y \<longrightarrow> cmark \<notin> set y \<and> length y \<le> 14*N) \<and>
   N^3 \<le> (4 * (sizeN Q 2)^3) * (cost x)^2"
proof -
 have "\<And>x. length x=N \<Longrightarrow> x\<in>family \<Longrightarrow> answers d (raw z q enc pad) cost x"
   using run answers_spec_iff by blast
 from single_tape_time_bound[OF fc ok this big] obtain x where
   "length x=N" "x\<in>range (\<lambda>ns. a#Backtick_Runs.runs ns)" "testCM x" "length (convert x) \<le> 14*N"
   "N^3 \<le> (4 * (sizeN Q 2)^3) * (cost x)^2" by blast
 then show ?thesis by (intro exI[of _ x]) (auto simp: commonmark_convert testCM_def)
qed

theorem transducer_time_bounds_spec:
 fixes M :: "('i::finite,'t::finite,scalar,scalar) transducer"
 assumes p: "proper M"
 and ans: "\<And>s. answers_spec (local_table M) (initial M) cost s"
 shows "n*n \<le> cost (links n)"
  and "26\<le>N \<Longrightarrow> \<exists>x. length x=N \<and> N^2 \<le> 100 * cost x"
  and "sizeN (controls M) 1 \<le> N \<Longrightarrow>
     \<exists>x. length x=N \<and> x\<in>family \<and> (\<forall>y. commonmark x y \<longrightarrow> cmark \<notin> set y \<and> length y \<le> 14*N) \<and>
      N^3 \<le> (4 * (sizeN (controls M) 2)^3) * (cost x)^2"
proof -
 have a: "\<And>s. answers (local_table M) (initial M) cost s" using ans answers_spec_iff by blast
 show "n*n \<le> cost (links n)" by (rule transducer_time_bounds(1)[OF p a])
 show "26\<le>N \<Longrightarrow> \<exists>x. length x=N \<and> N^2 \<le> 100 * cost x" by (rule transducer_time_bounds(2)[OF p a])
 show "sizeN (controls M) 1 \<le> N \<Longrightarrow>
     \<exists>x. length x=N \<and> x\<in>family \<and> (\<forall>y. commonmark x y \<longrightarrow> cmark \<notin> set y \<and> length y \<le> 14*N) \<and>
      N^3 \<le> (4 * (sizeN (controls M) 2)^3) * (cost x)^2"
   using transducer_time_bounds(3)[OF p a] by (fastforce simp: commonmark_convert testCM_def)
qed

end
