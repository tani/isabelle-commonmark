theory Machine imports Rates Tape.Run Tape.Sweeps Links begin
text \<open>The cost at issue is the number of original local transitions.
No cost is charged for the externally recorded crossing sequences.\<close>
lemma output_steps: "stepsL d k s t \<Longrightarrow> length (result t) \<le> length (result s) + k"
 by (induction rule: stepsL.induct) (auto dest: output_step)

theorem quadratic_time:
 assumes "stepsL d k s t" "result s=[]" "result t=convert (links n)"
 shows "n*n \<le> k"
 using output_steps[OF assms(1)] quadratic_output(2)[of n] assms by simp

lemma walk_forward:
 "stepsL d k s t \<Longrightarrow> passes d s \<Longrightarrow> passes d t"
proof (induction rule: stepsL.induct)
 case refl then show ?case .
next
 case (extend n s u v)
 obtain es where "walk d u es" using extend.IH extend.prems unfolding passes_def by blast
 then show ?case using extend.hyps(2) by (cases rule: walk.cases) (auto simp: passes_def)
qed

lemma walk_backward:
 assumes fc: "finite_control Q A B d" and ok: "alphabet_ok Q A B s"
 and st: "stepsL d k s t"
 shows "walk d t fs \<Longrightarrow> \<exists>es. walk d s (es@fs) \<and> length es=k \<and> snd ` set es \<subseteq> Q"
 using st ok
proof (induction arbitrary: fs rule: stepsL.induct)
 case refl then show ?case by (intro exI[of _ "[]"]) simp
next
 case (extend k s u v)
 have alph: "alphabet_ok Q A B v" by (rule local_alphabet_invariant[OF reachL.extend[OF stepsL_reachL[OF extend.hyps(1)] extend.hyps(2)] fc extend.prems(2)])
 have q: "control v \<in> Q" using alph by (cases v) simp
 obtain es where es: "walk d s (es@(edge u v,control v)#fs)" "length es=k" "snd ` set es \<subseteq> Q"
   using extend.IH[OF walk.go[OF extend.hyps(2) extend.prems(1)] extend.prems(2)] by blast
 show ?case by (intro exI[of _ "es@[(edge u v,control v)]"]) (use q es in auto)
qed

definition answers where "answers d start cost x \<longleftrightarrow>
  (\<exists>t. stepsL d (cost x) (start x) t \<and> stepL d t=None \<and> result t=convert x)"

text \<open>Only correctness on the binary run family at the given length is required.\<close>
theorem single_tape:
 fixes d :: "('q,'t,scalar) transition"
 assumes fc: "finite_control Q A B d"
 and ok: "\<And>x. alphabet_ok Q A B (raw z q enc pad x)"
 and run: "\<And>x. length x=N \<Longrightarrow> x\<in>family \<Longrightarrow> answers d (raw z q enc pad) cost x"
 and big: "sizeN Q 1 \<le> N"
 shows "\<exists>x. length x=N \<and> x\<in>range (\<lambda>ns. a#Ticks.runs ns) \<and> testCM x \<and> length (convert x) \<le> 14*N \<and>
   N^3 \<le> (4 * (sizeN Q 2)^3) * (cost x)^2"
proof -
 let ?s = "raw z q enc pad"
 obtain k where k: "0<k" "sizeN Q k \<le> N" "N \<le> sizeN Q 2 * (k*k)"
    using scale[OF big] by blast
 have fin: "finite Q" using fc by (simp add: finite_control_def)
 have y: "\<exists>es. walk d (?s x) es \<and> snd ` set es \<subseteq> Q \<and> length es \<le> cost x"
   if cond: "length x=N" "x\<in>family" "testCM x" for x
 proof -
   obtain t where t: "stepsL d (cost x) (?s x) t" "stepL d t=None" "result t=convert x"
    using run[OF cond(1,2)] unfolding answers_def by blast
   have w: "walk d t []" by (rule walk.stop[OF t(2)]) (use that t in \<open>simp add: testCM_def\<close>)
   show ?thesis using walk_backward[OF fc ok t(1) w] by auto
 qed
 have no: "testCM x" if cond: "length x=N" "x\<in>family" "passes d (?s x)" for x
 proof -
   obtain t where t: "stepsL d (cost x) (?s x) t" "stepL d t=None" "result t=convert x"
    using run[OF cond(1,2)] unfolding answers_def by blast
   show ?thesis using walk_forward[OF t(1) that(3)] pristine t(3) unfolding testCM_def passes_def by metis
 qed
 have hard: "\<exists>x. length x=N \<and> x\<in>range (\<lambda>ns. a#Ticks.runs ns) \<and> testCM x \<and> length (convert x) \<le> 14*N \<and>
   k*k*k \<le> 2 * cost x"
    by (rule restricted_grid[OF fin k(1,2), where d=d and z=z and q=q and enc=enc and pad=pad])
      (auto intro: y no)
 then show ?thesis using exponent[OF k(3)] by blast
qed

definition column_of where
 "column_of M x = Column (\<lambda>i. if i=input_track M then Some (inject_raw M x) else None)"
definition spare where
 "spare M n = replicate (factor M * (n+1) - 2 - n) (Column (\<lambda>_. None)) @ [RightEnd]"

lemma raw_layout:
 assumes h: "proper M"
 shows "initial M = raw LeftEnd (Start (Inl (Scan AtStart))) (column_of M) (spare M)"
proof (rule ext)
 fix x
 have l: "length x \<le> capacity M x" using capacity_room[OF h, of x] by simp
 have eq: "cols (capacity M x) (raw_store M x) =
  map (column_of M) x @ replicate (capacity M x - length x) (Column (\<lambda>_. None))"
   apply (rule nth_equalityI)
    using l apply simp
   subgoal for i by (cases "i<length x") (auto simp: cols_def nth_append column_of_def fun_eq_iff raw_column)
   done
 show "initial M x = raw LeftEnd (Start (Inl (Scan AtStart))) (column_of M) (spare M) x"
   unfolding initial_def boot_def raw_def eq by (simp add: spare_def capacity_def)
qed
end
