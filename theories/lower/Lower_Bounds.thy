theory Lower_Bounds imports Machine Stream Parikh begin

section \<open>Worst-case bounds for the renderer\<close>

text \<open>The state before the last scalar includes all private storage.
Its capacity is measured by the number of distinguishable configurations.
This permits an output tape that cannot be read back.\<close>
theorem stream_bits:
 fixes state :: "source \<Rightarrow> 'q"
 assumes stream: "\<And>u v. length u = n+3 \<Longrightarrow> length v = 1 \<Longrightarrow>
    convert (u@v) = out u @ finish (state u) v"
 and cap: "card (state ` {s. length s = n+3}) \<le> 2^r"
 shows "n \<le> r"
proof -
 have st: "\<And>w x. set w \<subseteq> letters \<Longrightarrow> length w = n \<Longrightarrow> x\<in>{a,b} \<Longrightarrow>
    convert (chunk w @ [x]) = out (chunk w) @ finish (state (chunk w)) [x]"
   by (rule stream) (auto simp: chunk_def)
 have c: "card ((\<lambda>w. state (chunk w)) ` {w. set w \<subseteq> letters \<and> length w=n}) = 2^n"
   by (rule streaming_states[where finish="\<lambda>q x. finish q [x]" and out="\<lambda>w. out (chunk w)"]) (rule st)
 have f: "finite {s::source. length s=n+3}"
   using finite_lists_length_eq[of "UNIV::scalar set" "n+3"] by simp
 have "2^n \<le> (2::nat)^r" by (rule order_trans[OF _ cap], subst c[symmetric],
      rule card_mono[OF finite_imageI[OF f]]) (auto simp: chunk_def)
 then show ?thesis by simp
qed

theorem quadratic_worst:
 assumes "26\<le>N"
 shows "\<exists>x. length x = N \<and> N^2 \<le> 100*length (convert x)"
proof -
 let ?n = "(N-8) div 5"
 have rem: "(N-8) mod 5 < 5" by simp
 have div: "?n*5 + ((N-8) mod 5) = N-8" by (rule div_mult_mod_eq)
 have bounds: "N \<le> 10*?n" "?n \<le> N-8-4*?n" "(N-8-4*?n)+4*?n+8=N"
   using div rem assms by linarith+
 have "N^2 \<le> (10*?n)^2" by (rule power_mono[OF bounds(1)]) simp
 also have "\<dots> = 100*(?n*?n)" by (simp add: power_mult_distrib power2_eq_square ac_simps)
 also have "\<dots> \<le> 100*(?n*(N-8-4*?n))"
   by (rule mult_left_mono, rule mult_left_mono[OF bounds(2)]) simp_all
 also have "\<dots> \<le> 100*length (convert (documentN (N-8-4*?n) ?n))"
   by (rule mult_left_mono[OF rectangular_output(2)]) simp
 finally show ?thesis
   by (rule_tac x="documentN (N-8-4*?n) ?n" in exI) (simp only: rectangular_output(1) bounds(3) simp_thms)
qed

text \<open>A regular observation on the output cannot in general be decided
by a DFA on the input. The proof is independent of Parikh's theorem.\<close>
definition dfa_recognizes where
 "dfa_recognizes X Q init delta accept \<longleftrightarrow> finite Q \<and>
  (\<forall>x. fold delta x init \<in> Q \<and> (x\<in>X \<longleftrightarrow> fold delta x init \<in> accept))"
theorem no_input_dfa:
 "\<not> dfa_recognizes (convert -` allowed) Q init delta accept"
proof
 assume h: "dfa_recognizes (convert -` allowed) Q init delta accept"
 let ?n = "card Q"
 let ?state = "\<lambda>xs. fold delta (leftN xs) init"
 have f: "finite Q" and ok: "\<And>x. fold delta x init \<in> Q"
  and eq: "\<And>x. testCM x \<longleftrightarrow> fold delta x init \<in> accept"
  using h by (auto simp: dfa_recognizes_def testCM_def allowed_def)
 have inj: "inj_on ?state (bits ?n)"
 proof (rule inj_onI)
  fix xs ys assume x: "xs\<in>bits ?n" and y: "ys\<in>bits ?n" and e: "?state xs = ?state ys"
  have "testCM (grid xs 0 ys) = testCM (grid ys 0 ys)" by (simp add: eq grid_def e)
  then show "xs=ys" by (simp add: grid_test bits_len[OF x] bits_len[OF y])
 qed
 have "card (?state ` bits ?n) \<le> card Q" by (rule card_mono[OF f]) (auto intro: ok)
 then have "2^card Q \<le> card Q" by (simp add: card_image[OF inj] bits_size)
 then show False using less_exp[of "card Q"] by linarith
qed

section \<open>The original local transition and initial configuration\<close>

theorem tape_rates:
 fixes M :: "('i::finite,'t::finite) transducer"
 assumes p: "proper M"
 and ans: "\<And>s. answers (local_table M) (initial M) cost s"
 shows "n*n \<le> cost (links n)"
  and "26\<le>N \<Longrightarrow> \<exists>x. length x=N \<and> N^2 \<le> 100 * cost x"
  and "sizeN (controls M :: (('i,'t) location,'i,'t) sweep_state set) 1 \<le> N \<Longrightarrow>
     \<exists>x. length x=N \<and> x\<in>family \<and> testCM x \<and> length (convert x) \<le> 14*N \<and>
      N^3 \<le> (4 * (sizeN (controls M :: (('i,'t) location,'i,'t) sweep_state set) 2)^3) * (cost x)^2"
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
 show "sizeN (controls M :: (('i,'t) location,'i,'t) sweep_state set) 1 \<le> N \<Longrightarrow>
     \<exists>x. length x=N \<and> x\<in>family \<and> testCM x \<and> length (convert x) \<le> 14*N \<and>
      N^3 \<le> (4 * (sizeN (controls M :: (('i,'t) location,'i,'t) sweep_state set) 2)^3) * (cost x)^2"
   apply (rule single_tape[where d="local_table M" and z=LeftEnd and q="Start (Inl (Scan AtStart))"
      and enc="column_of M" and pad="spare M" and A=UNIV and B=UNIV])
    apply (rule machine_finite)
   unfolding raw_layout[OF p, symmetric]
   apply (rule initial_alphabet)
   apply (rule ans)
   by assumption
qed

text \<open>The output test uses a two-state DFA. The corresponding inverse
image is outside every class closed under regular intersection whose
two-letter Parikh projections are semilinear.\<close>
lemma allowed_dfa:
 "dfa_recognizes allowed UNIV True (\<lambda>x f. x\<noteq>cmark \<and> f) {True}"
proof -
 have "fold (\<lambda>x f. x\<noteq>cmark \<and> f) xs z = (cmark\<notin>set xs \<and> z)" for xs z
   by (induction xs arbitrary: z) auto
 then show ?thesis by (simp add: dfa_recognizes_def allowed_def)
qed
theorem inverse_separation:
 assumes closed: "\<And>L D. L\<in>C \<Longrightarrow> regL D \<Longrightarrow> D \<inter> L \<in> C"
     and semi: "\<And>L. L\<in>C \<Longrightarrow> semilinear2 (counts ` L)"
 shows "convert -` allowed \<notin> C"
proof
 assume h: "convert -` allowed \<in> C"
 have "semilinear2 pairsCM" unfolding pairsCM_def
   by (rule semi[OF closed[OF h input_regular]])
 thus False using nonsemilinear by contradiction
qed
end
