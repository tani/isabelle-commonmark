theory Stack_Compiler imports Table_Simulation Clock_Loading begin

section \<open>From a bounded table to a certified grammar\<close>
definition clock_grammar ::
  "nat \<Rightarrow> ('k \<times> 'k) list \<Rightarrow> nat \<Rightarrow> 'i \<Rightarrow> 'q \<Rightarrow> ('q,'i,'a,'o) program \<Rightarrow>
    (unit,'i option+'k,'a+'q,'a,'o) grammar" where
  "clock_grammar K l c i q p =
      Grammar K (Inl (Some i)) Inl () [((), inline_rhs
          (load_clocks (remdups (map fst l)) i q ;; nest (Inl undefined) l (copies c (emulator p))))]"

lemma clocks_ready:
  "fresh_pairs l \<Longrightarrow> ready N (inc (\<lambda>_. 0) (remdups (map fst l)) N) l"
proof -
  assume fresh: "fresh_pairs l"
  have hd: "\<And>a b. (a,b) \<in> set l \<Longrightarrow> b \<notin> fst ` set l"
    using fresh by (induction l rule: fresh_pairs.induct; force)
  show ?thesis unfolding ready_def
  proof
    fix z assume z: "z \<in> set l"
    obtain a b where eq: "z=(a,b)" by (cases z)
    have p: "(a,b) \<in> set l" using eq z by simp
    have f: "a \<in> fst ` set l" using imageI[OF p, where f=fst] by simp
    show "case z of (x,y) \<Rightarrow> inc (\<lambda>_.0) (remdups (map fst l)) N x = N \<and>
       inc (\<lambda>_.0) (remdups (map fst l)) N y = 0"
      by (simp add: eq inc_def f hd[OF p])
  qed
qed

lemma clock_start:
 "start_phrase (clock_grammar K l c i q p) =
   (load_clocks (remdups (map fst l)) i q ;; nest (Inl undefined) l (copies c (emulator p)))"
  by (simp add: clock_grammar_def Let_def)

theorem clock_depth:
  "grammar_nesting (clock_grammar K l c i q p) = max 1 (length l)"
  by (unfold grammar_nesting_def clock_start, simp add: load_depth nest_depth copies_depth[OF emulator_depth])

theorem bounded_table_compiler:
  assumes K: "3\<le>K" and fr: "fresh_pairs l"
    and exec: "\<And>xs. budget (K*(length xs+1)-2) ((length xs+1)^length l*c) p q (raw i xs) (f xs)"
  defines "G \<equiv> clock_grammar K l c i q p"
  shows "certified G"
    "\<And>xs ys. generates G xs ys \<longleftrightarrow> ys=f xs"
proof -
  have ok: "well_formed G" using K by (simp add: G_def clock_grammar_def well_formed_def inj_def)
  have tr: "\<exists>b. translates G xs (f xs) b \<and> b \<le> K*(length xs+1)-2" for xs
  proof -
    let ?N = "length xs+1"
    let ?B = "K*?N-2"
    let ?A = "remdups (map fst l)"
    have room: "?N \<le> ?B" using mult_right_mono[OF K, of ?N] by (simp; arith)
    have pos: "0<?B" using room by arith
    have input: "input_attributes G xs = raw (Inl (Some i)) (map Inl xs)"
      by (auto simp: G_def clock_grammar_def raw_def input_attributes_def fun_eq_iff)
    obtain T where run: "derives ?B (nest (Inl undefined) l (copies c (emulator p)))
       (attach (repr q (raw i xs)) (inc (\<lambda>_.0) ?A ?N)) (f xs)
       (attach T (inc (\<lambda>_.0) ?A ?N))"
      using clocked_table(2)[OF exec[of xs] pos room fr clocks_ready[OF fr]] by blast
    have pre: "length xs \<le> ?B" "length xs < ?B" using room by arith+
    show ?thesis unfolding translates_within[OF ok pre(1)] input
      unfolding G_def clock_start
      by (rule exI, rule derives_seq0[OF load_run[OF distinct_remdups pre(2)] run])
  qed
  show "certified G" unfolding certified_def
  proof (intro conjI allI ok)
    fix xs
    obtain b where b: "translates G xs (f xs) b" "b \<le> K*(length xs+1)-2" using tr by blast
    show "\<exists>ys b. translates G xs ys b \<and> b+2 \<le> multiplier G * (length xs+1)"
      by (intro exI conjI, rule b(1)) (use b(2) mult_right_mono[OF K, of "length xs+1"]
        in \<open>simp add: G_def clock_grammar_def; arith\<close>)
  qed
  show "\<And>xs ys. generates G xs ys \<longleftrightarrow> ys=f xs"
    using tr generates_unique unfolding generates_def by blast
qed
end
