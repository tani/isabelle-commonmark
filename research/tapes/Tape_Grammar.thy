theory Tape_Grammar imports Tape begin
definition input_clock ::
  "('x \<Rightarrow> 'a) \<Rightarrow> nat \<Rightarrow> ('k \<times> 'k) list \<Rightarrow> nat \<Rightarrow> 'i \<Rightarrow> 'q \<Rightarrow> ('q,'i,'a,'o) program \<Rightarrow>
    (unit,'i option+'k,'a+'q,'x,'o) grammar" where
  "input_clock J K l c i q p =
      Grammar K (Inl (Some i)) (Inl o J) () [((), inline_rhs
          (load_clocks (remdups (map fst l)) i q ;; nest (Inl undefined) l (copies c (emulator p))))]"

lemma input_start:
 "start_phrase (input_clock J K l c i q p) =
   (load_clocks (remdups (map fst l)) i q ;; nest (Inl undefined) l (copies c (emulator p)))"
  by (simp add: input_clock_def Let_def)

theorem input_depth:
  "grammar_nesting (input_clock J K l c i q p) = max 1 (length l)"
  by (unfold grammar_nesting_def input_start, simp add: load_depth nest_depth copies_depth[OF emulator_depth])

theorem mapped_compiler:
  assumes inj: "inj J" and K: "3\<le>K" and fr: "fresh_pairs l"
    and exec: "\<And>xs. budget (K*(length xs+1)-2) ((length xs+1)^length l*c) p q (raw i (map J xs)) (f xs)"
  defines "G \<equiv> input_clock J K l c i q p"
  shows "certified G"
    "\<And>xs ys. generates G xs ys \<longleftrightarrow> ys=f xs"
proof -
  have ok: "well_formed G" using K inj by (simp add: G_def input_clock_def well_formed_def inj_def)
  have tr: "\<exists>b. translates G xs (f xs) b \<and> b \<le> K*(length xs+1)-2" for xs
  proof -
    let ?N = "length xs+1"
    let ?B = "K*?N-2"
    let ?A = "remdups (map fst l)"
    have room: "?N \<le> ?B" using mult_right_mono[OF K, of ?N] by (simp; arith)
    have pos: "0<?B" using room by arith
    have input: "input_attributes G xs = raw (Inl (Some i)) (map Inl (map J xs))"
      by (auto simp: G_def input_clock_def raw_def input_attributes_def fun_eq_iff)
    obtain T where run: "derives ?B (nest (Inl undefined) l (copies c (emulator p)))
       (attach (repr q (raw i (map J xs))) (inc (\<lambda>_.0) ?A ?N)) (f xs)
       (attach T (inc (\<lambda>_.0) ?A ?N))"
      using clocked_table(2)[OF exec[of xs] pos room fr clocks_ready[OF fr]] by blast
    have pre: "length xs \<le> ?B" "length xs < ?B" using room by arith+
    have before: "length (map J xs) < ?B" by (simp only: length_map pre)
    show ?thesis unfolding translates_within[OF ok pre(1)] input
      unfolding G_def input_start
      by (rule exI, rule derives_seq0[OF load_run[OF distinct_remdups before, unfolded length_map] run])
  qed
  show "certified G" unfolding certified_def
  proof (intro conjI allI ok)
    fix xs
    obtain b where b: "translates G xs (f xs) b" "b \<le> K*(length xs+1)-2" using tr by blast
    show "\<exists>ys b. translates G xs ys b \<and> b+2 \<le> multiplier G * (length xs+1)"
      by (intro exI conjI, rule b(1)) (use b(2) mult_right_mono[OF K, of "length xs+1"]
        in \<open>simp add: G_def input_clock_def; arith\<close>)
  qed
  show "\<And>xs ys. generates G xs ys \<longleftrightarrow> ys=f xs"
    using tr generates_unique unfolding generates_def by blast
qed
theorem tape_to_grammar:
  fixes p :: "('q::finite,'i::finite,'a::finite,'o::finite) mt"
  assumes J: "inj J" and K: "3\<le>K" and fr: "fresh_pairs l" and h: "1 \<le> length l"
    and t: "\<And>xs. tape_run (K*(length xs+1)-2) ((length xs+1)^length l*c) z p q H
                 (raw (i,True) (map J xs)) (f xs)"
  defines "G \<equiv> input_clock J K l (2*c) (i,True) ((q,H),None) (micro z p)"
  shows "certified G" "grammar_nesting G=length l" "\<And>xs ys. generates G xs ys \<longleftrightarrow> ys=f xs"
proof -
  have r: "budget (K*(length xs+1)-2) ((length xs+1)^length l*(2*c))
        (micro z p) ((q,H),None) (raw (i,True) (map J xs)) (f xs)" for xs
    using tape_to_stack[OF t[of xs]] by (simp only: mult_ac)
  show "certified G" unfolding G_def by (rule mapped_compiler(1)[OF J K fr r])
  show "grammar_nesting G=length l" unfolding G_def input_depth by (rule max_absorb2[OF h])
  show "\<And>xs ys. generates G xs ys \<longleftrightarrow> ys=f xs" unfolding G_def by (rule mapped_compiler(2)[OF J K fr r])
qed
end
