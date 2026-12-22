theory Inverse_Image
  imports Parikh Equality_Grid
begin

section \<open>Regular output tests and their inverse images\<close>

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

subsection \<open>The same statements for the specification\<close>

theorem no_input_dfa_spec:
 "\<not> dfa_recognizes (spec_preimage allowed) Q init delta accept"
  using no_input_dfa by (simp add: spec_preimage_eq)

theorem inverse_separation_spec:
 assumes closed: "\<And>L D. L\<in>C \<Longrightarrow> regL D \<Longrightarrow> D \<inter> L \<in> C"
     and semi: "\<And>L. L\<in>C \<Longrightarrow> semilinear2 (counts ` L)"
 shows "spec_preimage allowed \<notin> C"
  using inverse_separation[OF closed semi] by (simp add: spec_preimage_eq)

end
