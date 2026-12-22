theory Length_Profile
  imports Reference_Growth Semilinear
begin

section \<open>The length relation on all inputs\<close>

definition length_profile where
 "length_profile = range (\<lambda>x. (length x, length (convert x)))"

lemma finite_outputs: "finite {m. (n,m) \<in> length_profile}"
proof -
 have f: "finite {x::source. length x=n}"
   using finite_lists_length_eq[of "UNIV::scalar set" n] by simp
 show ?thesis by (rule finite_subset[OF _ finite_imageI[OF f, of "\<lambda>x. length (convert x)"]])
   (auto simp: length_profile_def image_iff)
qed

theorem no_affine_bound:
 "\<exists>x. C * (length x + 1) < length (convert x)"
proof -
 let ?n = "14*C+1"
 have big: "C * (length (links ?n) + 1) < ?n * ?n"
   by (simp only: quadratic_output(1); simp add: algebra_simps; linarith)
 show ?thesis by (rule exI[of _ "links ?n"], rule less_le_trans[OF big quadratic_output(2)])
qed

theorem length_nonsemilinear: "\<not> semilinear2 length_profile"
proof
 assume h: "semilinear2 length_profile"
 obtain C where c: "\<And>x y. (x,y)\<in>length_profile \<Longrightarrow> y \<le> C*(x+1)"
   using fibre_bound[OF h finite_outputs] by blast
 obtain x where hi: "C * (length x + 1) < length (convert x)" using no_affine_bound by blast
 have "(length x, length (convert x)) \<in> length_profile" unfolding length_profile_def by blast
 thus False using c hi by fastforce
qed

end
