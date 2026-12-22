theory Length_Profile imports Lower_Bounds begin

section \<open>The length relation on all inputs\<close>

text \<open>A semilinear relation with finite vertical fibres has a uniform
affine upper bound. A period with zero input increment must have zero
output increment. All other slopes are bounded by a single constant
because the set of periods is finite.\<close>

lemma fibre_bound:
 fixes S :: "(nat \<times> nat) set"
 assumes semi: "semilinear2 S"
 and finite_y: "\<And>n. finite {m. (n,m)\<in>S}"
 shows "\<exists>C. \<forall>x y. (x,y)\<in>S \<longrightarrow> y \<le> C*(x+1)"
proof -
 obtain F where f: "finite F" and fp: "\<forall>p\<in>F. finite (snd p)"
   and eq: "S = (\<Union>p\<in>F. cone (fst p) (snd p))"
   using semi unfolding semilinear2_def by blast
 let ?V = "fst ` F \<union> (\<Union>p\<in>F. snd p)"
 let ?C = "Max (snd ` ?V)"
 have fv: "finite ?V" using f fp by simp
 have c: "snd v \<le> ?C" if "v\<in>?V" for v
   by (rule Max_ge[OF finite_imageI[OF fv] imageI[OF that]])
 have bound: "y \<le> ?C*(x+1)" if mem: "(x,y)\<in>S" for x y
 proof -
   obtain z P where p: "(z,P)\<in>F" and sub: "(x,y)\<in>cone z P"
     using mem unfolding eq by auto
   have base: "snd z \<le> ?C" by (rule c) (use p in force)
   have per: "snd v \<le> ?C*fst v" if v: "v\<in>P" for v
   proof (cases "fst v=0")
     case True
     let ?B = "Max {m. (fst z,m)\<in>S}"
     have all_v: "set (replicate k v) \<subseteq> P" for k by (induction k) (simp_all add: v)
     have w: "(fst z,snd z + Suc ?B * snd v) \<in> cone z P"
       unfolding cone_def by (intro CollectI exI[of _ "replicate (Suc ?B) v"])
         (simp add: all_v v True sum_list_replicate)
     have inc: "cone z P \<subseteq> S" unfolding eq using p by force
     have t: "(fst z,snd z + Suc ?B * snd v) \<in> S"
       by (rule subsetD[OF inc w])
     have "snd z + Suc ?B * snd v \<le> ?B"
       by (rule Max_ge[OF finite_y], rule CollectI, rule t)
     then show ?thesis by (cases "snd v") (simp_all add: algebra_simps)
   next
     case False
     have "snd v \<le> ?C" by (rule c) (use p v in force)
     also have "\<dots> \<le> ?C*fst v" using False by simp
     finally show ?thesis .
   qed
   have summ: "sum_list (map snd vs) \<le> ?C * sum_list (map fst vs)" if "set vs \<subseteq> P" for vs
     using that by (induction vs) (auto simp: distrib_left intro: add_le_mono per)
   obtain vs where vs: "set vs \<subseteq> P" "x=fst z + sum_list (map fst vs)"
        "y=snd z + sum_list (map snd vs)" using sub unfolding cone_def by auto
   show ?thesis using summ[OF vs(1)] base unfolding vs(2,3) by (simp add: distrib_left; linarith)
 qed
 show ?thesis using bound by blast
qed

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
