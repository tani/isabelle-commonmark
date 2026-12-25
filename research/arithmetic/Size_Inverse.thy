theory Size_Inverse imports Inversion begin

definition candidate where
 "candidate f d B p = encode B p (\<lambda>n. reads d (f n))"
definition fits_prefix where
 "fits_prefix f d B p = (0<p \<and> p\<le>B \<and> (\<forall>n<B+B*B.
    reads (candidate f d B p) n = reads d (f n)))"
definition pick where
 "pick f d B = (LEAST p. fits_prefix f d B p)"

theorem bounded_selection:
  assumes size: "pre a \<le> B" "cyc a \<le> B" and correct: "\<And>n. reads a n = reads d (f n)"
  shows "pick f d B \<le> B" "reads (candidate f d B (pick f d B)) m = reads d (f m)"
proof -
  have same: "reads (candidate f d B (cyc a)) n = reads d (f n)" for n
    unfolding candidate_def by (rule reads_encode[OF positive]) (simp only: correct[symmetric]; rule reads_period; use size in arith)
  have exists: "fits_prefix f d B (cyc a)" by (simp add: fits_prefix_def size same)
  let ?p = "pick f d B"
  let ?c = "candidate f d B ?p"
  have ok: "fits_prefix f d B ?p" unfolding pick_def by (rule LeastI[where k="cyc a"], rule exists)
  then show "?p \<le> B" unfolding fits_prefix_def by blast
  have p: "0<?p" using ok unfolding fits_prefix_def by blast
  have pre: "pre ?c = B" by (simp add: pre_def candidate_def encode_def)
  have cyc: "cyc ?c = ?p" using p by (simp add: cyc_def candidate_def encode_def)
  have lim: "limit ?c a \<le> B+B*B" unfolding limit_def pre cyc
    by (intro add_mono mult_mono) (use size ok in \<open>auto simp: fits_prefix_def\<close>)
  show "reads ?c m = reads d (f m)"
  proof (rule ccontr)
    assume "reads ?c m \<noteq> reads d (f m)"
    then have "reads ?c m \<noteq> reads a m" by (subst correct, assumption)
    then obtain n where h: "n < limit ?c a" "reads ?c n \<noteq> reads a n" using distinguish by blast
    have "n < B+B*B" using h(1) lim by arith
    then show False using h(2) ok unfolding fits_prefix_def correct by blast
  qed
qed

theorem selector_from_size_bound:
  assumes bound: "\<And>d. \<exists>a. pre a \<le> M d \<and> cyc a \<le> M d \<and> (\<forall>n. reads a n = reads d (f n))"
  shows "inverse_codes f (\<lambda>d. candidate f d (M d) (pick f d (M d)))"
  unfolding inverse_codes_def using bound bounded_selection(2) by metis

definition family where
 "family N = (\<lambda>(b,p,S). prod_encode (b,prod_encode (p-1,set_encode S))) `
        ({..N} \<times> {..N} \<times> Pow {..<N})"
definition ceiling_size where
 "ceiling_size C N = Max ((\<lambda>d. pre (C d) + cyc (C d)) ` family N)"

theorem size_bound_from_selector:
  assumes inv: "inverse_codes f C"
  shows "\<exists>a. pre a + cyc a \<le> ceiling_size C (pre d + cyc d) \<and> (\<forall>n. reads a n = reads d (f n))"
proof -
  let ?N = "pre d + cyc d"
  let ?e = "encode (pre d) (cyc d) (reads d)"
  have mem: "?e \<in> family ?N"
    unfolding encode_def family_def
    by (rule image_eqI[where x="(pre d,cyc d,{n. n < ?N \<and> reads d n})"]) auto
  have eq: "reads ?e n = reads d n" for n by (rule reads_encode, rule positive, rule reads_period, assumption)
  have fin: "finite (family ?N)" by (simp add: family_def)
  have bd: "pre (C ?e) + cyc (C ?e) \<le> ceiling_size C ?N"
    unfolding ceiling_size_def by (rule Max_ge, rule finite_imageI[OF fin], rule imageI, rule mem)
  show ?thesis by (intro exI[of _ "C ?e"] conjI bd allI) (use inv eq in \<open>simp add: inverse_codes_def\<close>)
qed
end
