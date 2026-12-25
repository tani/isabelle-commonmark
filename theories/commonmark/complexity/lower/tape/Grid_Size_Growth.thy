theory Grid_Size_Growth
  imports Hard_Inputs
begin

section \<open>From the grid size to every large input length\<close>

text \<open>An integer formulation of the exponent 3/2 avoids rounding of real
powers. Padding allows every sufficiently large exact input length.\<close>
lemma size_growth:
 assumes k: "0 < k"
 shows "sizeN Q (Suc k) \<le> sizeN Q 2 * (k*k)"
proof -
 let ?m = "dimension Q (Suc k)"
 let ?p = "dimension Q 2"
 have kk: "k \<le> k*k" using k by simp
 have m: "?m \<le> ?p*k"
 proof -
   have h: "Suc k \<le> 2*k" using k by simp
   have H: "(card Q+1)*Suc k \<le> (card Q+1)*(2*k)" by (rule mult_left_mono[OF h]) simp
   show ?thesis unfolding dimension_def using H k by (simp add: algebra_simps; linarith)
 qed
 have lin: "?m \<le> ?p * (k*k)" by (rule order_trans[OF m mult_left_mono[OF kk]]) simp
 have sq: "?m*?m \<le> (?p*?p)*(k*k)" using mult_le_mono[OF m m] by (simp add: ac_simps)
 have w: "widthN ?m \<le> widthN ?p * (k*k)"
   unfolding widthN_def by (simp only: distrib_right mult.assoc; intro add_le_mono mult_left_mono; (simp only: lin sq mult.assoc[symmetric] sq[unfolded mult.assoc[symmetric]] lin[unfolded mult.assoc[symmetric]] | simp))
 have h: "Suc k \<le> 2*k" using k by simp
 have h2: "Suc k * Suc k \<le> 2*2*(k*k)" using mult_le_mono[OF h h] by (simp add: ac_simps)
 have base: "2 \<le> 2*(k*k)" using k by simp
 show ?thesis unfolding sizeN_def using base h2 mult_left_mono[OF w, of 2]
  by (simp only: distrib_right mult.assoc; linarith)
qed

lemma sizeN_scale:
 assumes h: "sizeN Q 1 \<le> N"
 obtains k where "0<k" "sizeN Q k \<le> N" "N \<le> sizeN Q 2 * (k*k)"
proof -
 let ?S = "{k. sizeN Q k \<le> N}"
 have fin: "finite ?S"
 proof (rule finite_subset[of _ "{..N}"])
  have leq: "i \<le> i*i" for i::nat by simp
  show "?S \<subseteq> {..N}" unfolding sizeN_def apply (intro subsetI)
    subgoal for i using leq[of i] by (simp; linarith)
    done
 qed simp
 have one: "1\<in>?S" using h by simp
 let ?k = "Max ?S"
 have k: "0<?k" using Max_ge[OF fin one] by simp
 have max: "?k\<in>?S" by (rule Max_in[OF fin]) (use one in auto)
 have h': "N < sizeN Q (Suc ?k)"
 proof (rule ccontr)
  assume "\<not> N < sizeN Q (Suc ?k)"
  then have "Suc ?k\<in>?S" by simp
  then show False using Max_ge[OF fin, of "Suc ?k"] by simp
 qed
 show ?thesis by (rule that[OF k _ order_trans[OF less_imp_le[OF h'] size_growth[OF k]]]) (use max in simp)
qed

lemma exponent:
 fixes N k C t :: nat
 assumes n: "N \<le> C * (k*k)" and l: "k*k*k \<le> 2*t"
 shows "N^3 \<le> (4*C^3) * t^2"
proof -
 have "N^3 \<le> (C*(k*k))^3" using n by (intro power_mono) auto
 also have "\<dots> = C^3 * (k*k*k)^2" by (simp add: power2_eq_square power3_eq_cube ac_simps)
 also have "\<dots> \<le> C^3 * (2*t)^2" by (intro mult_left_mono power_mono l) simp_all
 also have "\<dots> = (4*C^3)*t^2" by (simp add: power_mult_distrib ac_simps)
 finally show ?thesis .
qed

end
