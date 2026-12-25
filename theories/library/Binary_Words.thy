theory Binary_Words
  imports Main
begin

section \<open>Counting binary words and bounded lists\<close>

definition bits where "bits n = {xs::bool list. set xs \<subseteq> UNIV \<and> length xs = n}"
lemma bits_fin: "finite (bits n)" unfolding bits_def by (rule finite_lists_length_eq) simp
lemma bits_size: "card (bits n) = 2^n" unfolding bits_def by (subst card_lists_length_eq) simp_all
lemma bits_len: "xs\<in>bits n \<Longrightarrow> length xs = n" by (simp add: bits_def)

lemma card_short_lists_bound:
 assumes q: "finite Q"
 shows "card {xs. set xs \<subseteq> Q \<and> length xs \<le> m} \<le> (2::nat)^((card Q + 1)*m)"
proof -
 let ?q = "card Q"
 have h: "(\<Sum>i\<le>m. ?q^i) \<le> (?q+1)^m"
 proof (induction m)
  case 0 then show ?case by simp
 next
  case (Suc m)
  have "?q^m \<le> (?q+1)^m" by (rule power_mono) auto
  then have "?q^m * ?q \<le> (?q+1)^m * ?q" by simp
  then show ?case using Suc.IH by (simp add: power_Suc distrib_left sum.atMost_Suc; intro add_le_mono mult_left_mono power_mono; simp)
 qed
 have bound: "n+1 \<le> (2::nat)^(n+1)" for n by (rule less_imp_le[OF less_exp])
 show ?thesis unfolding card_lists_length_le[OF q] power_mult
   by (rule order_trans[OF h], rule power_mono[OF bound]) simp
qed

end
