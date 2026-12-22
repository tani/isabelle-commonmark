theory Averaging imports Crossing begin
text \<open>Sum over the same family at every cut. This avoids exchanging a
worst-case input and a sum of costs.\<close>
definition bits where "bits n = {xs::bool list. set xs \<subseteq> UNIV \<and> length xs = n}"
lemma bits_fin: "finite (bits n)" unfolding bits_def by (rule finite_lists_length_eq) simp
lemma bits_size: "card (bits n) = 2^n" unfolding bits_def by (subst card_lists_length_eq) simp_all
lemma bits_len: "xs\<in>bits n \<Longrightarrow> length xs = n" by (simp add: bits_def)

lemma short_lists:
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

definition dimension where "dimension Q k = (card Q + 1)*k+1"
lemma many_long:
 assumes f: "finite Q" and k: "0<k" and sz: "m=dimension Q k"
    and inj: "inj_on T (bits m)" and ok: "\<And>xs. xs\<in>bits m \<Longrightarrow> set (T xs) \<subseteq> Q"
 shows "k * card (bits m) \<le> 2 * (\<Sum>xs\<in>bits m. length (T xs))"
proof -
 let ?S = "{xs\<in>bits m. length (T xs) < k}"
 let ?L = "bits m - ?S"
 have sub: "T ` ?S \<subseteq> {ts. set ts \<subseteq> Q \<and> length ts \<le> k}" using ok by auto
 have si: "inj_on T ?S" by (rule inj_on_subset[OF inj]) auto
 have b1: "card ?S \<le> 2^((card Q + 1)*k)"
   using order_trans[OF card_mono[OF finite_lists_length_le[OF f] sub] short_lists[OF f]]
   by (simp add: card_image[OF si])
 have b2: "card (bits m) \<le> 2*card ?L"
   using b1 by (subst card_Diff_subset) (auto simp: bits_size bits_fin sz dimension_def power_Suc)
 have t: "k * card ?L \<le> (\<Sum>xs\<in>?L. length (T xs))"
    proof -
     have "(\<Sum>xs\<in>?L. k) \<le> (\<Sum>xs\<in>?L. length (T xs))" by (rule sum_mono) auto
     then show ?thesis by (simp add: mult.commute)
    qed
 have g: "(\<Sum>xs\<in>?L. length (T xs)) \<le> (\<Sum>xs\<in>bits m. length (T xs))"
    by (rule sum_mono2[OF bits_fin]) auto
 show ?thesis using mult_left_mono[OF b2, of k] t g by (simp; linarith)
qed
lemma cut_sum:
 assumes f: "finite I"
 shows "(\<Sum>i\<in>I. length (seqAt i es)) \<le> length es"
proof (induction es)
 case Nil show ?case by (simp add: seqAt_def)
next
 case (Cons e es)
 have eq: "length (seqAt i (e#es)) = (if i=fst e then 1 else 0) + length (seqAt i es)" for i
   by (simp add: seqAt_def split: if_splits)
 show ?case using Cons.IH by (simp add: eq sum.distrib sum.delta f split: if_splits)
qed

theorem sum_cuts:
 fixes E :: "bool list \<Rightarrow> (nat \<times> 'q) list"
 assumes q: "finite Q" and k: "0<k" and sz: "m=dimension Q k"
  and ok: "\<And>xs. xs\<in>bits m \<Longrightarrow> snd ` set (E xs) \<subseteq> Q"
  and inj: "\<And>i. i\<in>I \<Longrightarrow> inj_on (\<lambda>xs. seqAt i (E xs)) (bits m)"
  and f: "finite I"
 shows "\<exists>xs\<in>bits m. k * card I \<le> 2 * length (E xs)"
proof -
 let ?L = "\<lambda>i xs. length (seqAt i (E xs))"
 have one: "k * card (bits m) \<le> 2 * (\<Sum>xs\<in>bits m. ?L i xs)" if "i\<in>I" for i
   by (rule many_long[OF q k sz inj[OF that]]) (use ok in \<open>fastforce simp: seqAt_def\<close>)
 have h: "(\<Sum>xs\<in>bits m. k * card I) \<le> (\<Sum>xs\<in>bits m. 2 * length (E xs))"
 proof -
  have "(\<Sum>xs\<in>bits m. k * card I) = (\<Sum>i\<in>I. k * card (bits m))" by (simp add: ac_simps)
  also have "\<dots> \<le> (\<Sum>i\<in>I. 2 * (\<Sum>xs\<in>bits m. ?L i xs))" by (rule sum_mono[OF one])
  also have "\<dots> = (\<Sum>xs\<in>bits m. 2 * (\<Sum>i\<in>I. ?L i xs))"
    by (simp only: sum_distrib_left[symmetric] sum.swap[of _ I "bits m"])
  also have "\<dots> \<le> (\<Sum>xs\<in>bits m. 2 * length (E xs))" by (intro sum_mono mult_left_mono cut_sum f) simp_all
  finally show ?thesis .
 qed
 show ?thesis
 proof (rule ccontr)
   assume neg: "\<not>(\<exists>xs\<in>bits m. k * card I \<le> 2 * length (E xs))"
   have ne: "bits m\<noteq>{}" using bits_size[of m] by auto
   have "(\<Sum>xs\<in>bits m. 2 * length (E xs)) < (\<Sum>xs\<in>bits m. k * card I)"
    by (rule sum_strict_mono[OF bits_fin ne]) (use neg in auto)
   then show False using h by simp
 qed
qed
end
