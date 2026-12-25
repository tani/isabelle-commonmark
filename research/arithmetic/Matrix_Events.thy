theory Matrix_Events imports Unary_Automata "HOL-Library.Nat_Bijection" begin

type_synonym matrix = "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool"
definition fails :: "matrix \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "fails R i j s = (\<forall>u\<le>j. \<exists>v\<le>s. \<not> R i u v)"
definition tick :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "tick i j s = (prod_encode (fact (Suc i),prod_encode (i,prod_encode (j,s))))^2"

lemma tick_inj[simp]: "(tick i j s = tick l k t) = (i=l \<and> j=k \<and> s=t)"
  by (auto simp: tick_def power_eq_iff_eq_base)

definition pulse where
  "pulse R i j s = (fails R i j s \<and> (\<forall>t<s. \<not> fails R i j t))"

definition events :: "matrix \<Rightarrow> nat \<Rightarrow> nat option" where
  "events R n = (if \<exists>i j s. n = tick i j s \<and> pulse R i j s
    then Some (THE i. \<exists>j s. n = tick i j s \<and> pulse R i j s) else None)"

lemma occurs: "events R n = Some i \<longleftrightarrow> (\<exists>j s. n = tick i j s \<and> pulse R i j s)"
proof -
  have eq: "events R (tick a b c) = Some a" if "pulse R a b c" for a b c
  proof -
    have u: "(THE i. a = i \<and> pulse R i b c) = a" by (rule the_equality) (use that in auto)
    show ?thesis using that by (simp add: events_def u)
  qed
  show ?thesis
    by (cases "\<exists>i j s. n = tick i j s \<and> pulse R i j s") (metis eq option.inject, auto simp: events_def)
qed

lemma sparse_events: "sparse_shifts (offset (events R))"
proof (unfold sparse_shifts_def, intro allI impI)
  fix k::nat assume k: "k>0"
  have sq: "\<exists>u::nat. n=u^2" if "offset (events R) n \<noteq> 0" for n
    using that by (cases "events R n") (auto simp: offset_def occurs tick_def)
  show "\<exists>b. \<forall>n\<ge>b. offset (events R) n \<noteq> 0 \<longrightarrow> offset (events R) (n+k) = 0"
  proof (intro exI[of _ "k^2"] allI impI, rule ccontr)
    fix n assume a: "k^2 \<le> n" and b: "offset (events R) n \<noteq> 0" and c: "offset (events R) (n+k) \<noteq> 0"
    obtain u v where h: "n=u^2" "n+k=v^2" using sq[OF b] sq[OF c] by blast
    have ku: "k \<le> u" using a h(1) by simp
    have "Suc u \<le> v" using h k by (metis Suc_leI less_add_same_cancel1 power_less_imp_less_base zero_le)
    then have "(u+1)^2 \<le> v^2" by (intro power_mono) auto
    then show False using h \<open>k \<le> u\<close> by (simp add: power2_eq_square algebra_simps; arith)
  qed
qed

lemma row_finite:
  "finite {n. events R n = Some i} \<longleftrightarrow> (\<exists>j. \<forall>k. R i j k)"
proof
  assume fin: "finite {n. events R n = Some i}"
  show "\<exists>j. \<forall>k. R i j k"
  proof (rule ccontr)
    assume neg: "\<not>(\<exists>j. \<forall>k. R i j k)"
    obtain f where f: "\<And>u. \<not>R i u (f u)" using neg by (metis choice)
    let ?s = "\<lambda>j. LEAST t. fails R i j t"
    have p: "pulse R i j (?s j)" for j
    proof -
      have "fails R i j (Max (f ` {..j}))"
        unfolding fails_def by (intro allI impI; rename_tac u; rule_tac x="f u" in exI; auto simp: f intro: Max_ge)
      then show ?thesis unfolding pulse_def by (meson LeastI not_less_Least)
    qed
    have "finite (range (\<lambda>j. tick i j (?s j)))"
      by (rule finite_subset[OF _ fin]) (auto simp: occurs p)
    then have "finite (UNIV::nat set)" by (rule finite_imageD) (simp add: inj_on_def)
    then show False by simp
  qed
next
  assume "\<exists>j. \<forall>k. R i j k"
  then obtain j where j: "\<forall>k. R i j k" by blast
  let ?f = "\<lambda>u. tick i u (LEAST t. fails R i u t)"
  have sub: "{n. events R n = Some i} \<subseteq> ?f ` {..<j}"
  proof
    fix n assume "n \<in> {n. events R n = Some i}"
    then obtain u s where n: "n=tick i u s" and h: "fails R i u s" "\<forall>t<s. \<not>fails R i u t"
      by (auto simp: occurs pulse_def)
    have l: "(LEAST t. fails R i u t) = s" by (rule Least_equality) (use h in blast, meson h(2) not_le)
    have "u<j" using h j unfolding fails_def by (meson not_le)
    then show "n \<in> ?f ` {..<j}" by (intro image_eqI[where x=u]) (simp_all add: n l)
  qed
  show "finite {n. events R n = Some i}" by (rule finite_subset[OF sub]) simp
qed
theorem regular_preimages:
  "(\<forall>P. unary_dfa P \<longrightarrow> unary_dfa (\<lambda>n. P (n + offset (events R) n))) \<longleftrightarrow>
   (\<forall>i. \<exists>j. \<forall>k. R i j k)"
  by (simp only: factorial_dfa[OF sparse_events] row_finite)

end
