theory Unary_Reflection
  imports Main
begin

section \<open>Regular observations of sparse changes in unary length\<close>

text \<open>Unary regular languages are represented by ultimately periodic
  predicates on lengths. No effectiveness condition is imposed here. We
  work at the level of these predicates, independently of any machine.\<close>

definition upred :: "(nat \<Rightarrow> bool) \<Rightarrow> bool" where
  "upred P \<longleftrightarrow> (\<exists>p>0. \<exists>b. \<forall>n\<ge>b. P (n+p) = P n)"

definition reflects_unary :: "(nat \<Rightarrow> nat) \<Rightarrow> bool" where
  "reflects_unary f \<longleftrightarrow> (\<forall>P. upred P \<longrightarrow> upred (\<lambda>n. P (f n)))"

definition sparse_shifts :: "(nat \<Rightarrow> nat) \<Rightarrow> bool" where
  "sparse_shifts d \<longleftrightarrow> (\<forall>k>0. \<exists>b. \<forall>n\<ge>b. d n \<noteq> 0 \<longrightarrow> d (n+k) = 0)"

lemma repeat_period:
  fixes P :: "nat \<Rightarrow> bool"
  assumes per: "\<And>x. b \<le> x \<Longrightarrow> P (x+p) = P x" and nb: "b \<le> n"
  shows "P (n+p*j) = P n"
proof (induction j)
  case 0 show ?case by simp
next
  case (Suc j)
  have "P (n+p*j+p) = P (n+p*j)" by (rule per) (use nb in simp)
  then show ?case using Suc.IH by (simp add: add.assoc add.left_commute add.commute)
qed

lemma finite_exceptions:
  "finite {n::nat. P n} \<longleftrightarrow> (\<exists>b. \<forall>n\<ge>b. \<not> P n)"
  unfolding finite_nat_set_iff_bounded by (meson mem_Collect_eq not_le)

lemma shifts_sufficient:
  assumes fin: "\<And>p. 0 < p \<Longrightarrow> finite {n. \<not> p dvd d n}"
  shows "reflects_unary (\<lambda>n. n + d n)"
proof (unfold reflects_unary_def, intro allI impI)
  fix P assume "upred P"
  then obtain p b where pos: "0 < p" and per: "\<And>n. b \<le> n \<Longrightarrow> P (n+p) = P n"
    by (auto simp: upred_def)
  obtain c where c: "\<And>n. c \<le> n \<Longrightarrow> p dvd d n"
    using fin[OF pos] unfolding finite_exceptions by blast
  have eq: "P (n+d n) = P n" if "max b c \<le> n" for n
  proof -
    have bn: "b \<le> n" using that by simp
    have cn: "c \<le> n" using that by simp
    obtain j where dj: "d n = p*j" using c[OF cn] by (auto elim: dvdE)
    show ?thesis unfolding dj by (rule repeat_period[where P=P and p=p, OF per bn])
  qed
  show "upred (\<lambda>n. P (n + d n))"
    unfolding upred_def by (intro exI[of _ p] conjI pos exI[of _ "max b c"] allI impI)
      (simp add: eq per)
qed

lemma short_test:
  fixes d :: "nat \<Rightarrow> nat"
  assumes sparse: "sparse_shifts d" and pos: "p > 0"
    and obs: "upred (\<lambda>n. (n+d n) mod p = r)"
  shows "finite {n. n mod p = r \<and> \<not> p dvd d n}"
proof -
  let ?P = "\<lambda>n. (n+d n) mod p = r"
  obtain q b where q: "q > 0" and per: "\<And>n. b \<le> n \<Longrightarrow> ?P (n+q) = ?P n"
    using obs unfolding upred_def by auto
  have qp: "0 < q*p" using pos q by simp
  obtain c where c: "\<And>n. c \<le> n \<Longrightarrow> d n \<noteq> 0 \<Longrightarrow> d (n+q*p) = 0"
    using sparse qp unfolding sparse_shifts_def by blast
  show ?thesis unfolding finite_exceptions
  proof (intro exI[of _ "max b c"] allI impI notI)
    fix n assume nb: "max b c \<le> n" and bad: "n mod p = r \<and> \<not> p dvd d n"
    have nz: "d n \<noteq> 0" using bad by (metis dvd_0_right)
    have zero: "d (n+q*p) = 0" by (rule c[OF _ nz]) (use nb in simp)
    have later: "?P (n+q*p)" using zero bad by simp
    have n0: "b \<le> n" using nb by simp
    have earlier: "?P n" using repeat_period[where P="?P" and p=q and j=p, OF per n0] later by simp
    have "(n+d n) mod p = n mod p" using earlier bad by simp
    then have "p dvd d n" by (simp add: mod_eq_dvd_iff_nat)
    with bad show False by simp
  qed
qed

theorem sparse_reflection:
  assumes sparse: "sparse_shifts d"
  shows "reflects_unary (\<lambda>n. n + d n) \<longleftrightarrow> (\<forall>p>0. finite {n. \<not> p dvd d n})"
proof
  assume rr: "reflects_unary (\<lambda>n. n + d n)"
  show "\<forall>p>0. finite {n. \<not> p dvd d n}"
  proof (intro allI impI)
    fix p :: nat assume p: "0 < p"
    have test: "upred (\<lambda>n. n mod p = r)" for r
      unfolding upred_def by (intro exI[of _ p] conjI p exI[of _ 0]) simp
    have fin: "finite {n. n mod p = r \<and> \<not> p dvd d n}" for r
      by (rule short_test[OF sparse p]) (use rr test[of r] in \<open>auto simp: reflects_unary_def\<close>)
    have u: "finite (\<Union>r<p. {n. n mod p = r \<and> \<not> p dvd d n})"
      by (rule finite_UN_I) (simp_all add: fin)
    show "finite {n. \<not> p dvd d n}" by (rule finite_subset[OF _ u]) (auto intro: mod_less_divisor[OF p])
  qed
next
  show "(\<forall>p>0. finite {n. \<not> p dvd d n}) \<Longrightarrow> reflects_unary (\<lambda>n. n + d n)"
    by (rule shifts_sufficient) blast
qed

section \<open>Factorial coding of countably many event streams\<close>

definition offset :: "(nat \<Rightarrow> nat option) \<Rightarrow> nat \<Rightarrow> nat" where
  "offset e n = (case e n of None \<Rightarrow> 0 | Some i \<Rightarrow> fact (Suc i))"

lemma visible_prefix:
  "\<not> (fact (Suc (Suc k)) :: nat) dvd offset e n \<longleftrightarrow> (\<exists>i\<le>k. e n = Some i)"
proof (cases "e n")
  case None then show ?thesis by (simp add: offset_def)
next
  case (Some i)
  show ?thesis
  proof (cases "i \<le> k")
    case True
    have lt: "(fact (Suc i)::nat) < fact (Suc (Suc k))" by (rule fact_less_mono) (use True in auto)
    have no: "\<not> (fact (Suc (Suc k))::nat) dvd fact (Suc i)"
      using lt dvd_imp_le[of "fact (Suc (Suc k))" "fact (Suc i)" ] by auto
    show ?thesis using Some True no by (auto simp: offset_def)
  next
    case False
    have yes: "(fact (Suc (Suc k))::nat) dvd fact (Suc i)" by (rule fact_dvd) (use False in simp)
    show ?thesis using Some False yes by (auto simp: offset_def)
  qed
qed

theorem factorial_reflection:
  assumes sparse: "sparse_shifts (offset e)"
  shows "reflects_unary (\<lambda>n. n + offset e n) \<longleftrightarrow> (\<forall>i. finite {n. e n = Some i})"
  unfolding sparse_reflection[OF sparse]
proof
  assume fin: "\<forall>p>0. finite {n. \<not> p dvd offset e n}"
  show "\<forall>i. finite {n. e n = Some i}"
  proof
    fix i :: nat
    have f: "finite {n. \<not> (fact (Suc (Suc i)) :: nat) dvd offset e n}" by (rule fin[rule_format]) simp
    show "finite {n. e n = Some i}" by (rule finite_subset[OF _ f]) (auto simp only: subset_iff mem_Collect_eq visible_prefix)
  qed
next
  assume fin: "\<forall>i. finite {n. e n = Some i}"
  show "\<forall>p>0. finite {n. \<not> p dvd offset e n}"
  proof (intro allI impI)
    fix p :: nat assume p: "0 < p"
    have f: "finite (\<Union>i<p. {n. e n = Some i})" by (rule finite_UN_I) (use fin in auto)
    have incl: "{n. \<not> p dvd offset e n} \<subseteq> (\<Union>i<p. {n. e n = Some i})"
    proof
      fix n assume bad: "n \<in> {n. \<not> p dvd offset e n}"
      then obtain i where i: "e n = Some i" by (cases "e n") (auto simp: offset_def)
      have "i < p"
      proof (rule ccontr)
        assume "\<not> i < p"
        then have "p dvd (fact (Suc i) :: nat)" by (intro dvd_fact) (use p in auto)
        then show False using bad by (simp add: offset_def i)
      qed
      then show "n \<in> (\<Union>i<p. {n. e n = Some i})" using i by auto
    qed
    show "finite {n. \<not> p dvd offset e n}" by (rule finite_subset[OF incl f])
  qed
qed

end
