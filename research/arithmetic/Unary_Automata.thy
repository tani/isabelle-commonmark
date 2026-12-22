theory Unary_Automata
  imports Unary_Reflection
begin

section \<open>Finite-state readers over the one-letter alphabet\<close>

text \<open>Number the reachable states by natural numbers. The run at length
  zero specifies the initial state. The successor condition means a single
  fixed transition is performed for each letter. Values of the transition
  outside the finite range of the run do not affect the language.\<close>

definition unary_dfa :: "(nat \<Rightarrow> bool) \<Rightarrow> bool" where
  "unary_dfa P \<longleftrightarrow> (\<exists>r :: nat \<Rightarrow> nat. \<exists>step F.
    finite (range r) \<and> (\<forall>n. r (Suc n) = step (r n)) \<and> (\<forall>n. P n = (r n \<in> F)))"

lemma dfa_period:
  assumes "unary_dfa P"
  shows "upred P"
proof -
  obtain r :: "nat \<Rightarrow> nat" and step F where
    fin: "finite (range r)" and move: "\<And>n. r (Suc n) = step (r n)"
    and acc: "\<And>n. P n = (r n \<in> F)" using assms unfolding unary_dfa_def by blast
  have "\<not> inj r" using finite_imageD[OF fin] by auto
  then obtain i j where ij: "i < j" and same: "r i = r j"
    unfolding inj_def by (metis nat_neq_iff)
  have ext: "r (i+k) = r (j+k)" for k by (induction k) (simp_all add: same move)
  show ?thesis unfolding upred_def
  proof (rule exI[of _ "j-i"], rule conjI)
    show "0 < j-i" using ij by simp
    show "\<exists>b. \<forall>n\<ge>b. P (n+(j-i)) = P n"
    proof (intro exI[of _ i] allI impI)
      fix n assume "i \<le> n"
      then obtain k where n: "n = i+k" by (metis le_iff_add)
      have eq: "n+(j-i) = j+k" using ij n by linarith
      show "P (n+(j-i)) = P n" by (subst eq) (simp only: acc n ext)
    qed
  qed
qed

lemma period_dfa:
  assumes "upred P"
  shows "unary_dfa P"
proof -
  obtain p b where pos: "0 < p" and per: "\<And>n. b \<le> n \<Longrightarrow> P (n+p) = P n"
    using assms unfolding upred_def by auto
  let ?step = "\<lambda>s. if Suc s = b+p then b else Suc s"
  let ?r = "\<lambda>n. (?step ^^ n) 0"
  have move: "?r (Suc n) = ?step (?r n)" for n by simp
  have inv: "?r n < b+p \<and> (\<forall>k. P (?r n + k) = P (n+k))" for n
  proof (induction n)
    case 0 then show ?case using pos by simp
  next
    case (Suc n)
    have prev: "P (Suc (?r n)+k) = P (Suc n + k)" for k
      using Suc.IH[THEN conjunct2, rule_format, of "Suc k"] by simp
    show ?case
    proof (cases "Suc (?r n) = b+p")
      case True
      have wrap: "P (b+k) = P (Suc n+k)" for k
        using prev[of k] per[of "b+k"] True by (simp add: add.assoc add.commute add.left_commute)
      show ?thesis unfolding move using True pos wrap by simp
    next
      case False
      have small: "Suc (?r n) < b+p" using Suc.IH False by linarith
      show ?thesis unfolding move using False small prev by simp
    qed
  qed
  have f: "finite (range ?r)" by (rule finite_subset[of _ "{..<b+p}"]) (use inv in auto)
  have accept: "P n = (?r n \<in> {s. P s})" for n using inv[of n, THEN conjunct2, rule_format, of 0] by simp
  show ?thesis unfolding unary_dfa_def
    by (rule exI[of _ ?r], rule exI[of _ ?step], rule exI[of _ "{s. P s}"], intro conjI f allI move accept)
qed

theorem periodic_dfa: "upred P \<longleftrightarrow> unary_dfa P"
  using dfa_period period_dfa by blast

theorem factorial_dfa:
  assumes "sparse_shifts (offset e)"
  shows "(\<forall>P. unary_dfa P \<longrightarrow> unary_dfa (\<lambda>n. P (n + offset e n))) \<longleftrightarrow>
         (\<forall>i. finite {n. e n = Some i})"
  using factorial_reflection[OF assms] unfolding reflects_unary_def periodic_dfa .

end
