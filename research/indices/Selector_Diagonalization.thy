theory Selector_Diagonalization imports Injury begin

type_synonym evaluator = "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat option"

section \<open>Diagonalization against deciders\<close>

definition total_code :: "evaluator \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> bool" where
 "total_code U n f = ((\<forall>x. \<exists>s. U n x s = Some (f x)) \<and>
   (\<forall>x s y. U n x s = Some y \<longrightarrow> y = f x))"
definition recursive_in where
 "recursive_in U E = (\<exists>n. total_code U n (\<lambda>x. if domain_of E x then 1 else 0))"
definition negative :: "evaluator \<Rightarrow> release" where
 "negative U n x s = (U n x s = Some 0)"

lemma defeat_deciders:
 assumes neg: "\<not>third R"
 shows "\<not>recursive_in U (injury R (negative U))"
proof
  let ?E = "injury R (negative U)"
  assume "recursive_in U ?E"
  then obtain n where n: "total_code U n (\<lambda>x. if domain_of ?E x then 1 else 0)"
    unfolding recursive_in_def by blast
  obtain x where x: "domain_of ?E x = (\<exists>s. U n x s = Some 0)"
    using last_slot[OF neg, where D="negative U" and n=n] unfolding negative_def by blast
  note hit = spec[OF conjunct1[OF n[unfolded total_code_def]], of x]
  note uniq = spec[OF conjunct2[OF n[unfolded total_code_def]], of x]
  show False
  proof (cases "domain_of ?E x")
    case True
    obtain s where eq: "U n x s=Some 0" using x True by blast
    show False using uniq[rule_format, OF eq] True by simp
  next
    case False
    have "\<exists>s. U n x s=Some 0" using hit False by simp
    with x False show False by blast
  qed
qed

text \<open>The even programs are the original evaluator. An odd program
has a finite list of exceptions and accepts everywhere else.\<close>
definition masks :: "evaluator \<Rightarrow> evaluator" where
 "masks U n x s = (if even n then U (n div 2) x s
    else Some (if x \<in> set_decode (n div 2) then 0 else 1))"

theorem injury_recursive_iff:
 "recursive_in (masks U) (injury R (negative (masks U))) \<longleftrightarrow> third R"
proof
  show "recursive_in (masks U) (injury R (negative (masks U))) \<Longrightarrow> third R"
    by (meson defeat_deciders)
next
  assume y: "third R"
  let ?E = "injury R (negative (masks U))"
  let ?X = "{x. \<not> domain_of ?E x}"
  have f: "finite ?X" by (rule cofinite_injury[OF y])
  show "recursive_in (masks U) ?E" unfolding recursive_in_def total_code_def
    by (rule exI[of _ "2*set_encode ?X + 1"]) (simp add: masks_def f)
qed

section \<open>Direct diagonalization against inverse-image compilers\<close>

definition modulus_at :: "nat \<Rightarrow> nat" where "modulus_at x = fact (Suc (Suc x))"
definition predict_by :: "evaluator \<Rightarrow> release" where
 "predict_by U n x s = (\<forall>r<modulus_at x. \<exists>t\<le>s. \<exists>a.
   U n (residue (modulus_at x) r) t = Some a \<and> pre a \<le> s)"

lemma eventually_predict:
 assumes c: "total_code U n C"
 shows "\<exists>s. predict_by U n x s"
proof -
  let ?p = "modulus_at x"
  obtain T where T: "\<And>d. U n d (T d) = Some (C d)"
    using c unfolding total_code_def by (metis choice)
  let ?a = "\<lambda>r. T (residue ?p r) + pre (C (residue ?p r))"
  let ?s = "Max (?a ` {..<?p})"
  show ?thesis unfolding predict_by_def
  proof (rule exI[of _ ?s], rule allI, rule impI)
    fix r assume r: "r<?p"
    have b: "?a r \<le> ?s" by (rule Max_ge, simp, rule imageI, simp add: r)
    show "\<exists>t\<le>?s. \<exists>a. U n (residue ?p r) t = Some a \<and> pre a \<le> ?s"
      by (rule exI[of _ "T (residue ?p r)"]) (use b in \<open>auto simp: T\<close>)
  qed
qed

lemma predict_by_cutoff_bound:
 assumes c: "total_code U n C" and p: "predict_by U n x s"
 shows "cutoff C (modulus_at x) \<le> s"
proof -
  have pos: "0<modulus_at x" by (simp add: modulus_at_def)
  show ?thesis unfolding cutoff_def
    by (rule Max.boundedI; use pos c p in \<open>auto simp: total_code_def predict_by_def; metis\<close>)
qed

lemma protected:
 assumes neg: "\<not>third R"
 shows "\<exists>x. \<forall>s. injury R D x s = D n x s"
proof -
  let ?A = "{t. moves R n t}"
  have f: "finite ?A" using neg by (auto simp: third_def finite_moves)
  have m: "moves R n (Max ?A)" using Max_in[OF f] by (auto simp: moves_def)
  have u: "\<And>s. Max ?A < s \<Longrightarrow> \<not>moves R n s" using Max_ge[OF f] by force
  show ?thesis by (rule exI[of _ "prod_encode (n,Max ?A)"]) (auto simp: injury_def m dest: u)
qed

theorem defeat_selectors:
 assumes neg: "\<not>third R"
 shows "\<not> builds U (shifted (single (injury R (predict_by U))))"
proof
  let ?E = "injury R (predict_by U)"
  assume "builds U (shifted (single ?E))"
  then obtain n C where inv: "inverse_codes (shifted (single ?E)) C"
    and c: "total_code U n C" unfolding builds_def total_code_def by blast
  obtain x where x: "\<And>s. ?E x s = predict_by U n x s"
    using protected[OF neg, where D="predict_by U" and n=n] by blast
  have "recover C (single ?E) x"
    by (subst selector_to_enumeration[OF inv], use x eventually_predict[OF c, of x] in blast)
  then obtain t where t: "t < cutoff C (modulus_at x)" "single ?E t = Some x"
    unfolding recover_def modulus_at_def by blast
  then obtain s where s: "t=tick x 0 s" "predict_by U n x s" using single_iff x by blast
  show False using predict_by_cutoff_bound[OF c s(2)] tick_bounds(3)[OF s(1)] t(1) by arith
qed

end
