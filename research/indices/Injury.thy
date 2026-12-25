theory Injury imports RTG_Arithmetic.Inversion RTG_Arithmetic.Depth_Minimization begin

section \<open>Uniform movable markers for a third-level matrix\<close>
text \<open>Coordinate n reserves the last time at which a row at most n made
progress. Time zero is an initial reservation. A new event releases all
earlier reservations. The parameter D can additionally release the present
reservation. Every positive membership test is witnessed at a finite stage.\<close>

definition third :: "matrix \<Rightarrow> bool" where
 "third R = (\<exists>i. \<forall>j. \<exists>k. R i j k)"
definition moves where
 "moves R n t = (t=0 \<or> (\<exists>i\<le>n. events (\<lambda>i j k. \<not> R i j k) t = Some i))"

lemma finite_moves:
 "finite {t. moves R n t} \<longleftrightarrow> (\<forall>i\<le>n. \<exists>j. \<forall>k. \<not> R i j k)"
proof -
  have e: "{t. moves R n t} = insert 0 (\<Union>i\<le>n. {t. events (\<lambda>i j k. \<not> R i j k) t = Some i})"
    by (auto simp: moves_def)
  show ?thesis unfolding e by (simp add: finite_UN row_finite Ball_def)
qed

type_synonym stage_test = "nat \<Rightarrow> nat \<Rightarrow> bool"
type_synonym release = "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool"
definition injury :: "matrix \<Rightarrow> release \<Rightarrow> stage_test" where
 "injury R D x s = (case prod_decode x of (n,t) \<Rightarrow>
   \<not> moves R n t \<or> (t<s \<and> moves R n s) \<or> D n x s)"
definition domain_of where "domain_of E x = (\<exists>s. E x (s::nat))"

lemma at_slot:
 "domain_of (injury R D) (prod_encode (n,t)) =
   (\<not> moves R n t \<or> (\<exists>s>t. moves R n s) \<or> (\<exists>s. D n (prod_encode (n,t)) s))"
 by (auto simp: domain_of_def injury_def)

lemma last_slot:
 assumes neg: "\<not> third R"
 shows "\<exists>x. fst (prod_decode x) = n \<and> domain_of (injury R D) x = (\<exists>s. D n x s)"
proof -
  let ?A = "{t. moves R n t}"
  have f: "finite ?A" using neg by (auto simp: third_def finite_moves)
  have m: "moves R n (Max ?A)" using Max_in[OF f] by (auto simp: moves_def)
  have u: "\<not> (\<exists>s>Max ?A. moves R n s)" using Max_ge[OF f] by force
  show ?thesis by (rule exI[of _ "prod_encode (n,Max ?A)"]) (simp add: at_slot m u)
qed

theorem cofinite_injury:
 assumes yes: "third R"
 shows "finite {x. \<not> domain_of (injury R D) x}"
proof -
  obtain i where i: "\<forall>j. \<exists>k. R i j k" using yes unfolding third_def by blast
  let ?A = "\<lambda>n. {t. moves R n t}"
  show ?thesis
  proof (rule finite_subset[of _ "(\<lambda>n. prod_encode (n, Max (?A n))) ` {..<i}"], rule subsetI)
    fix x assume a: "x \<in> {x. \<not> domain_of (injury R D) x}"
    obtain n t where nt: "prod_decode x = (n,t)" by (cases "prod_decode x") auto
    have x: "x=prod_encode (n,t)" using nt by (metis prod_decode_inverse)
    have both: "moves R n t \<and> (\<forall>s>t. \<not> moves R n s)"
      using a by (simp_all only: x mem_Collect_eq at_slot; blast)
    note m = conjunct1[OF both] and b = conjunct2[OF both]
    have f: "finite (?A n)" by (rule finite_subset[of _ "{..t}"]; use b in \<open>auto; meson not_le\<close>)
    have lt: "n<i" using finite_moves[THEN iffD1, OF f] i by (meson not_less)
    have max: "Max (?A n) = t" by (rule Max_eqI[OF f]; use m b in \<open>auto; meson not_le\<close>)
    show "x \<in> (\<lambda>n. prod_encode (n, Max (?A n))) ` {..<i}"
      by (rule image_eqI[where x=n]) (simp_all add: x max lt)
  qed simp
qed

theorem cofinite_complete_matrix:
 "finite {x. \<not> domain_of (injury R (\<lambda>_ _ _. False)) x} \<longleftrightarrow> third R"
proof
  assume f: "finite {x. \<not> domain_of (injury R (\<lambda>_ _ _. False)) x}"
  show "third R"
  proof (rule ccontr)
    assume neg: "\<not> third R"
    let ?X = "{x. \<not> domain_of (injury R (\<lambda>_ _ _. False)) x}"
    have sub: "UNIV \<subseteq> (\<lambda>x. fst (prod_decode x)) ` ?X"
    proof
      fix n :: nat assume "n\<in>UNIV"
      obtain x where a: "\<not>domain_of (injury R (\<lambda>_ _ _. False)) x" "fst (prod_decode x) = n"
        using last_slot[OF neg, where D="\<lambda>_ _ _. False" and n=n] by auto
      show "n \<in> (\<lambda>x. fst (prod_decode x)) ` ?X" using a by (intro image_eqI[of _ _ x]) auto
    qed
    show False using finite_subset[OF sub finite_imageI[OF f]] by simp
  qed
next
  show "third R \<Longrightarrow> finite {x. \<not> domain_of (injury R (\<lambda>_ _ _. False)) x}" by (rule cofinite_injury)
qed
end
