theory Cost
  imports Script
begin

section \<open>A polynomial budget for structured control\<close>

text \<open>A script is fixed independently of the input. Sequential composition
  adds costs, inspection selects from a finite family, and only a loop
  introduces a further factor depending on the tape width. These counts
  include all dispatches up to (but not including) the continuation.\<close>

primrec work :: "nat \<Rightarrow> ('i,'a,'out) script \<Rightarrow> nat" where
  "work n Skip = 1"
| "work n (Put i x) = 1"
| "work n (Toss i) = 1"
| "work n (Send c) = 1"
| "work n (a ;;> b) = 1 + work n a + work n b"
| "work n (Inspect f) = 1 + Max (range (\<lambda>v. work n (f v)))"
| "work n (Loop R g a) = 1 + (2 * n + 1) * (1 + work n a)"

primrec nesting :: "('i,'a,'out) script \<Rightarrow> nat" where
  "nesting Skip = 0"
| "nesting (Put i x) = 0"
| "nesting (Toss i) = 0"
| "nesting (Send c) = 0"
| "nesting (a ;;> b) = max (nesting a) (nesting b)"
| "nesting (Inspect f) = Max (range (\<lambda>v. nesting (f v)))"
| "nesting (Loop R g a) = Suc (nesting a)"

lemma branch_bound:
  fixes f :: "'a::finite \<Rightarrow> nat"
  shows "f x \<le> Max (range f)"
  by (rule Max_ge) auto

lemma work_polynomial:
  fixes a :: "('i::finite,'a::finite,'out) script"
  assumes "nesting a \<le> d"
  shows "work n a \<le> work 0 a * (2 * n + 1) ^ d"
  using assms
proof (induction a arbitrary: d)
  case (Seq a b)
  have one: "1 \<le> (2 * n + 1) ^ d" by simp
  have a: "work n a \<le> work 0 a * (2 * n + 1) ^ d" by (rule Seq.IH(1)) (use Seq.prems in simp)
  have b: "work n b \<le> work 0 b * (2 * n + 1) ^ d" by (rule Seq.IH(2)) (use Seq.prems in simp)
  show ?case using add_mono[OF add_mono[OF one a] b] by (simp add: distrib_right)
next
  case (Inspect f)
  have one: "1 \<le> (2 * n + 1) ^ d" by simp
  have bound: "Max (range (\<lambda>v. work n (f v))) \<le> Max (range (\<lambda>v. work 0 (f v))) * (2 * n + 1) ^ d"
  proof (rule Max.boundedI, simp, simp, erule rangeE, hypsubst)
    fix v
    have depth: "nesting (f v) \<le> d"
      using branch_bound[of "\<lambda>v. nesting (f v)" v] Inspect.prems by simp
    show "work n (f v) \<le> Max (range (\<lambda>v. work 0 (f v))) * (2 * n + 1) ^ d"
      by (rule order_trans[OF Inspect.IH[OF rangeI depth]], rule mult_right_mono)
        (use branch_bound[of "\<lambda>v. work 0 (f v)" v] in simp_all)
  qed
  show ?case using add_mono[OF one bound] by (simp add: distrib_right)
next
  case (Loop R g a)
  obtain k where k: "d = Suc k" using Loop.prems by (cases d) auto
  have one: "1 \<le> (2 * n + 1) ^ k" by simp
  have b: "work n a \<le> work 0 a * (2 * n + 1) ^ k"
    by (rule Loop.IH) (use Loop.prems k in simp)
  have body: "(2 * n + 1) * (1 + work n a) \<le> (1 + work 0 a) * (2 * n + 1) ^ d"
    using mult_left_mono[OF add_mono[OF one b], of "2 * n + 1"]
    by (simp add: k algebra_simps)
  have final: "1 \<le> (2 * n + 1) ^ d" by simp
  show ?case using add_mono[OF final body] by (simp add: distrib_right)
qed simp_all

subsection \<open>Credit remaining on a back edge\<close>

fun rank_value :: "nat \<Rightarrow> 'i loop_rank \<Rightarrow> ('i,'a) store \<Rightarrow> nat" where
  "rank_value n (Consume i) s = length (s i)"
| "rank_value n (Accumulate i) s = n - length (s i)"
| "rank_value n (Consume2 i j) s = length (s i) + length (s j)"

lemma rank_value_bound:
  "fits n s \<Longrightarrow> rank_value n R s \<le> 2 * n"
  by (cases R; auto simp: fits_def mult_2 trans_le_add2 intro: add_mono)

lemma rank_value_drop:
  assumes "fits n t" "decreases R s t"
  shows "rank_value n R t < rank_value n R s"
proof (cases R)
  case (Accumulate i)
  have "length (t i) \<le> n" using assms(1) unfolding fits_def by blast
  then show ?thesis using assms(2) by (simp add: Accumulate; arith)
qed (use assms(2) in auto)

text \<open>The guard can fail after an iteration that restores the entire
  input. Reserve one extra iteration for this case, and count the final
  unsuccessful test separately.\<close>

definition credit :: "nat \<Rightarrow> 'i loop_rank \<Rightarrow> (('i,'a) tops \<Rightarrow> bool) \<Rightarrow> ('i,'a) store \<Rightarrow> nat" where
  "credit n R g s = (if g (peek s) then Suc (rank_value n R s) else 0)"

lemma credit_drop:
  assumes "g (peek s)" "fits n t" "g (peek t) \<Longrightarrow> decreases R s t"
  shows "Suc (credit n R g t) \<le> credit n R g s"
  using assms by (auto simp: credit_def Suc_le_eq intro: rank_value_drop)

fun remaining :: "nat \<Rightarrow> ('i,'a,'out) script \<Rightarrow> ('i,'a) store \<Rightarrow> nat" where
  "remaining n (Loop R g a) s = 1 + credit n R g s * (1 + work n a)"
| "remaining n a s = work n a"

lemma remaining_bound:
  assumes "fits n s"
  shows "remaining n a s \<le> work n a"
proof (cases a)
  case (Loop R g b)
  have "credit n R g s \<le> 2 * n + 1"
    using rank_value_bound[OF assms, of R] by (simp add: credit_def)
  then show ?thesis unfolding Loop by (simp only: remaining.simps work.simps; intro add_mono mult_right_mono; simp)
qed simp_all

lemma remaining_seq:
  assumes "fits n s" "fits n t"
  shows "1 + (remaining n a s + remaining n b t) \<le> remaining n (a ;;> b) s"
  using add_mono[OF remaining_bound[OF assms(1), of a] remaining_bound[OF assms(2), of b]] by simp

lemma remaining_inspect:
  fixes f :: "('i::finite,'a::finite) tops \<Rightarrow> ('i,'a,'out) script"
  assumes "fits n s"
  shows "1 + remaining n (f (peek s)) s \<le> remaining n (Inspect f) s"
  using order_trans[OF remaining_bound[OF assms, of "f (peek s)"]
    branch_bound[of "\<lambda>v. work n (f v)" "peek s"]] by simp

lemma remaining_loop:
  assumes "g (peek s)" "fits n s" "fits n t" "g (peek t) \<Longrightarrow> decreases R s t"
  shows "1 + (remaining n a s + remaining n (Loop R g a) t) \<le> remaining n (Loop R g a) s"
proof -
  have b: "Suc (credit n R g t) * (1 + work n a) \<le> credit n R g s * (1 + work n a)"
    by (rule mult_right_mono[OF credit_drop[where g=g, OF assms(1,3,4)]]) simp_all
  show ?thesis using b remaining_bound[OF assms(2), of a]
    by (simp only: remaining.simps mult_Suc; linarith)
qed

end
