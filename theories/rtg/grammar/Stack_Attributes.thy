theory Stack_Attributes
  imports Main
begin

section \<open>Stack attributes and rankings\<close>

text \<open>A production inherits a family of stacks and synthesizes an updated
  family and an output word. Only the heads are visible to a prediction.
  Heights and ranks are used in proofs, not by the prediction.\<close>

type_synonym ('i,'a) store = "'i \<Rightarrow> 'a list"
type_synonym ('i,'a) tops = "'i \<Rightarrow> 'a option"

definition peek :: "('i,'a) store \<Rightarrow> ('i,'a) tops" where
  "peek s i = (case s i of [] \<Rightarrow> None | x # _ \<Rightarrow> Some x)"

definition fits :: "nat \<Rightarrow> ('i,'a) store \<Rightarrow> bool" where
  "fits n s \<longleftrightarrow> (\<forall>i. length (s i) \<le> n)"

lemma fits_push:
  "fits n s \<Longrightarrow> length (s i) < n \<Longrightarrow> fits n (s(i := a # s i))"
  by (auto simp: fits_def)

lemma fits_pop:
  "fits n s \<Longrightarrow> s i = a # xs \<Longrightarrow> fits n (s(i := xs))"
proof -
  assume fit: "fits n s" and top: "s i = a # xs"
  have "length (s i) \<le> n" using fit unfolding fits_def by blast
  then have "length xs \<le> n" by (simp add: top)
  with fit show ?thesis by (auto simp: fits_def)
qed

datatype 'i loop_rank = Consume 'i | Accumulate 'i | Consume2 'i 'i

fun decreases :: "'i loop_rank \<Rightarrow> ('i,'a) store \<Rightarrow> ('i,'a) store \<Rightarrow> bool" where
  "decreases (Consume i) s t = (length (t i) < length (s i))"
| "decreases (Accumulate i) s t = (length (s i) < length (t i))"
| "decreases (Consume2 i j) s t = (length (t i) + length (t j) < length (s i) + length (s j))"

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

definition transfer_store :: "'i \<Rightarrow> 'i \<Rightarrow> ('a \<Rightarrow> 'a) \<Rightarrow> ('i,'a) store \<Rightarrow> ('i,'a) store" where
  "transfer_store src dst cv s = s(src := [], dst := rev (map cv (s src)) @ s dst)"

lemma transfer_store_src: "src \<noteq> dst \<Longrightarrow> transfer_store src dst cv s src = []"
  by (simp add: transfer_store_def)

lemma transfer_store_dst:
  "src \<noteq> dst \<Longrightarrow> transfer_store src dst cv s dst = rev (map cv (s src)) @ s dst"
  by (simp add: transfer_store_def)

lemma transfer_store_other:
  "j \<noteq> src \<Longrightarrow> j \<noteq> dst \<Longrightarrow> transfer_store src dst cv s j = s j"
  by (simp add: transfer_store_def)

end
