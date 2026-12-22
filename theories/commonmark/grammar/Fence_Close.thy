theory Fence_Close
  imports Compare Thematic
begin

section \<open>Fenced code termination with unary opening length\<close>

definition closing_probe :: "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow> scalar \<Rightarrow>
    (bool \<Rightarrow> ('i,'a,scalar) phrase) \<Rightarrow> ('i,'a,scalar) phrase" where
  "closing_probe i j u v dec c k = compare_run i j u v (\<lambda>a. dec a = c)
    (\<lambda>long _. if long then scan2_probe i j (\<lambda>a. dec a = c) (\<lambda>a. horizontal (dec a))
      (\<lambda>r. k (r = None)) else k False)"

lemma suffix_probe_empty:
  "((case dropWhile p xs of [] \<Rightarrow> None | x # _ \<Rightarrow> Some x) = None) = list_all p xs"
  by (induction xs) auto

lemma closing_probe_derives:
  assumes dis: "distinct [i,j,u,v]" and empty: "s j = []" "s v = []"
    and cap: "length (s i) \<le> n" "length (s u) \<le> n"
    and call: "derives n (k (length (s u) \<le> length (takeWhile (\<lambda>a. dec a = c) (s i)) \<and>
         list_all (\<lambda>a. horizontal (dec a)) (dropWhile (\<lambda>a. dec a = c) (s i)))) s out t"
  shows "derives n (closing_probe i j u v dec c k) s out t"
proof -
  have ij: "i \<noteq> j" using dis by simp
  show ?thesis unfolding closing_probe_def
    apply (rule compare_run_derives[OF dis empty cap])
    apply (cases "length (s u) \<le> length (takeWhile (\<lambda>a. dec a = c) (s i))")
     apply (simp only: if_True)
     apply (rule scan2_probe_derives[OF ij empty(1) cap(1)])
     using call apply (simp add: suffix_probe_empty)
    using call by simp
qed

end
