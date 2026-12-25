theory Equality_Grid
  imports Backtick_Runs LBT_Library.Binary_Words
begin

section \<open>Encoding equality by pairs of runs\<close>

text \<open>A bit chooses one of two disjoint pairs with equal sum. Thus every
row has the same width, including off-diagonal inputs. Zero runs make
arbitrary padding without contributing to the duplicate test.\<close>
definition pairN :: "nat \<Rightarrow> bool \<Rightarrow> nat list" where
 "pairN m x = (if x then [4*m+1,4*m+4] else [4*m+2,4*m+3])"
fun keysN where
 "keysN [] = []"
| "keysN (x#xs) = pairN (length xs) x @ keysN xs"
definition widthN where "widthN m = 4*m*m + 3*m"
lemma width_keys: "length (runs (keysN xs)) = widthN (length xs)"
 by (induction xs) (auto simp: pairN_def widthN_def algebra_simps)
lemma keys_bounds: "v\<in>set (keysN xs) \<Longrightarrow> 0<v \<and> v \<le> 4*length xs"
 by (induction xs) (auto simp: pairN_def split: if_splits)
lemma disjoint_new:
 assumes "length xs = m"
 shows "set (pairN m x) \<inter> set (keysN xs) = {}"
 using keys_bounds[of _ xs] assms by (auto simp: pairN_def split: if_splits; fastforce)
lemma unique_keys: "distinct (keysN xs)"
 proof -
 have p: "distinct (pairN n x)" for n x by (cases x) (auto simp: pairN_def)
 show ?thesis by (induction xs) (simp_all add: disjoint_new[OF HOL.refl] p)
qed
lemma keys_cross:
 "length xs = length ys \<Longrightarrow> (set (keysN xs) \<inter> set (keysN (map Not ys)) = {} \<longleftrightarrow> xs=ys)"
proof (induction xs arbitrary: ys)
 case Nil then show ?case by simp
next
 case (Cons x xs)
 then obtain y zs where y: "ys=y#zs" "length xs=length zs" by (cases ys) auto
 have e: "set (pairN (length xs) x) \<inter> set (pairN (length zs) (\<not>y)) = {} \<longleftrightarrow> x=y"
    using y(2) by (cases x; cases y; auto simp: pairN_def)
 have g: "set (pairN (length xs) x) \<inter> set (keysN (map Not zs)) = {}"
    by (rule disjoint_new) (simp add: y)
 have h: "set (pairN (length zs) (\<not>y)) \<inter> set (keysN xs) = {}"
    by (rule disjoint_new[OF y(2)])
 have de: "(A \<union> B) \<inter> (C \<union> D) = {} \<longleftrightarrow> A \<inter> C = {} \<and> A \<inter> D = {} \<and> C \<inter> B = {} \<and> B \<inter> D = {}" for A B C D :: "nat set" by blast
 show ?case unfolding y(1) keysN.simps list.map set_append
    by (simp only: list.inject length_map de e g h Cons.IH[OF y(2)] simp_thms)
qed
definition leftN where "leftN xs = a # runs (keysN xs)"
definition rightN where "rightN ys = a # runs (keysN (map Not ys))"
definition grid where "grid xs g ys = leftN xs @ replicate g a @ rightN ys"
lemma grid_length: "length (grid xs g ys) = 2+widthN (length xs)+g+widthN (length ys)"
 by (simp add: grid_def leftN_def rightN_def width_keys)
lemma zero_runs: "runs (replicate g 0) = replicate g a" by (induction g) simp_all
lemma pos_keys [simp]: "posruns (keysN xs) = keysN xs"
 by (rule filter_True) (use keys_bounds in auto)
lemma grid_test:
 assumes "length xs=length ys"
 shows "testCM (grid xs g ys) \<longleftrightarrow> xs=ys"
       "length (convert (grid xs g ys)) \<le> 14*length (grid xs g ys)"
proof -
 have h: "grid xs g ys = a # runs (keysN xs @ replicate g 0 @ [0] @ keysN (map Not ys))"
    by (simp add: grid_def leftN_def rightN_def zero_runs)
 have z: "posruns (replicate g 0) = []" by (induction g) simp_all
 show "testCM (grid xs g ys) \<longleftrightarrow> xs=ys"
    unfolding h backtick_runs_observation(1) by (simp add: z unique_keys keys_cross[OF assms])
 show "length (convert (grid xs g ys)) \<le> 14*length (grid xs g ys)"
    unfolding h by (rule backtick_runs_observation(2)) 
qed

end
