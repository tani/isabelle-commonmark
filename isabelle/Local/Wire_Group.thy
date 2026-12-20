theory Wire_Group
imports Wire_Lists
begin

section \<open>Splitting streams with empty fields\<close>

fun groupStepW :: "'a option \<Rightarrow> 'a list list \<Rightarrow> 'a list list" where
 "groupStepW None ys = []#ys"
| "groupStepW (Some a) [] = [[a]]"
| "groupStepW (Some a) (y#ys) = (a#y)#ys"

definition groupsW where "groupsW xs = foldr groupStepW xs [[]]"

lemma groupsW_simps [simp]:
 "groupsW [] = [[]]"
 "groupsW (None#xs) = [] # groupsW xs"
 "groupsW (Some a#xs) = groupStepW (Some a) (groupsW xs)"
 by (simp_all add: groupsW_def)

lemma groupsW_nonempty: "groupsW xs \<noteq> []"
 by (cases xs, simp, rename_tac a zs, case_tac a; case_tac "groupsW zs") auto

lemma groupsW_prepend:
 "groupsW (map Some ys @ zs) = (ys @ hd (groupsW zs)) # tl (groupsW zs)"
proof (induction ys)
 case Nil show ?case using groupsW_nonempty[of zs] by (cases "groupsW zs") simp_all
next
 case (Cons a ys) then show ?case by simp
qed

lemma groupsW_delimiter [simp]:
 "groupsW (map Some ys @ None # zs) = ys # groupsW zs"
 by (simp add: groupsW_prepend)

lemma C_groupsW [wired]:
 fixes f :: "'s \<Rightarrow> 'b::coded option list"
 assumes a: "C A f"
 shows "C A (\<lambda>s. groupsW (f s))"
proof -
 have act: "C wire (\<lambda>(x::'b::coded option,ys). groupStepW x ys)"
 proof -
  let ?g = "\<lambda>(x::'b option,ys). case x of None \<Rightarrow> []#ys | Some a \<Rightarrow>
       (case ys of [] \<Rightarrow> [[a]] | z#zs \<Rightarrow> (a#z)#zs)"
  have "C wire ?g" by wire
  then show ?thesis by (rule builds_change) (auto split: option.splits list.splits prod.splits)
 qed
 show ?thesis unfolding groupsW_def foldr_conv_fold
   by (rule C_fold_linear[where c=2, OF act _ C_rev[OF a] C_const])
      (case_tac x; case_tac y; simp_all)
qed

section \<open>Injective products and finite choices\<close>

lemma inj_pairW:
 assumes "inj (wire :: 'a::coded \<Rightarrow> datumL)" "inj (wire :: 'b::coded \<Rightarrow> datumL)"
 shows "inj (wire :: 'a \<times> 'b \<Rightarrow> datumL)"
 by (auto simp: inj_def wire_prod_def inj_eq[OF assms(1)] inj_eq[OF assms(2)])

lemma inj_optionW:
 assumes "inj (wire :: 'a::coded \<Rightarrow> datumL)"
 shows "inj (wire :: 'a option \<Rightarrow> datumL)"
 by (rule injI, rename_tac x y, case_tac x; case_tac y)
    (auto simp: inj_eq[OF assms] split: option.splits)

lemma inj_choiceW:
 assumes "inj (wire :: 'a::coded \<Rightarrow> datumL)" "inj (wire :: 'b::coded \<Rightarrow> datumL)"
 shows "inj (wire :: 'a + 'b \<Rightarrow> datumL)"
 by (rule injI, rename_tac x y, case_tac x; case_tac y)
    (simp_all add: inj_eq[OF assms(1)] inj_eq[OF assms(2)])

lemma inj_boolW: "inj (wire :: bool \<Rightarrow> datumL)"
 by (rule injI, rename_tac x y, case_tac x; case_tac y) simp_all

end
