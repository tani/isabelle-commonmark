theory Tree_Finite
imports Tree_Build
begin

section \<open>Finite decisions over represented data\<close>

text \<open>Comparison with a fixed datum is a finite decision tree.
In the nonempty branch both children can safely be projected.
The recursive calls inspect strictly smaller parts of the constant.\<close>

lemma builds_equal:
 assumes "builds P A G"
   "builds (\<lambda>s. P s \<and> G s = a) A B"
   "builds (\<lambda>s. P s \<and> G s \<noteq> a) A B"
 shows "builds P A B"
 using assms
proof (induction a arbitrary: P G)
 case NilL
 show ?case by (rule builds_test[OF NilL.prems(1,3,2)])
next
 case (PairL u v)
 let ?L = "\<lambda>s. case G s of NilL \<Rightarrow> NilL | PairL a b \<Rightarrow> a"
 let ?R = "\<lambda>s. case G s of NilL \<Rightarrow> NilL | PairL a b \<Rightarrow> b"
 let ?nonempty = "\<lambda>s. P s \<and> G s \<noteq> NilL"
 let ?left = "\<lambda>s. ?nonempty s \<and> ?L s = u"
 have decomp: "\<And>s. G s \<noteq> NilL \<Longrightarrow> PairL (?L s) (?R s) = G s"
   by (rename_tac s, case_tac "G s") auto
 have parts: "builds ?nonempty A (\<lambda>s. PairL (?L s) (?R s))"
   by (rule builds_cong[OF PairL.prems(1), where f=id]) (auto intro: decomp)
 have left: "builds ?nonempty A ?L" by (rule builds_left[OF parts])
 have right: "builds ?left A ?R"
   by (rule builds_weaken[OF builds_right[OF parts]]) simp
 have eq: "\<And>s. G s = PairL u v \<longleftrightarrow> G s \<noteq> NilL \<and> ?L s = u \<and> ?R s = v"
   by (rename_tac s, case_tac "G s") auto
 have both: "builds ?left A B"
 proof (rule PairL.IH(2)[OF right])
  show "builds (\<lambda>s. ?left s \<and> ?R s = v) A B"
    by (rule builds_weaken[OF PairL.prems(2)]) (auto simp: eq)
  show "builds (\<lambda>s. ?left s \<and> ?R s \<noteq> v) A B"
    by (rule builds_weaken[OF PairL.prems(3)]) (auto simp: eq)
 qed
 have nonempty: "builds ?nonempty A B"
 proof (rule PairL.IH(1)[OF left both])
  show "builds (\<lambda>s. ?nonempty s \<and> ?L s \<noteq> u) A B"
    by (rule builds_weaken[OF PairL.prems(3)]) (auto simp: eq)
 qed
 show ?case
   by (rule builds_test[OF PairL.prems(1) nonempty], rule builds_weaken[OF PairL.prems(3)]) simp
qed

text \<open>Only the discriminator needs a finite range. Branches may use the
entire input, including any values outside the finite code.\<close>

theorem builds_cases:
 assumes guard: "builds P A (\<lambda>s. e (x s))"
     and fin: "finite S"
     and inj: "inj_on e S"
     and cover: "\<And>s. P s \<Longrightarrow> x s\<in>S"
     and branch: "\<And>i. i\<in>S \<Longrightarrow> builds (\<lambda>s. P s \<and> x s=i) A B"
 shows "builds P A B"
 using fin guard inj cover branch
proof (induction S arbitrary: P rule: finite_induct)
 case empty
 show ?case by (rule buildsI[where p=IdL and c=1]) (use empty.prems(3) in blast)
next
 case (insert i S)
 let ?other = "\<lambda>s. P s \<and> e (x s) \<noteq> e i"
 have yes: "builds (\<lambda>s. P s \<and> e (x s) = e i) A B"
 proof (rule builds_weaken[OF insert.prems(4)[of i]])
  show "i \<in> insert i S" by simp
  fix s assume a: "P s \<and> e (x s) = e i"
  have "x s = i" by (rule inj_onD[OF insert.prems(2)]) (use a insert.prems(3) in auto)
  then show "P s \<and> x s = i" using a by simp
 qed
 have no: "builds ?other A B"
 proof (rule insert.IH)
  show "builds ?other A (\<lambda>s. e (x s))" by (rule builds_weaken[OF insert.prems(1)]) simp
  show "inj_on e S" by (rule inj_on_subset[OF insert.prems(2)]) auto
  show "\<And>s. ?other s \<Longrightarrow> x s \<in> S" using insert.prems(3) by auto
  fix j assume "j \<in> S"
  then have br: "builds (\<lambda>s. P s \<and> x s=j) A B" by (rule insert.prems(4)[OF insertI2])
  show "builds (\<lambda>s. ?other s \<and> x s=j) A B" by (rule builds_weaken[OF br]) simp
 qed
 show ?case by (rule builds_equal[OF insert.prems(1) yes no])
qed

theorem builds_finite:
 assumes "finite S" "inj_on e S"
 shows "builds (\<lambda>x. x\<in>S) e f"
proof (rule builds_cases[where S=S and e=e and x="\<lambda>x. x"])
 show "builds (\<lambda>x. x\<in>S) e e" by (rule builds_id)
 show "finite S" "inj_on e S" using assms by auto
 show "\<And>x. x\<in>S \<Longrightarrow> x\<in>S" by simp
 fix i assume "i\<in>S"
 show "builds (\<lambda>x. x\<in>S \<and> x=i) e f"
   by (rule builds_cong[OF builds_const[where P="\<lambda>_. True" and A=e and a="f i"], where f=id]) auto
qed

end
