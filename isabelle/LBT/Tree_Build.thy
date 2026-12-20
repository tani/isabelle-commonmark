theory Tree_Build
imports Tree_Language
begin

section \<open>Linear space closure rules for represented data\<close>

lemma buildsI:
 assumes "\<And>x. P x \<Longrightarrow> evalL (c * costL (A x)) p (A x) (B x)"
 shows "builds P A B"
 using assms unfolding builds_def by blast

lemma buildsE:
 assumes "builds P A B"
 obtains p c where "\<And>x. P x \<Longrightarrow> evalL (c * costL (A x)) p (A x) (B x)"
 using assms unfolding builds_def by blast

lemma builds_id: "builds P A A"
 by (rule buildsI[where c=1 and p=IdL]) (simp add: evalL.id)

lemma builds_nil: "builds P A (\<lambda>_. NilL)"
 by (rule buildsI[where c=1 and p=UnitL]) (simp add: evalL.unit)

lemma builds_cong:
 assumes "builds Q B C" "\<And>x. P x \<Longrightarrow> Q (f x)"
   "\<And>x. P x \<Longrightarrow> A x = B (f x)" "\<And>x. P x \<Longrightarrow> D x = C (f x)"
 shows "builds P A D"
proof -
 obtain p c where h: "\<And>x. Q x \<Longrightarrow> evalL (c * costL (B x)) p (B x) (C x)"
   using assms(1) by (elim buildsE) blast
 show ?thesis by (rule buildsI[where c=c and p=p]) (simp add: h assms)
qed

lemma builds_weaken: "builds Q A B \<Longrightarrow> (\<And>x. P x \<Longrightarrow> Q x) \<Longrightarrow> builds P A B"
 unfolding builds_def by blast

lemma builds_seq:
 assumes "builds P A (\<lambda>s. B (f s))" "builds Q B C" "\<And>s. P s \<Longrightarrow> Q (f s)"
 shows "builds P A (\<lambda>s. C (f s))"
proof -
 obtain p c where h: "\<And>x. P x \<Longrightarrow> evalL (c * costL (A x)) p (A x) (B (f x))"
   using assms(1) by (elim buildsE) blast
 obtain q d where g: "\<And>x. Q x \<Longrightarrow> evalL (d * costL (B x)) q (B x) (C x)"
   using assms(2) by (elim buildsE) blast
 show ?thesis
 proof (rule buildsI[where c="c+d*c" and p="ThenL p q"])
  fix x assume px: "P x"
  have le: "d * costL (B (f x)) \<le> d * (c * costL (A x))"
   using evalL_cost[OF h[OF px]] by (simp add: mult_le_mono1)
  show "evalL ((c+d*c)*costL (A x)) (ThenL p q) (A x) (C (f x))"
   apply (rule evalL.seq[OF evalL_mono[OF h[OF px]] evalL_mono[OF g[OF assms(3)[OF px]]]])
   unfolding add_mult_distrib mult.assoc by (arith, rule order_trans[OF le], arith)
 qed
qed

lemma builds_fork:
 assumes "builds P A B" "builds P A C"
 shows "builds P A (\<lambda>x. PairL (B x) (C x))"
proof -
 obtain p c where h: "\<And>x. P x \<Longrightarrow> evalL (c * costL (A x)) p (A x) (B x)"
   using assms(1) by (elim buildsE) blast
 obtain q d where g: "\<And>x. P x \<Longrightarrow> evalL (d * costL (A x)) q (A x) (C x)"
   using assms(2) by (elim buildsE) blast
 show ?thesis
 proof (rule buildsI[where c="Suc (c+d)" and p="ForkL p q"])
  fix x assume px: "P x"
  show "evalL (Suc (c+d)*costL (A x)) (ForkL p q) (A x) (PairL (B x) (C x))"
   apply (rule evalL.fork[OF evalL_mono[OF h[OF px]] evalL_mono[OF g[OF px]]])
   apply (simp add: add_mult_distrib; arith)
   apply (simp add: add_mult_distrib; arith)
   using evalL_cost[OF h[OF px]] evalL_cost[OF g[OF px]] bitsL_positive[of "A x"]
   by (simp_all add: add_mult_distrib; arith)
 qed
qed

lemma builds_const: "builds P A (\<lambda>_. a)"
 by (induction a) (auto intro: builds_nil builds_fork)

lemma builds_left:
 assumes "builds P A (\<lambda>x. PairL (B x) (C x))"
 shows "builds P A B"
proof -
 obtain p c where h: "\<And>x. P x \<Longrightarrow> evalL (c * costL (A x)) p (A x) (PairL (B x) (C x))"
   using assms by (elim buildsE) blast
 show ?thesis by (rule buildsI[where c=c and p="ThenL p LeftL"])
   (auto intro!: evalL.seq[OF h evalL.left] dest: evalL_cost[OF h])
qed

lemma builds_right:
 assumes "builds P A (\<lambda>x. PairL (B x) (C x))"
 shows "builds P A C"
proof -
 obtain p c where h: "\<And>x. P x \<Longrightarrow> evalL (c * costL (A x)) p (A x) (PairL (B x) (C x))"
   using assms by (elim buildsE) blast
 show ?thesis by (rule buildsI[where c=c and p="ThenL p RightL"])
   (auto intro!: evalL.seq[OF h evalL.right] dest: evalL_cost[OF h])
qed

lemma builds_test:
 assumes "builds P A G" "builds (\<lambda>x. P x \<and> G x \<noteq> NilL) A B" "builds (\<lambda>x. P x \<and> G x = NilL) A B"
 shows "builds P A B"
proof -
 obtain r e where a: "\<And>x. P x \<Longrightarrow> evalL (e * costL (A x)) r (A x) (G x)"
   using assms(1) by (elim buildsE) blast
 obtain p c where h: "\<And>x. P x \<and> G x \<noteq> NilL \<Longrightarrow> evalL (c * costL (A x)) p (A x) (B x)"
   using assms(2) by (elim buildsE) blast
 obtain q d where g: "\<And>x. P x \<and> G x = NilL \<Longrightarrow> evalL (d * costL (A x)) q (A x) (B x)"
   using assms(3) by (elim buildsE) blast
 show ?thesis
 proof (rule buildsI[where c="e+c+d" and p="TestL r p q"])
  fix x assume px: "P x"
  let ?k = "(e+c+d)*costL (A x)"
  have r: "evalL ?k r (A x) (G x)" by (rule evalL_mono[OF a[OF px]]) (simp add: add_mult_distrib)
  show "evalL ?k (TestL r p q) (A x) (B x)"
  proof (cases "G x")
   case NilL show ?thesis by (rule evalL.no[OF r[unfolded NilL] evalL_mono[OF g]])
     (simp_all add: px NilL add_mult_distrib)
  next
   case (PairL u v) show ?thesis by (rule evalL.yes[OF r[unfolded PairL] evalL_mono[OF h]])
     (simp_all add: px PairL add_mult_distrib)
  qed
 qed
qed
end
