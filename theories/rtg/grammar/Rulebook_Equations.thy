theory Rulebook_Equations
  imports Productions
begin

section \<open>Rulebooks as systems of equations\<close>

text \<open>A valuation satisfies a rulebook when every rule is an equation between the
  valuation at its head and the independent denotation of its right-hand side
  under the same valuation. For scoped rulebooks the recursive definition
  @{const rule_meaning} is the unique solution on defined names, so the order of
  rules is immaterial.\<close>

definition satisfies :: "('v \<Rightarrow> ('i,'a,'out) translation) \<Rightarrow> ('v,'i,'a,'out) rulebook \<Rightarrow> bool" where
  "satisfies E rs \<longleftrightarrow> (\<forall>(x,p)\<in>set rs. E x = interpret_rhs E p)"

lemma satisfies_Nil [simp]: "satisfies E []"
  by (simp add: satisfies_def)

lemma satisfies_Cons: "satisfies E (r # rs) \<longleftrightarrow> E (fst r) = interpret_rhs E (snd r) \<and> satisfies E rs"
  by (cases r) (simp add: satisfies_def)

lemma satisfies_tail: "satisfies E (r # rs) \<Longrightarrow> satisfies E rs"
  by (simp add: satisfies_Cons)

lemma interpret_rhs_cong:
  "(\<And>x. x \<in> mentions p \<Longrightarrow> E x = F x) \<Longrightarrow> interpret_rhs E p = interpret_rhs F p"
proof (induction p)
  case (Observe f)
  have eq: "interpret_rhs E (f v) = interpret_rhs F (f v)" for v
    by (rule Observe.IH[OF rangeI]) (use Observe.prems in auto)
  show ?case by (simp only: interpret_rhs.simps eq)
qed auto

lemma scoped_mentions: "scoped rs \<Longrightarrow> (x, p) \<in> set rs \<Longrightarrow> mentions p \<subseteq> fst ` set rs"
proof (induction rs)
  case Nil
  then show ?case by simp
next
  case (Cons r rs)
  then show ?case by (auto simp: image_iff)
qed

lemma rule_meaning_undefined: "x \<notin> fst ` set rs \<Longrightarrow> rule_meaning rs x = derive Silent"
  by (induction rs) auto

theorem rule_meaning_satisfies: "scoped rs \<Longrightarrow> satisfies (rule_meaning rs) rs"
proof (induction rs)
  case Nil
  then show ?case by simp
next
  case (Cons r rs)
  let ?F = "rule_meaning rs"
  let ?E = "?F(fst r := interpret_rhs ?F (snd r))"
  from Cons.prems have fresh: "fst r \<notin> fst ` set rs" and ment: "mentions (snd r) \<subseteq> fst ` set rs"
    and sc: "scoped rs" by simp_all
  have same: "interpret_rhs ?E (snd r) = interpret_rhs ?F (snd r)"
    using ment fresh by (auto intro!: interpret_rhs_cong)
  have head: "?E (fst r) = interpret_rhs ?E (snd r)"
    using same by simp
  have tail: "\<And>y q. (y, q) \<in> set rs \<Longrightarrow> ?E y = interpret_rhs ?E q"
  proof -
    fix y q assume yq: "(y, q) \<in> set rs"
    then have "y \<noteq> fst r" using fresh by (auto simp: image_iff)
    moreover have "?F y = interpret_rhs ?F q"
      using Cons.IH[OF sc] yq unfolding satisfies_def by fastforce
    moreover have "interpret_rhs ?E q = interpret_rhs ?F q"
      using scoped_mentions[OF sc yq] fresh by (auto intro!: interpret_rhs_cong)
    ultimately show "?E y = interpret_rhs ?E q" by simp
  qed
  show ?case
    unfolding rule_meaning.simps satisfies_Cons using head tail by (auto simp: satisfies_def)
qed

theorem rule_meaning_unique:
  assumes "scoped rs" "satisfies E rs" "x \<in> fst ` set rs"
  shows "E x = rule_meaning rs x"
  using assms
proof (induction rs arbitrary: x)
  case Nil
  then show ?case by simp
next
  case (Cons r rs)
  let ?F = "rule_meaning rs"
  from Cons.prems have fresh: "fst r \<notin> fst ` set rs" and ment: "mentions (snd r) \<subseteq> fst ` set rs"
    and sc: "scoped rs" and sat: "E (fst r) = interpret_rhs E (snd r)" and sat': "satisfies E rs"
    by (simp_all add: satisfies_Cons)
  have tail: "\<And>y. y \<in> fst ` set rs \<Longrightarrow> E y = ?F y"
    using Cons.IH[OF sc sat'] by blast
  show ?case
  proof (cases "x = fst r")
    case True
    have "interpret_rhs E (snd r) = interpret_rhs ?F (snd r)"
      using ment tail by (auto intro!: interpret_rhs_cong)
    then have "E (fst r) = interpret_rhs ?F (snd r)" using sat by simp
    then show ?thesis using True by simp
  next
    case False
    with Cons.prems(3) have "x \<in> fst ` set rs" by auto
    with False tail show ?thesis by simp
  qed
qed

corollary rule_order_independent:
  assumes "scoped rs" "scoped rs'" "set rs = set rs'"
  shows "rule_meaning rs = rule_meaning rs'"
proof
  fix x
  show "rule_meaning rs x = rule_meaning rs' x"
  proof (cases "x \<in> fst ` set rs")
    case True
    have "satisfies (rule_meaning rs') rs"
      using rule_meaning_satisfies[OF assms(2)] assms(3) by (simp add: satisfies_def)
    from rule_meaning_unique[OF assms(1) this True] show ?thesis by simp
  next
    case False
    then have "x \<notin> fst ` set rs'" using assms(3) by simp
    with False show ?thesis by (simp add: rule_meaning_undefined)
  qed
qed

end
