theory Phrase_Contracts
  imports RTG.Grammar_Certification
begin

section \<open>Total correctness contracts for phrases\<close>

text \<open>A contract speaks about the semantic judgement @{const derive} of a phrase. It
  has three parts: a precondition on the inherited store, a postcondition relating
  the inherited store, the output word and the synthesized store, and a bound on the
  peak of the derivation. The bound may depend on the inherited store.

  Because the judgement is a partial function of the store (see
  @{thm derive_deterministic}), the existential reading of validity
  already is total correctness: a derivation exists, it is the only one, and it
  satisfies the postcondition and the bound. Nothing in a contract refers to a
  machine, a tape or a compiled program.\<close>

definition total_within :: "nat \<Rightarrow> ('i,'a,'out) phrase \<Rightarrow> ('i,'a) store \<Rightarrow> bool" where
  "total_within B p s \<longleftrightarrow> (\<exists>y t b. derive p s y t b \<and> b \<le> B)"

definition valid_phrase :: "(('i,'a) store \<Rightarrow> bool) \<Rightarrow> ('i,'a,'out) phrase \<Rightarrow>
    (('i,'a) store \<Rightarrow> 'out list \<Rightarrow> ('i,'a) store \<Rightarrow> bool) \<Rightarrow> (('i,'a) store \<Rightarrow> nat) \<Rightarrow> bool" where
  "valid_phrase P p Q B \<longleftrightarrow>
    (\<forall>s. P s \<longrightarrow> (\<exists>y t b. derive p s y t b \<and> Q s y t \<and> b \<le> B s))"

section \<open>Totality within a bound\<close>

lemma total_withinI: "derive p s y t b \<Longrightarrow> b \<le> B \<Longrightarrow> total_within B p s"
  unfolding total_within_def by blast

lemma total_withinE:
  assumes "total_within B p s"
  obtains y t b where "derive p s y t b" "b \<le> B"
  using assms unfolding total_within_def by blast

lemma total_within_mono: "total_within B p s \<Longrightarrow> B \<le> B' \<Longrightarrow> total_within B' p s"
  unfolding total_within_def by (meson order_trans)

lemma derive_unique:
  "derive p s y t b \<Longrightarrow> derive p s y' t' b' \<Longrightarrow> y = y' \<and> t = t' \<and> b = b'"
  using derive_deterministic[of p] unfolding deterministic_def by blast

lemma total_within_iff:
  assumes "derive p s y t b"
  shows "total_within B p s \<longleftrightarrow> b \<le> B"
proof
  assume "total_within B p s"
  then obtain y' t' b' where "derive p s y' t' b'" "b' \<le> B" by (rule total_withinE)
  with assms derive_unique show "b \<le> B" by blast
next
  assume "b \<le> B"
  with assms show "total_within B p s" by (rule total_withinI)
qed

text \<open>Totality within a bound is the existence of a derivation of the proof calculus
  @{const derives}, which bounds the height of every push by the same number.\<close>

lemma total_within_derives:
  "total_within B p s \<longleftrightarrow> (\<exists>y t. derives B p s y t)"
  unfolding total_within_def derives_iff by blast

section \<open>Validity of a phrase\<close>

lemma valid_phraseI:
  "(\<And>s. P s \<Longrightarrow> \<exists>y t b. derive p s y t b \<and> Q s y t \<and> b \<le> B s) \<Longrightarrow> valid_phrase P p Q B"
  unfolding valid_phrase_def by blast

lemma valid_phraseE:
  assumes "valid_phrase P p Q B" "P s"
  obtains y t b where "derive p s y t b" "Q s y t" "b \<le> B s"
  using assms unfolding valid_phrase_def by blast

lemma valid_phrase_total:
  "valid_phrase P p Q B \<Longrightarrow> P s \<Longrightarrow> total_within (B s) p s"
  unfolding valid_phrase_def total_within_def by blast

text \<open>Every derivation from a store satisfying the precondition is the one promised by
  the contract.\<close>

lemma valid_phrase_derive:
  assumes "valid_phrase P p Q B" "P s" "derive p s y t b"
  shows "Q s y t \<and> b \<le> B s"
proof -
  obtain y' t' b' where "derive p s y' t' b'" "Q s y' t'" "b' \<le> B s"
    using assms(1,2) by (rule valid_phraseE)
  with assms(3) derive_unique show ?thesis by blast
qed

lemma valid_phrase_iff:
  "valid_phrase P p Q B \<longleftrightarrow>
    (\<forall>s. P s \<longrightarrow> total_within (B s) p s \<and> (\<forall>y t b. derive p s y t b \<longrightarrow> Q s y t))"
proof
  assume v: "valid_phrase P p Q B"
  show "\<forall>s. P s \<longrightarrow> total_within (B s) p s \<and> (\<forall>y t b. derive p s y t b \<longrightarrow> Q s y t)"
    using valid_phrase_total[OF v] valid_phrase_derive[OF v] by blast
next
  assume r: "\<forall>s. P s \<longrightarrow> total_within (B s) p s \<and> (\<forall>y t b. derive p s y t b \<longrightarrow> Q s y t)"
  show "valid_phrase P p Q B"
  proof (rule valid_phraseI)
    fix s assume s: "P s"
    with r obtain y t b where "derive p s y t b" "b \<le> B s"
      by (meson total_withinE)
    with r s show "\<exists>y t b. derive p s y t b \<and> Q s y t \<and> b \<le> B s" by blast
  qed
qed

lemma valid_phrase_derives_iff:
  "valid_phrase P p Q B \<longleftrightarrow> (\<forall>s. P s \<longrightarrow> (\<exists>y t. derives (B s) p s y t \<and> Q s y t))"
  unfolding valid_phrase_def derives_iff by blast

section \<open>Structural rules of contracts\<close>

text \<open>Strengthening the precondition, weakening the postcondition (which may
  assume the stronger precondition) and enlarging the bound.\<close>

lemma valid_phrase_conseq:
  assumes v: "valid_phrase P p Q B"
    and pre: "\<And>s. P' s \<Longrightarrow> P s"
    and post: "\<And>s y t. P' s \<Longrightarrow> Q s y t \<Longrightarrow> Q' s y t"
    and bound: "\<And>s. P' s \<Longrightarrow> B s \<le> B' s"
  shows "valid_phrase P' p Q' B'"
proof (rule valid_phraseI)
  fix s assume s: "P' s"
  obtain y t b where "derive p s y t b" "Q s y t" "b \<le> B s"
    using v pre[OF s] by (rule valid_phraseE)
  with post[OF s] bound[OF s] show "\<exists>y t b. derive p s y t b \<and> Q' s y t \<and> b \<le> B' s"
    by (meson order_trans)
qed

lemma valid_phrase_pre:
  assumes "valid_phrase P p Q B" "\<And>s. P' s \<Longrightarrow> P s"
  shows "valid_phrase P' p Q B"
  using assms(1) assms(2) by (rule valid_phrase_conseq) simp_all

lemma valid_phrase_post:
  assumes "valid_phrase P p Q B" "\<And>s y t. P s \<Longrightarrow> Q s y t \<Longrightarrow> Q' s y t"
  shows "valid_phrase P p Q' B"
  using assms(1) by (rule valid_phrase_conseq) (use assms(2) in simp_all)

lemma valid_phrase_bound:
  assumes "valid_phrase P p Q B" "\<And>s. P s \<Longrightarrow> B s \<le> B' s"
  shows "valid_phrase P p Q B'"
  using assms(1) by (rule valid_phrase_conseq) (use assms(2) in simp_all)

lemma valid_phrase_false: "valid_phrase (\<lambda>_. False) p Q B"
  by (simp add: valid_phrase_def)

text \<open>Two contracts of the same phrase and the same precondition combine, since
  there is only one derivation; this separates a functional postcondition from
  structural invariants.\<close>

lemma valid_phrase_inter:
  assumes "valid_phrase P p Q B" "valid_phrase P p Q' B'"
  shows "valid_phrase P p (\<lambda>s y t. Q s y t \<and> Q' s y t) (\<lambda>s. min (B s) (B' s))"
proof (rule valid_phraseI)
  fix s assume s: "P s"
  obtain y t b where d: "derive p s y t b" using assms(1) s by (rule valid_phraseE)
  from valid_phrase_derive[OF assms(1) s d] valid_phrase_derive[OF assms(2) s d] d
  show "\<exists>y t b. derive p s y t b \<and> (Q s y t \<and> Q' s y t) \<and> b \<le> min (B s) (B' s)" by auto
qed

text \<open>Case analysis on a property of the inherited store.\<close>

lemma valid_phrase_split:
  assumes "valid_phrase (\<lambda>s. P s \<and> C s) p Q B" "valid_phrase (\<lambda>s. P s \<and> \<not> C s) p Q B"
  shows "valid_phrase P p Q B"
proof (rule valid_phraseI)
  fix s assume s: "P s"
  show "\<exists>y t b. derive p s y t b \<and> Q s y t \<and> b \<le> B s"
  proof (cases "C s")
    case True
    with s show ?thesis using assms(1) by (auto simp: valid_phrase_def)
  next
    case False
    with s show ?thesis using assms(2) by (auto simp: valid_phrase_def)
  qed
qed

lemma valid_phrase_cases:
  assumes "\<And>v. valid_phrase (\<lambda>s. P s \<and> f s = v) p Q B"
  shows "valid_phrase P p Q B"
proof (rule valid_phraseI)
  fix s assume "P s"
  then show "\<exists>y t b. derive p s y t b \<and> Q s y t \<and> b \<le> B s"
    using assms[of "f s"] by (auto simp: valid_phrase_def)
qed

end
