theory Contract_Rules
  imports Loop_Invariants
begin

section \<open>Compositional rules for contracts\<close>

text \<open>One rule for every constructor of @{type phrase}. The rules only mention
  contracts of the immediate components, so a production can be verified from the
  contracts of the productions it calls. Each rule has the shape of a Hoare rule,
  with output and peak as two additional observables. The premises of the leaf
  rules are conditions on a single inherited store.\<close>

subsection \<open>Silent, Store, Discard, Yield\<close>

lemma valid_silent:
  assumes "\<And>s. P s \<Longrightarrow> Q s [] s"
  shows "valid_phrase P Silent Q B"
  using assms by (auto simp: valid_phrase_def)

text \<open>A push into lane @{term i} writes a stack of height one more than the
  current one; this is the whole cost of the step.\<close>

lemma valid_store:
  assumes "\<And>s. P s \<Longrightarrow> Q s [] (s(i := a # s i))" "\<And>s. P s \<Longrightarrow> Suc (length (s i)) \<le> B s"
  shows "valid_phrase P (Store i a) Q B"
  using assms by (auto simp: valid_phrase_def)

text \<open>A pop is defined only on a non-empty stack, so the premise includes that
  condition. It writes nothing, so no bound is required.\<close>

lemma valid_discard:
  assumes "\<And>s. P s \<Longrightarrow> s i \<noteq> []" "\<And>s. P s \<Longrightarrow> Q s [] (s(i := tl (s i)))"
  shows "valid_phrase P (Discard i) Q B"
  using assms by (auto simp: valid_phrase_def)

lemma valid_yield:
  assumes "\<And>s. P s \<Longrightarrow> Q s [c] s"
  shows "valid_phrase P (Yield c) Q B"
  using assms by (auto simp: valid_phrase_def)

lemma derive_say: "derive (say ys) s ys s 0"
proof (induction ys)
  case Nil show ?case by simp
next
  case (Cons c ys)
  show ?case using Cons.IH by (auto simp: derive.simps)
qed

lemma valid_say:
  assumes "\<And>s. P s \<Longrightarrow> Q s ys s"
  shows "valid_phrase P (say ys) Q B"
proof (rule valid_phraseI)
  fix s assume "P s"
  then show "\<exists>y t b. derive (say ys) s y t b \<and> Q s y t \<and> b \<le> B s"
    using derive_say[of ys s] assms by (blast intro: zero_le)
qed

subsection \<open>Follow\<close>

text \<open>The most general rule for sequential composition: whatever the first phrase
  derives from a store satisfying the precondition, the second phrase must have a
  derivation from the intermediate store, which together with the first output and
  the first relation proves the postcondition. Hence the contract of the second
  phrase may depend on the original store and on the first output.\<close>

lemma derive_follow:
  "derive p s u r k \<Longrightarrow> derive q r v t l \<Longrightarrow> derive (p ;; q) s (u @ v) t (max k l)"
  by (simp only: derive.simps) blast

lemma valid_follow:
  assumes p: "valid_phrase P p R Bp"
    and q: "\<And>s u r. P s \<Longrightarrow> R s u r \<Longrightarrow> \<exists>v t l. derive q r v t l \<and> Q s (u @ v) t \<and> l \<le> B s"
    and cap: "\<And>s. P s \<Longrightarrow> Bp s \<le> B s"
  shows "valid_phrase P (p ;; q) Q B"
proof (rule valid_phraseI)
  fix s assume s: "P s"
  obtain u r k where d1: "derive p s u r k" and R: "R s u r" and k: "k \<le> Bp s"
    using p s by (rule valid_phraseE)
  obtain v t l where d2: "derive q r v t l" and Q: "Q s (u @ v) t" and l: "l \<le> B s"
    using q[OF s R] by blast
  have "derive (p ;; q) s (u @ v) t (max k l)" by (rule derive_follow[OF d1 d2])
  moreover have "max k l \<le> B s" using k l cap[OF s] by simp
  ultimately show "\<exists>y t b. derive (p ;; q) s y t b \<and> Q s y t \<and> b \<le> B s" using Q by blast
qed

text \<open>The second contract may be stated for an intermediate precondition that
  is parameterized by the original store and the first output, as an auxiliary
  variable of the Hoare logic.\<close>

lemma valid_follow_aux:
  assumes p: "valid_phrase P p R Bp"
    and q: "\<And>s0 u. P s0 \<Longrightarrow> valid_phrase (R s0 u) q (\<lambda>r v t. Q s0 (u @ v) t) (\<lambda>_. B s0)"
    and cap: "\<And>s. P s \<Longrightarrow> Bp s \<le> B s"
  shows "valid_phrase P (p ;; q) Q B"
proof (rule valid_follow[OF p _ cap])
  fix s u r assume "P s" "R s u r"
  then show "\<exists>v t l. derive q r v t l \<and> Q s (u @ v) t \<and> l \<le> B s"
    using q[of s u] by (auto simp: valid_phrase_def)
qed

text \<open>The classical chaining rule with a middle assertion that depends only on the
  intermediate store. The bound of the second phrase is evaluated at that store.\<close>

lemma valid_follow_mid:
  assumes p: "valid_phrase P p R Bp" and q: "valid_phrase M q S Bq"
    and mid: "\<And>s u r. P s \<Longrightarrow> R s u r \<Longrightarrow> M r"
    and post: "\<And>s u r v t. P s \<Longrightarrow> R s u r \<Longrightarrow> S r v t \<Longrightarrow> Q s (u @ v) t"
    and cap1: "\<And>s. P s \<Longrightarrow> Bp s \<le> B s"
    and cap2: "\<And>s u r. P s \<Longrightarrow> R s u r \<Longrightarrow> Bq r \<le> B s"
  shows "valid_phrase P (p ;; q) Q B"
proof (rule valid_follow[OF p _ cap1])
  fix s u r assume s: "P s" and R: "R s u r"
  obtain v t l where "derive q r v t l" "S r v t" "l \<le> Bq r"
    using q mid[OF s R] by (rule valid_phraseE)
  then show "\<exists>v t l. derive q r v t l \<and> Q s (u @ v) t \<and> l \<le> B s"
    using post[OF s R] cap2[OF s R] by (meson order_trans)
qed

subsection \<open>Predict\<close>

text \<open>A prediction looks only at the tops of the stacks. Its contract is a family of
  contracts, one for every possible observation, each assuming that the observation
  has been made.\<close>

lemma valid_predict:
  assumes "\<And>v. valid_phrase (\<lambda>s. P s \<and> peek s = v) (f v) Q B"
  shows "valid_phrase P (Predict f) Q B"
proof (rule valid_phraseI)
  fix s assume s: "P s"
  have v: "valid_phrase (\<lambda>s'. P s' \<and> peek s' = peek s) (f (peek s)) Q B" by (rule assms)
  obtain y t b where "derive (f (peek s)) s y t b" "Q s y t" "b \<le> B s"
    using valid_phraseE[OF v, of s] s by blast
  then show "\<exists>y t b. derive (Predict f) s y t b \<and> Q s y t \<and> b \<le> B s" by auto
qed

lemma valid_predict_iff:
  "valid_phrase P (Predict f) Q B \<longleftrightarrow> (\<forall>v. valid_phrase (\<lambda>s. P s \<and> peek s = v) (f v) Q B)"
proof (rule iffI)
  assume v: "valid_phrase P (Predict f) Q B"
  show "\<forall>v. valid_phrase (\<lambda>s. P s \<and> peek s = v) (f v) Q B"
  proof (intro allI valid_phraseI)
    fix v s assume s: "P s \<and> peek s = v"
    then obtain y t b where "derive (Predict f) s y t b" "Q s y t" "b \<le> B s"
      using valid_phraseE[OF v, of s] by blast
    with s show "\<exists>y t b. derive (f v) s y t b \<and> Q s y t \<and> b \<le> B s" by auto
  qed
next
  assume r: "\<forall>v. valid_phrase (\<lambda>s. P s \<and> peek s = v) (f v) Q B"
  show "valid_phrase P (Predict f) Q B" by (rule valid_predict) (rule spec[OF r])
qed

text \<open>The rule for the guarded alternative, the form which @{const expand_rhs}
  gives to a production with a test.\<close>

lemma valid_guarded:
  assumes "valid_phrase (\<lambda>s. P s \<and> g (peek s)) p Q B"
    and "valid_phrase (\<lambda>s. P s \<and> \<not> g (peek s)) q Q B"
  shows "valid_phrase P (Predict (\<lambda>v. if g v then p else q)) Q B"
proof (rule valid_predict)
  fix v
  show "valid_phrase (\<lambda>s. P s \<and> peek s = v) (if g v then p else q) Q B"
  proof (cases "g v")
    case True
    have "valid_phrase (\<lambda>s. P s \<and> peek s = v) p Q B"
      by (rule valid_phrase_pre[OF assms(1)]) (use True in auto)
    with True show ?thesis by simp
  next
    case False
    have "valid_phrase (\<lambda>s. P s \<and> peek s = v) q Q B"
      by (rule valid_phrase_pre[OF assms(2)]) (use False in auto)
    with False show ?thesis by simp
  qed
qed

subsection \<open>Repeat\<close>

text \<open>The rule for a ranked repetition. The relation @{term H} is the loop
  invariant: @{term "H s0 u s"} says that the loop entered at @{term s0} has
  produced the output @{term u} and currently inherits @{term s}. It holds on entry
  with empty output. The body, read as a phrase with an invariant store and a true
  guard, maps the invariant to the invariant on the extended output, within the
  bound @{term "B s0"} of the whole loop, and proves the rank check
  @{const ranked}, which is owed only when the loop continues, together with the cap
  on stack height. At the exit, where the guard fails, the invariant yields the
  postcondition. Termination is not assumed anywhere: it follows from the rank check
  by well-founded induction.\<close>

theorem valid_repeat:
  assumes init: "\<And>s. P s \<Longrightarrow> H s [] s"
    and body: "\<And>s0 u. P s0 \<Longrightarrow> valid_phrase (\<lambda>s. H s0 u s \<and> g (peek s)) p
        (\<lambda>s v t. H s0 (u @ v) t \<and> ranked (B s0) R g s t) (\<lambda>_. B s0)"
    and exit: "\<And>s0 u s. P s0 \<Longrightarrow> H s0 u s \<Longrightarrow> \<not> g (peek s) \<Longrightarrow> Q s0 u s"
  shows "valid_phrase P (Repeat R g p) Q B"
proof (rule valid_phraseI)
  fix s0 assume P: "P s0"
  have step: "\<And>u s. H s0 u s \<Longrightarrow> g (peek s) \<Longrightarrow>
      \<exists>v t k. derive p s v t k \<and> H s0 (u @ v) t \<and> k \<le> B s0 \<and> ranked (B s0) R g s t"
  proof -
    fix u s assume "H s0 u s" "g (peek s)"
    then obtain v t k where "derive p s v t k" "H s0 (u @ v) t \<and> ranked (B s0) R g s t" "k \<le> B s0"
      using body[OF P, of u] by (auto elim: valid_phraseE)
    then show "\<exists>v t k. derive p s v t k \<and> H s0 (u @ v) t \<and> k \<le> B s0 \<and> ranked (B s0) R g s t"
      by blast
  qed
  from iterate_invariant[where H = "H s0" and g = g and A = "derive p" and n = "B s0" and R = R,
      OF step init[OF P]]
  obtain v t l where it: "iterate_rule R g (derive p) s0 v t l" and l: "l \<le> B s0"
    and H: "H s0 ([] @ v) t" and stop: "\<not> g (peek t)" by blast
  have Q: "Q s0 v t" using exit[OF P _ stop] H by simp
  show "\<exists>y t b. derive (Repeat R g p) s0 y t b \<and> Q s0 y t \<and> b \<le> B s0"
    using it l Q by (intro exI[of _ v] exI[of _ t] exI[of _ l]) simp
qed

text \<open>The same rule with the cap discharged by the bound. If the entry store fits
  below the bound @{term "B s0"}, then so does every store of the loop, because the
  body stays within the bound (@{thm derive_fits}); the body then only owes the
  rank decrease on continuing steps.\<close>

theorem valid_repeat_fits:
  assumes init: "\<And>s. P s \<Longrightarrow> H s [] s" and fit: "\<And>s. P s \<Longrightarrow> fits (B s) s"
    and body: "\<And>s0 u. P s0 \<Longrightarrow> valid_phrase (\<lambda>s. H s0 u s \<and> g (peek s) \<and> fits (B s0) s) p
        (\<lambda>s v t. H s0 (u @ v) t \<and> (g (peek t) \<longrightarrow> decreases R s t)) (\<lambda>_. B s0)"
    and exit: "\<And>s0 u s. P s0 \<Longrightarrow> H s0 u s \<Longrightarrow> \<not> g (peek s) \<Longrightarrow> Q s0 u s"
  shows "valid_phrase P (Repeat R g p) Q B"
proof (rule valid_repeat[where H = "\<lambda>s0 u s. H s0 u s \<and> fits (B s0) s"])
  show "\<And>s. P s \<Longrightarrow> H s [] s \<and> fits (B s) s" using init fit by blast
next
  fix s0 u assume P: "P s0"
  show "valid_phrase (\<lambda>s. (H s0 u s \<and> fits (B s0) s) \<and> g (peek s)) p
      (\<lambda>s v t. (H s0 (u @ v) t \<and> fits (B s0) t) \<and> ranked (B s0) R g s t) (\<lambda>_. B s0)"
  proof (rule valid_phraseI)
    fix s assume s: "(H s0 u s \<and> fits (B s0) s) \<and> g (peek s)"
    obtain v t k where d: "derive p s v t k" and Q: "H s0 (u @ v) t \<and> (g (peek t) \<longrightarrow> decreases R s t)"
      and k: "k \<le> B s0"
      using body[OF P, of u] s by (auto elim!: valid_phraseE)
    have ft: "fits (B s0) t" by (rule derive_fits[OF d _ k]) (use s in blast)
    have "ranked (B s0) R g s t" by (rule ranked_of_fits[OF ft]) (use Q in blast)
    with Q ft d k show "\<exists>v t k. derive p s v t k \<and>
        ((H s0 (u @ v) t \<and> fits (B s0) t) \<and> ranked (B s0) R g s t) \<and> k \<le> B s0"
      by blast
  qed
next
  show "\<And>s0 u s. P s0 \<Longrightarrow> H s0 u s \<and> fits (B s0) s \<Longrightarrow> \<not> g (peek s) \<Longrightarrow> Q s0 u s"
    using exit by blast
qed

text \<open>A loop whose body writes no output and whose invariant is a relation between
  the store at entry and the current store. This is the form for loops that
  transform stacks, such as copying or reversing one stack into another.\<close>

corollary valid_repeat_silent:
  fixes p :: "('i,'a,'out) phrase"
  assumes init: "\<And>s. P s \<Longrightarrow> I s s" and fit: "\<And>s. P s \<Longrightarrow> fits (B s) s"
    and body: "\<And>s0. P s0 \<Longrightarrow> valid_phrase (\<lambda>s. I s0 s \<and> g (peek s) \<and> fits (B s0) s) p
        (\<lambda>s v t. v = [] \<and> I s0 t \<and> (g (peek t) \<longrightarrow> decreases R s t)) (\<lambda>_. B s0)"
    and exit: "\<And>s0 s. P s0 \<Longrightarrow> I s0 s \<Longrightarrow> \<not> g (peek s) \<Longrightarrow> Q s0 [] s"
  shows "valid_phrase P (Repeat R g p) Q B"
proof (rule valid_repeat_fits[where H = "\<lambda>s0 u s. u = [] \<and> I s0 s"])
  show "\<And>s. P s \<Longrightarrow> [] = [] \<and> I s s" using init by simp
next
  show "\<And>s. P s \<Longrightarrow> fits (B s) s" by (rule fit)
next
  fix s0 and u :: "'out list" assume P: "P s0"
  show "valid_phrase (\<lambda>s. (u = [] \<and> I s0 s) \<and> g (peek s) \<and> fits (B s0) s) p
      (\<lambda>s v t. (u @ v = [] \<and> I s0 t) \<and> (g (peek t) \<longrightarrow> decreases R s t)) (\<lambda>_. B s0)"
  proof (rule valid_phrase_conseq[OF body[OF P]])
    fix s assume "(u = [] \<and> I s0 s) \<and> g (peek s) \<and> fits (B s0) s"
    then show "I s0 s \<and> g (peek s) \<and> fits (B s0) s" by simp
  next
    fix s and v :: "'out list" and t assume "(u = [] \<and> I s0 s) \<and> g (peek s) \<and> fits (B s0) s"
      "v = [] \<and> I s0 t \<and> (g (peek t) \<longrightarrow> decreases R s t)"
    then show "(u @ v = [] \<and> I s0 t) \<and> (g (peek t) \<longrightarrow> decreases R s t)" by simp
  next
    fix s assume "(u = [] \<and> I s0 s) \<and> g (peek s) \<and> fits (B s0) s"
    show "B s0 \<le> B s0" by simp
  qed
next
  show "\<And>s0 u s. P s0 \<Longrightarrow> u = [] \<and> I s0 s \<Longrightarrow> \<not> g (peek s) \<Longrightarrow> Q s0 u s"
    using exit by blast
qed

end
