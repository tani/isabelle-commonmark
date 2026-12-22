theory Verification
  imports Composition_Rules
begin

section \<open>Contracts at the level of productions\<close>

text \<open>A right-hand side denotes the phrase @{const expand_rhs}, once every nonterminal
  has been given a phrase. A contract of a right-hand side is the contract of this
  phrase; the rules below are the rules of the theory Composition_Rules, read through
  the translation of the syntax. They never expand a call: a call is verified by
  the contract of the called nonterminal.\<close>

definition valid_rhs :: "('v \<Rightarrow> ('i,'a,'out) phrase) \<Rightarrow> (('i,'a) store \<Rightarrow> bool) \<Rightarrow>
    ('v,'i,'a,'out) rhs \<Rightarrow> (('i,'a) store \<Rightarrow> 'out list \<Rightarrow> ('i,'a) store \<Rightarrow> bool) \<Rightarrow>
    (('i,'a) store \<Rightarrow> nat) \<Rightarrow> bool" where
  "valid_rhs F P p Q B \<longleftrightarrow> valid_phrase P (expand_rhs F p) Q B"

lemma valid_rhs_conseq:
  assumes "valid_rhs F P p Q B" "\<And>s. P' s \<Longrightarrow> P s"
    "\<And>s y t. P' s \<Longrightarrow> Q s y t \<Longrightarrow> Q' s y t" "\<And>s. P' s \<Longrightarrow> B s \<le> B' s"
  shows "valid_rhs F P' p Q' B'"
  using assms unfolding valid_rhs_def by (rule valid_phrase_conseq)

lemma valid_rhs_epsilon:
  "(\<And>s. P s \<Longrightarrow> Q s [] s) \<Longrightarrow> valid_rhs F P (Terminal Epsilon) Q B"
  unfolding valid_rhs_def by (simp add: valid_silent)

lemma valid_rhs_save:
  "(\<And>s. P s \<Longrightarrow> Q s [] (s(i := a # s i))) \<Longrightarrow> (\<And>s. P s \<Longrightarrow> Suc (length (s i)) \<le> B s) \<Longrightarrow>
    valid_rhs F P (Terminal (Save i a)) Q B"
  unfolding valid_rhs_def by (simp add: valid_store)

lemma valid_rhs_drop:
  "(\<And>s. P s \<Longrightarrow> s i \<noteq> []) \<Longrightarrow> (\<And>s. P s \<Longrightarrow> Q s [] (s(i := tl (s i)))) \<Longrightarrow>
    valid_rhs F P (Terminal (DropTop i)) Q B"
  unfolding valid_rhs_def by (simp add: valid_discard)

lemma valid_rhs_emit:
  "(\<And>s. P s \<Longrightarrow> Q s [c] s) \<Longrightarrow> valid_rhs F P (Terminal (EmitScalar c)) Q B"
  unfolding valid_rhs_def by (simp add: valid_yield)

lemma valid_rhs_call:
  "valid_phrase P (F x) Q B \<Longrightarrow> valid_rhs F P (Call x) Q B"
  unfolding valid_rhs_def by simp

lemma valid_rhs_observe:
  assumes "\<And>v. valid_rhs F (\<lambda>s. P s \<and> peek s = v) (f v) Q B"
  shows "valid_rhs F P (Observe f) Q B"
  using assms unfolding valid_rhs_def by (simp add: valid_predict)

lemma valid_rhs_alternative:
  assumes "valid_rhs F (\<lambda>s. P s \<and> g (peek s)) p Q B"
    and "valid_rhs F (\<lambda>s. P s \<and> \<not> g (peek s)) q Q B"
  shows "valid_rhs F P (Alternative g p q) Q B"
  using assms unfolding valid_rhs_def by (simp add: valid_guarded)

lemma valid_rhs_cat:
  assumes p: "valid_rhs F P p R Bp"
    and q: "\<And>s u r. P s \<Longrightarrow> R s u r \<Longrightarrow>
      \<exists>v t l. derive (expand_rhs F q) r v t l \<and> Q s (u @ v) t \<and> l \<le> B s"
    and cap: "\<And>s. P s \<Longrightarrow> Bp s \<le> B s"
  shows "valid_rhs F P (p \<cdot> q) Q B"
  using valid_follow[OF p[unfolded valid_rhs_def] q cap] unfolding valid_rhs_def by simp

lemma valid_rhs_cat_aux:
  assumes p: "valid_rhs F P p R Bp"
    and q: "\<And>s0 u. P s0 \<Longrightarrow> valid_rhs F (R s0 u) q (\<lambda>r v t. Q s0 (u @ v) t) (\<lambda>_. B s0)"
    and cap: "\<And>s. P s \<Longrightarrow> Bp s \<le> B s"
  shows "valid_rhs F P (p \<cdot> q) Q B"
  using valid_follow_aux[OF p[unfolded valid_rhs_def] q[unfolded valid_rhs_def] cap]
  unfolding valid_rhs_def by simp

lemma valid_rhs_cat_mid:
  assumes p: "valid_rhs F P p R Bp" and q: "valid_rhs F M q S Bq"
    and mid: "\<And>s u r. P s \<Longrightarrow> R s u r \<Longrightarrow> M r"
    and post: "\<And>s u r v t. P s \<Longrightarrow> R s u r \<Longrightarrow> S r v t \<Longrightarrow> Q s (u @ v) t"
    and cap1: "\<And>s. P s \<Longrightarrow> Bp s \<le> B s"
    and cap2: "\<And>s u r. P s \<Longrightarrow> R s u r \<Longrightarrow> Bq r \<le> B s"
  shows "valid_rhs F P (p \<cdot> q) Q B"
  unfolding valid_rhs_def expand_rhs.simps
  by (rule valid_follow_mid[where R = R and M = M and S = S and Bp = Bp and Bq = Bq])
    (use p q mid post cap1 cap2 in \<open>simp_all add: valid_rhs_def\<close>)

lemma valid_rhs_many:
  assumes init: "\<And>s. P s \<Longrightarrow> H s [] s"
    and body: "\<And>s0 u. P s0 \<Longrightarrow> valid_rhs F (\<lambda>s. H s0 u s \<and> g (peek s)) p
        (\<lambda>s v t. H s0 (u @ v) t \<and> ranked (B s0) R g s t) (\<lambda>_. B s0)"
    and exit: "\<And>s0 u s. P s0 \<Longrightarrow> H s0 u s \<Longrightarrow> \<not> g (peek s) \<Longrightarrow> Q s0 u s"
  shows "valid_rhs F P (Many R g p) Q B"
  unfolding valid_rhs_def expand_rhs.simps
proof (rule valid_repeat[where H = H])
  show "\<And>s. P s \<Longrightarrow> H s [] s" by (rule init)
next
  fix s0 u assume "P s0"
  then show "valid_phrase (\<lambda>s. H s0 u s \<and> g (peek s)) (expand_rhs F p)
      (\<lambda>s v t. H s0 (u @ v) t \<and> ranked (B s0) R g s t) (\<lambda>_. B s0)"
    using body unfolding valid_rhs_def by blast
next
  show "\<And>s0 u s. P s0 \<Longrightarrow> H s0 u s \<Longrightarrow> \<not> g (peek s) \<Longrightarrow> Q s0 u s" by (rule exit)
qed

lemma valid_rhs_many_fits:
  assumes init: "\<And>s. P s \<Longrightarrow> H s [] s" and fit: "\<And>s. P s \<Longrightarrow> fits (B s) s"
    and body: "\<And>s0 u. P s0 \<Longrightarrow> valid_rhs F (\<lambda>s. H s0 u s \<and> g (peek s) \<and> fits (B s0) s) p
        (\<lambda>s v t. H s0 (u @ v) t \<and> (g (peek t) \<longrightarrow> decreases R s t)) (\<lambda>_. B s0)"
    and exit: "\<And>s0 u s. P s0 \<Longrightarrow> H s0 u s \<Longrightarrow> \<not> g (peek s) \<Longrightarrow> Q s0 u s"
  shows "valid_rhs F P (Many R g p) Q B"
  unfolding valid_rhs_def expand_rhs.simps
proof (rule valid_repeat_fits[where H = H])
  show "\<And>s. P s \<Longrightarrow> H s [] s" by (rule init)
next
  show "\<And>s. P s \<Longrightarrow> fits (B s) s" by (rule fit)
next
  fix s0 u assume "P s0"
  then show "valid_phrase (\<lambda>s. H s0 u s \<and> g (peek s) \<and> fits (B s0) s) (expand_rhs F p)
      (\<lambda>s v t. H s0 (u @ v) t \<and> (g (peek t) \<longrightarrow> decreases R s t)) (\<lambda>_. B s0)"
    using body unfolding valid_rhs_def by blast
next
  show "\<And>s0 u s. P s0 \<Longrightarrow> H s0 u s \<Longrightarrow> \<not> g (peek s) \<Longrightarrow> Q s0 u s" by (rule exit)
qed

text \<open>A contract of a right-hand side is a statement about its interpretation by
  relations, the form in which the denotation of a rulebook is defined.\<close>

lemma valid_rhs_interpret:
  "valid_rhs F P p Q B \<longleftrightarrow>
    (\<forall>s. P s \<longrightarrow> (\<exists>y t b. interpret_rhs (derive \<circ> F) p s y t b \<and> Q s y t \<and> b \<le> B s))"
  unfolding valid_rhs_def valid_phrase_def expand_rhs_correct ..

lemma valid_rule_meaning:
  "valid_phrase P (expand_rules rs x) Q B \<longleftrightarrow>
    (\<forall>s. P s \<longrightarrow> (\<exists>y t b. rule_meaning rs x s y t b \<and> Q s y t \<and> b \<le> B s))"
proof -
  have "derive (expand_rules rs x) = rule_meaning rs x"
    using expand_rules_correct[of rs] by (simp add: fun_eq_iff)
  then show ?thesis unfolding valid_phrase_def by simp
qed

section \<open>Contract tables for rulebooks\<close>

text \<open>The nonterminals of a scoped rulebook are verified one by one. A table assigns
  a contract to every nonterminal. A production is verified under the assumption that
  the nonterminals it calls satisfy their table entries; scoping guarantees that
  they are defined strictly later, so no circular reasoning arises, and the
  repetition inside a production is already covered by its rank checks.\<close>

lemma expand_rhs_cong:
  "(\<And>x. x \<in> mentions p \<Longrightarrow> F x = F' x) \<Longrightarrow> expand_rhs F p = expand_rhs F' p"
proof (induction p)
  case (Observe f)
  have eq: "expand_rhs F (f v) = expand_rhs F' (f v)" for v
    by (rule Observe.IH[OF rangeI]) (use Observe.prems in auto)
  show ?case by (simp only: expand_rhs.simps eq)
next
  case (Alternative g p q)
  have p: "expand_rhs F p = expand_rhs F' p" by (rule Alternative.IH(1)) (use Alternative.prems in auto)
  have q: "expand_rhs F q = expand_rhs F' q" by (rule Alternative.IH(2)) (use Alternative.prems in auto)
  show ?case by (simp only: expand_rhs.simps p q)
qed auto

lemma expand_rhs_tail:
  assumes "x \<notin> fst ` set rs" "mentions p \<subseteq> fst ` set rs"
  shows "expand_rhs (expand_rules ((x, q) # rs)) p = expand_rhs (expand_rules rs) p"
proof (rule expand_rhs_cong)
  fix y assume "y \<in> mentions p"
  with assms have "y \<in> fst ` set rs" "y \<noteq> x" by auto
  then show "expand_rules ((x, q) # rs) y = expand_rules rs y" by (intro expand_tail) simp
qed

theorem rulebook_contracts:
  fixes rs :: "('v,'i,'a,'out) rulebook"
  assumes sc: "scoped rs"
    and rules: "\<And>x p. (x, p) \<in> set rs \<Longrightarrow>
      (\<forall>y\<in>mentions p. valid_phrase (P y) (expand_rules rs y) (Q y) (B y)) \<Longrightarrow>
      valid_rhs (expand_rules rs) (P x) p (Q x) (B x)"
    and known: "x \<in> fst ` set rs"
  shows "valid_phrase (P x) (expand_rules rs x) (Q x) (B x)"
  using sc rules known
proof (induction rs arbitrary: x)
  case Nil
  then show ?case by simp
next
  case (Cons r rs)
  obtain x0 p0 where r: "r = (x0, p0)" by (cases r)
  let ?F = "expand_rules (r # rs)"
  have fresh: "x0 \<notin> fst ` set rs" and ment: "mentions p0 \<subseteq> fst ` set rs" and sc: "scoped rs"
    using Cons.prems(1) by (simp_all add: r)
  have tail_names: "y \<in> fst ` set rs \<Longrightarrow> ?F y = expand_rules rs y" for y
  proof -
    assume "y \<in> fst ` set rs"
    with fresh have "x0 \<noteq> y" by auto
    then show "?F y = expand_rules rs y" unfolding r by (rule expand_tail)
  qed
  have tail_rules: "\<And>x p. (x, p) \<in> set rs \<Longrightarrow>
      (\<forall>y\<in>mentions p. valid_phrase (P y) (expand_rules rs y) (Q y) (B y)) \<Longrightarrow>
      valid_rhs (expand_rules rs) (P x) p (Q x) (B x)"
  proof -
    fix x p assume xp: "(x, p) \<in> set rs"
      and calls: "\<forall>y\<in>mentions p. valid_phrase (P y) (expand_rules rs y) (Q y) (B y)"
    have mp: "mentions p \<subseteq> fst ` set rs" by (rule scoped_mentions[OF sc xp])
    have "\<forall>y\<in>mentions p. valid_phrase (P y) (?F y) (Q y) (B y)"
    proof
      fix y assume y: "y \<in> mentions p"
      with mp have "y \<in> fst ` set rs" by blast
      then show "valid_phrase (P y) (?F y) (Q y) (B y)" using calls y tail_names[of y] by simp
    qed
    from Cons.prems(2)[of x p, OF _ this] xp
    have "valid_rhs ?F (P x) p (Q x) (B x)" by simp
    moreover have "expand_rhs ?F p = expand_rhs (expand_rules rs) p"
      using expand_rhs_tail[OF fresh mp, of p0] by (simp add: r)
    ultimately show "valid_rhs (expand_rules rs) (P x) p (Q x) (B x)"
      unfolding valid_rhs_def by simp
  qed
  have ih: "y \<in> fst ` set rs \<Longrightarrow> valid_phrase (P y) (expand_rules rs y) (Q y) (B y)" for y
    using Cons.IH[OF sc tail_rules] by blast
  have head_calls: "\<forall>y\<in>mentions p0. valid_phrase (P y) (?F y) (Q y) (B y)"
  proof
    fix y assume y: "y \<in> mentions p0"
    with ment have "y \<in> fst ` set rs" by blast
    then show "valid_phrase (P y) (?F y) (Q y) (B y)" using ih[of y] tail_names[of y] by simp
  qed
  show ?case
  proof (cases "x = x0")
    case True
    have "valid_rhs ?F (P x0) p0 (Q x0) (B x0)"
      using Cons.prems(2)[of x0 p0, OF _ head_calls] by (simp add: r)
    moreover have "?F x0 = expand_rhs (expand_rules rs) p0" unfolding r by (rule expand_head)
    moreover have "expand_rhs ?F p0 = expand_rhs (expand_rules rs) p0"
      using expand_rhs_tail[OF fresh ment, of p0] by (simp add: r)
    ultimately show ?thesis using True unfolding valid_rhs_def by simp
  next
    case False
    with Cons.prems(3) have "x \<in> fst ` set rs" by (auto simp: r)
    then show ?thesis using tail_names ih by simp
  qed
qed

section \<open>Contracts of grammars\<close>

text \<open>The start phrase of a grammar is the phrase of its start symbol. Its contract
  is a statement about the denotation @{const meaning}.\<close>

lemma valid_start_meaning:
  "valid_phrase P (start_phrase G) Q B \<longleftrightarrow>
    (\<forall>s. P s \<longrightarrow> (\<exists>y t b. meaning G s y t b \<and> Q s y t \<and> b \<le> B s))"
  unfolding valid_phrase_def start_expansion by simp

lemma translates_derive:
  "translates G xs ys b \<longleftrightarrow> well_formed G \<and>
    (\<exists>t k. derive (start_phrase G) (input_attributes G xs) ys t k \<and> b = max (length xs) k)"
  unfolding translates_def start_expansion by simp

section \<open>Bridge to bounded translation\<close>

text \<open>The peak of a translation counts the input word as well as every push.
  Totality within a bound at least the length of the input is therefore the existence
  of a translation within that bound; this is the semantic content of the bounded
  calculus @{const derives} used by @{thm translates_within}.\<close>

theorem translates_within_total:
  assumes ok: "well_formed G" and room: "length xs \<le> n"
  shows "total_within n (start_phrase G) (input_attributes G xs) \<longleftrightarrow>
    (\<exists>ys b. translates G xs ys b \<and> b \<le> n)"
proof
  assume "total_within n (start_phrase G) (input_attributes G xs)"
  then obtain ys t k where d: "derive (start_phrase G) (input_attributes G xs) ys t k" and k: "k \<le> n"
    by (rule total_withinE)
  have "translates G xs ys (max (length xs) k)" using ok d unfolding translates_derive by blast
  then show "\<exists>ys b. translates G xs ys b \<and> b \<le> n" using room k by (intro exI[of _ ys] exI[of _ "max (length xs) k"]) simp
next
  assume "\<exists>ys b. translates G xs ys b \<and> b \<le> n"
  then obtain ys b t k where d: "derive (start_phrase G) (input_attributes G xs) ys t k" and b: "b = max (length xs) k"
    and bn: "b \<le> n" unfolding translates_derive by blast
  then show "total_within n (start_phrase G) (input_attributes G xs)" by (intro total_withinI[OF d]) simp
qed

theorem translates_within_derive:
  assumes ok: "well_formed G" and room: "length xs \<le> n"
  shows "(\<exists>b. translates G xs ys b \<and> b \<le> n) \<longleftrightarrow>
    (\<exists>t k. derive (start_phrase G) (input_attributes G xs) ys t k \<and> k \<le> n)"
proof (rule iffI)
  assume "\<exists>b. translates G xs ys b \<and> b \<le> n"
  then obtain b t k where "derive (start_phrase G) (input_attributes G xs) ys t k"
    and "b = max (length xs) k" and "b \<le> n" unfolding translates_derive by blast
  then show "\<exists>t k. derive (start_phrase G) (input_attributes G xs) ys t k \<and> k \<le> n"
    by (intro exI[of _ t] exI[of _ k]) simp
next
  assume "\<exists>t k. derive (start_phrase G) (input_attributes G xs) ys t k \<and> k \<le> n"
  then obtain t k where d: "derive (start_phrase G) (input_attributes G xs) ys t k" and k: "k \<le> n" by blast
  have "translates G xs ys (max (length xs) k)" using ok d unfolding translates_derive by blast
  moreover have "max (length xs) k \<le> n" using room k by simp
  ultimately show "\<exists>b. translates G xs ys b \<and> b \<le> n" by blast
qed

corollary total_within_derives_start:
  assumes "well_formed G" "length xs \<le> n"
  shows "total_within n (start_phrase G) (input_attributes G xs) \<longleftrightarrow>
    (\<exists>ys t. derives n (start_phrase G) (input_attributes G xs) ys t)"
  by (rule total_within_derives)

text \<open>A certificate is totality on every input within the linear budget, with
  two cells reserved for the endmarkers. The multiplier of a well-formed grammar is
  at least three, so the input word itself always fits.\<close>

theorem certified_iff_total_within:
  "certified G \<longleftrightarrow> well_formed G \<and>
    (\<forall>xs. total_within (multiplier G * (length xs + 1) - 2) (start_phrase G) (input_attributes G xs))"
proof
  assume cert: "certified G"
  then have ok: "well_formed G" unfolding certified_def by simp
  have "total_within (multiplier G * (length xs + 1) - 2) (start_phrase G) (input_attributes G xs)" for xs
  proof -
    obtain ys b where tr: "translates G xs ys b" and bd: "b + 2 \<le> multiplier G * (length xs + 1)"
      using cert unfolding certified_def by blast
    obtain t k where d: "derive (start_phrase G) (input_attributes G xs) ys t k" and b: "b = max (length xs) k"
      using tr unfolding translates_derive by blast
    have "k \<le> b" using b by simp
    with bd have "k \<le> multiplier G * (length xs + 1) - 2" by linarith
    with d show ?thesis by (rule total_withinI)
  qed
  with ok show "well_formed G \<and> (\<forall>xs. total_within (multiplier G * (length xs + 1) - 2)
      (start_phrase G) (input_attributes G xs))" by blast
next
  assume rhs: "well_formed G \<and> (\<forall>xs. total_within (multiplier G * (length xs + 1) - 2)
      (start_phrase G) (input_attributes G xs))"
  then have ok: "well_formed G" and tot: "\<And>xs. total_within (multiplier G * (length xs + 1) - 2)
      (start_phrase G) (input_attributes G xs)" by blast+
  have m3: "3 \<le> multiplier G" using ok unfolding well_formed_def by simp
  show "certified G" unfolding certified_def
  proof (intro conjI allI ok)
    fix xs
    obtain ys t k where d: "derive (start_phrase G) (input_attributes G xs) ys t k"
      and k: "k \<le> multiplier G * (length xs + 1) - 2" using tot[of xs] by (rule total_withinE)
    have big: "3 * (length xs + 1) \<le> multiplier G * (length xs + 1)"
      by (rule mult_right_mono[OF m3]) simp
    have tr: "translates G xs ys (max (length xs) k)" using ok d unfolding translates_derive by blast
    have "max (length xs) k + 2 \<le> multiplier G * (length xs + 1)"
      using k big by (simp add: max_def; linarith)
    with tr show "\<exists>ys b. translates G xs ys b \<and> b + 2 \<le> multiplier G * (length xs + 1)" by blast
  qed
qed

section \<open>Certification and specification by a contract\<close>

text \<open>A contract of the start phrase, for the inputs of the grammar, certifies the
  grammar provided its bound, taken at the inherited store of the input word, fits
  into the linear budget.\<close>

theorem certify_by_contract:
  assumes ok: "well_formed G"
    and valid: "valid_phrase P (start_phrase G) Q B"
    and pre: "\<And>xs. P (input_attributes G xs)"
    and cap: "\<And>xs. B (input_attributes G xs) + 2 \<le> multiplier G * (length xs + 1)"
  shows "certified G"
proof -
  have "total_within (multiplier G * (length xs + 1) - 2) (start_phrase G) (input_attributes G xs)" for xs
  proof (rule total_within_mono[OF valid_phrase_total[OF valid pre]])
    show "B (input_attributes G xs) \<le> multiplier G * (length xs + 1) - 2" using cap[of xs] by linarith
  qed
  with ok show ?thesis unfolding certified_iff_total_within by blast
qed

theorem contract_translates:
  assumes ok: "well_formed G" and valid: "valid_phrase P (start_phrase G) Q B"
    and pre: "P (input_attributes G xs)"
  shows "\<exists>ys t b. translates G xs ys b \<and> Q (input_attributes G xs) ys t \<and>
    b \<le> max (length xs) (B (input_attributes G xs))"
proof -
  obtain ys t k where d: "derive (start_phrase G) (input_attributes G xs) ys t k"
    and Q: "Q (input_attributes G xs) ys t" and k: "k \<le> B (input_attributes G xs)"
    using valid pre by (rule valid_phraseE)
  have "translates G xs ys (max (length xs) k)" using ok d unfolding translates_derive by blast
  moreover have "max (length xs) k \<le> max (length xs) (B (input_attributes G xs))" using k by simp
  ultimately show ?thesis using Q by blast
qed

text \<open>Every translation of the input satisfies the postcondition and stays within
  the bound. Because translations are unique, this is a characterization.\<close>

theorem contract_generates:
  assumes valid: "valid_phrase P (start_phrase G) Q B"
    and pre: "P (input_attributes G xs)" and gen: "generates G xs ys"
  shows "\<exists>t. Q (input_attributes G xs) ys t"
proof -
  obtain b where "translates G xs ys b" using gen unfolding generates_def by blast
  then obtain t k where d: "derive (start_phrase G) (input_attributes G xs) ys t k"
    unfolding translates_derive by blast
  from valid_phrase_derive[OF valid pre d] show ?thesis by blast
qed

theorem contract_spec:
  assumes ok: "well_formed G" and valid: "valid_phrase P (start_phrase G) Q B"
    and pre: "P (input_attributes G xs)"
    and functional: "\<And>y t. Q (input_attributes G xs) y t \<Longrightarrow> y = f"
  shows "generates G xs ys \<longleftrightarrow> ys = f"
proof
  assume "generates G xs ys"
  from contract_generates[OF valid pre this] functional show "ys = f" by blast
next
  assume "ys = f"
  obtain zs t b where "translates G xs zs b" "Q (input_attributes G xs) zs t"
    using contract_translates[OF ok valid pre] by blast
  with functional \<open>ys = f\<close> show "generates G xs ys" unfolding generates_def by blast
qed

text \<open>The end-to-end consequence for a grammar with a contract for all inputs: it is
  certified, and it generates exactly the specified function.\<close>

theorem contract_function:
  assumes ok: "well_formed G" and valid: "valid_phrase P (start_phrase G) Q B"
    and pre: "\<And>xs. P (input_attributes G xs)"
    and cap: "\<And>xs. B (input_attributes G xs) + 2 \<le> multiplier G * (length xs + 1)"
    and functional: "\<And>xs y t. Q (input_attributes G xs) y t \<Longrightarrow> y = f xs"
  shows "certified G" and "\<And>xs ys. generates G xs ys \<longleftrightarrow> ys = f xs"
proof -
  show "certified G" by (rule certify_by_contract[OF ok valid pre cap])
  show "\<And>xs ys. generates G xs ys \<longleftrightarrow> ys = f xs"
    by (rule contract_spec[OF ok valid pre functional])
qed

end
