theory Inversion imports Matrix_Events begin

section \<open>Bounds on the event clock and visibility\<close>

lemma sq_bound: "n \<le> (n::nat)^2"
  by (cases n) (simp, rule self_le_power, simp_all)

theorem linear_size: "n + offset (events R) n \<le> 2*n"
proof (cases "events R n")
  case None then show ?thesis by (simp add: offset_def)
next
  case (Some i)
  then obtain j s where n: "n = tick i j s" by (auto simp: occurs)
  have "fact (Suc i) \<le> n" unfolding n tick_def
    by (rule order_trans[OF le_prod_encode_1 sq_bound])
  then show ?thesis by (simp add: offset_def Some)
qed

definition changed where
  "changed f k = {n::nat. (f n::nat) mod fact (Suc (Suc k)) \<noteq> n mod fact (Suc (Suc k))}"

lemma observable:
 "n \<in> changed (\<lambda>n. n + offset e n) j \<longleftrightarrow> (\<exists>i\<le>j. e n = Some i)"
  unfolding changed_def mem_Collect_eq
  by (subst mod_eq_dvd_iff_nat; simp only: le_add1 add_diff_cancel_left' visible_prefix)

theorem recover_events:
  "changed (\<lambda>n. n + offset e n) k - (\<Union>j<k. changed (\<lambda>n. n + offset e n) j) =
   {n. e n = Some k}"
  by (rule set_eqI; simp only: Diff_iff UN_iff lessThan_iff mem_Collect_eq observable; auto; force)

section \<open>Finite descriptions of unary tests\<close>

text \<open>A code is a triple of natural numbers encoded by pairing. Its
first component is the length of the transient, the second component is
one less than the cycle length and the third is a finite bit mask. Only
the first pre + cyc positions matter. Thus every natural number is a valid
code and language equivalence reduces to a bounded calculation.\<close>

definition pre :: "nat \<Rightarrow> nat" where "pre d = fst (prod_decode d)"
definition cyc :: "nat \<Rightarrow> nat" where "cyc d = Suc (fst (prod_decode (snd (prod_decode d))))"
lemma positive[simp]: "0 < cyc d" by (simp add: cyc_def)

definition repn :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "repn b p n = (if n < b then n else b + (n-b) mod p)"

definition reads :: "nat \<Rightarrow> nat \<Rightarrow> bool" where
  "reads d n = (repn (pre d) (cyc d) n \<in> set_decode (snd (prod_decode (snd (prod_decode d)))))"

definition encode :: "nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow> nat" where
  "encode b p P = prod_encode (b, prod_encode (p-1, set_encode {n. n<b+p \<and> P n}))"

lemma repn_bound: "0<p \<Longrightarrow> repn b p n < b+p"
  by (auto simp: repn_def)

lemma reduce_period:
  fixes P :: "nat \<Rightarrow> bool"
  assumes pos: "0<p" and per: "\<And>n. b \<le> n \<Longrightarrow> P (n+p) = P n"
  shows "P (repn b p n) = P n"
proof (cases "n<b")
  case True then show ?thesis by (simp add: repn_def)
next
  case False
  have decomp: "repn b p n + p*((n-b) div p) = n"
    using False mod_mult_div_eq[of "n-b" p] by (simp add: repn_def add.assoc)
  have bn: "b \<le> repn b p n" using False by (simp add: repn_def)
  have "P (repn b p n + p*((n-b) div p)) = P (repn b p n)"
    by (rule repeat_period[where P=P and p=p and b=b]) (simp_all add: per bn)
  then show ?thesis using decomp by simp
qed

lemma reads_encode:
  assumes pos: "0<p" and per: "\<And>n. b \<le> n \<Longrightarrow> P (n+p) = P n"
  shows "reads (encode b p P) n = P n"
proof -
  have fin: "finite {n. n<b+p \<and> P n}" by simp
  show ?thesis using pos repn_bound[OF pos, of b n] reduce_period[where P=P and p=p and b=b and n=n, OF pos per]
    by (simp add: reads_def pre_def cyc_def encode_def fin)
qed

lemma reads_period: "pre d \<le> n \<Longrightarrow> reads d (n+cyc d) = reads d n"
  by (simp add: reads_def repn_def flip: add_diff_assoc2)

theorem finite_code: "unary_dfa P \<longleftrightarrow> (\<exists>d. reads d = P)"
  unfolding periodic_dfa[symmetric] upred_def
  proof
  assume "\<exists>p>0. \<exists>b. \<forall>n\<ge>b. P (n+p) = P n"
  then obtain p b where p: "0 < p" and per: "\<And>n. b \<le> n \<Longrightarrow> P (n+p) = P n" by blast
  show "\<exists>d. reads d = P" by (rule exI[of _ "encode b p P"], rule ext, rule reads_encode[OF p]) (rule per, assumption)
next
  assume "\<exists>d. reads d = P"
  then obtain d where d: "P = reads d" by auto
  show "\<exists>p>0. \<exists>b. \<forall>n\<ge>b. P (n+p) = P n" unfolding d
    by (intro exI[of _ "cyc d"] conjI positive exI[of _ "pre d"] allI impI reads_period; assumption)
qed

section \<open>Deciding mismatch or selecting a preimage\<close>

text \<open>For any fixed unary transformation, the mismatch predicate has
a single existential quantifier over inputs. A selector is obtained by
minimization using that predicate. Conversely, one call to any selector
suffices to decide a candidate via a finite comparison. We state these
as equations and prove termination of the minimization. A computability
predicate and the compiler of a machine to an RTG are separate layers.\<close>

definition inverse_codes where
  "inverse_codes f C = (\<forall>d n. reads (C d) n = reads d (f n))"

definition bad where
  "bad f d a = (\<exists>n. reads d (f n) \<noteq> reads a n)"

definition first_good where
  "first_good B d = (LEAST a::nat. \<not> B d a)"

lemma search_stops:
  assumes "reflects_unary f"
  shows "inverse_codes f (first_good (bad f))"
proof -
  have good: "\<exists>a. \<not>bad f d a" for d
  proof -
    have "upred (reads d)" unfolding periodic_dfa finite_code by blast
    then have "upred (\<lambda>n. reads d (f n))" using assms by (simp add: reflects_unary_def)
    then obtain a where a: "reads a = (\<lambda>n. reads d (f n))" unfolding periodic_dfa finite_code by blast
    then show ?thesis unfolding bad_def by (intro exI[of _ a]) simp
  qed
  have selected: "\<not>bad f d (first_good (bad f) d)" for d unfolding first_good_def by (rule LeastI_ex[OF good])
  show ?thesis unfolding inverse_codes_def
  proof (intro allI)
    fix d n
    show "reads (first_good (bad f) d) n = reads d (f n)" using selected[of d] unfolding bad_def by blast
  qed
qed

definition limit where
  "limit d a = max (pre d) (pre a) + cyc d * cyc a"
definition check where
  "check C d a = (\<exists>n<limit (C d) a. reads (C d) n \<noteq> reads a n)"
lemma distinguish:
  assumes neq: "reads d n \<noteq> reads a n"
  shows "\<exists>m<limit d a. reads d m \<noteq> reads a m"
proof -
  let ?b = "max (pre d) (pre a)"
  let ?p = "cyc d * cyc a"
  have pos: "0<?p" by simp
  have d: "reads d (m+?p) = reads d m" if "?b \<le> m" for m
    by (rule repeat_period[where P="reads d" and p="cyc d", OF reads_period]) (use that in auto)
  have a: "reads a (m+?p) = reads a m" if "?b \<le> m" for m
    by (subst mult.commute, rule repeat_period[where P="reads a" and p="cyc a", OF reads_period]) (use that in auto)
  show ?thesis unfolding limit_def
    by (intro exI[of _ "repn ?b ?p n"] conjI repn_bound[OF pos])
      (simp only: reduce_period[where P="reads d" and p="?p", OF pos d] reduce_period[where P="reads a" and p="?p", OF pos a] neq not_False_eq_True)
qed

theorem selector_decides:
  assumes "inverse_codes f C"
  shows "check C = bad f"
  proof (rule ext, rule ext)
    fix d a
    have eq: "reads (C d) n = reads d (f n)" for n using assms unfolding inverse_codes_def by auto
    show "check C d a = bad f d a" unfolding check_def bad_def
      by (simp only: eq[symmetric]; meson distinguish)
  qed

section \<open>Recovery by a bounded search in a unary acceptor\<close>

definition residue where
  "residue p r = encode 0 p (\<lambda>n. n mod p = r)"

lemma residue_correct: "p>0 \<Longrightarrow> reads (residue p r) n = (n mod p = r)"
  unfolding residue_def by (rule reads_encode) auto

definition cutoff where
  "cutoff C p = Max ((\<lambda>r. pre (C (residue p r))) ` {..<p})"

lemma shift_cutoff:
  assumes inv: "inverse_codes (\<lambda>n. n + d n) C"
      and ex: "finite {n. \<not> p dvd d n}" and p: "p>0"
      and high: "cutoff C p \<le> n"
  shows "p dvd d n"
proof -
  let ?r = "n mod p"
  let ?a = "C (residue p ?r)"
  have h: "pre ?a \<le> n" using high unfolding cutoff_def
    by (rule order_trans[rotated]) (rule Max_ge, simp, rule imageI, simp add: p)
  obtain b where b: "\<And>m. b \<le> m \<Longrightarrow> p dvd d m"
    using ex unfolding finite_exceptions by blast
  let ?m = "n + cyc ?a * (p*b)"
  have "1 \<le> cyc ?a * p" using p by (simp add: cyc_def)
  then have small: "b \<le> cyc ?a * (p*b)" using mult_le_mono1[of 1 "cyc ?a*p" b] by (simp add: mult.assoc)
  then have "b \<le> ?m" by linarith
  then have dv: "p dvd d ?m" by (rule b)
  have obs: "reads ?a m = ((m+d m) mod p = ?r)" for m
    using inv unfolding inverse_codes_def by (simp add: residue_correct p)
  have r: "?m mod p = ?r" by (subst mult.left_commute) simp
  have "reads ?a ?m" unfolding obs by (subst mod_add_right_eq[symmetric]) (simp add: dv r)
  then have "reads ?a n" using repeat_period[where P="reads ?a" and p="cyc ?a", OF reads_period h, of "p*b"] by simp
  then show ?thesis using obs[of n] by (simp add: mod_eq_dvd_iff_nat)
qed

abbreviation shifted where "shifted e n \<equiv> n + offset e n"

definition recover where
  "recover C e k = (\<exists>n<cutoff C (fact (Suc (Suc k))). e n = Some k)"

theorem bounded_recovery:
  assumes inv: "inverse_codes (shifted e) C"
      and fin: "\<And>i. finite {n. e n = Some i}"
  shows "recover C e k = (\<exists>n. e n = Some k)"
proof -
  let ?p = "fact (Suc (Suc k))::nat"
  have f: "finite {n. \<not> ?p dvd offset e n}"
  proof -
    have "{n. \<not> ?p dvd offset e n} = (\<Union>i\<le>k. {n. e n = Some i})"
      by (rule set_eqI) (simp only: mem_Collect_eq visible_prefix UN_iff Bex_def atMost_iff)
    then show ?thesis by (simp add: fin)
  qed
  have "n < cutoff C ?p" if "e n = Some k" for n
  proof (rule ccontr)
    assume "\<not> n < cutoff C ?p"
    then have "?p dvd offset e n" by (intro shift_cutoff[OF inv f]) auto
    then show False using visible_prefix[of k e n] that by blast
  qed
  then show ?thesis unfolding recover_def by blast
qed

section \<open>An arbitrary enumeration and its selector\<close>

definition unique_stream where
  "unique_stream e = (\<forall>i n m. e n = Some i \<longrightarrow> e m = Some i \<longrightarrow> n=m)"

definition occurred where "occurred e i = (\<exists>n. e n = Some i)"
definition wait_all :: "(nat \<Rightarrow> bool) \<Rightarrow> (nat \<Rightarrow> nat option) \<Rightarrow> nat \<Rightarrow> nat" where
  "wait_all W e p = (LEAST b::nat. \<forall>i<p. W i \<longrightarrow> (\<exists>n<b. e n = Some i))"

definition compile where
  "compile W e d =
    encode (max (pre d) (wait_all W e (cyc d))) (cyc d) (\<lambda>n. reads d (shifted e n))"

lemma wait_all_terminates:
  "(\<forall>i<p. occurred e i \<longrightarrow> (\<exists>n<wait_all (occurred e) e p. e n = Some i))"
  unfolding wait_all_def
proof (rule LeastI_ex)
  show "\<exists>b. \<forall>i<p. occurred e i \<longrightarrow> (\<exists>n<b. e n = Some i)"
  proof (induct p)
    case 0 then show ?case by simp
  next
    case (Suc p)
    then obtain b where b: "\<forall>i<p. occurred e i \<longrightarrow> (\<exists>n<b. e n = Some i)" by blast
    obtain c where c: "occurred e p \<longrightarrow> e c = Some p" unfolding occurred_def by blast
    show ?case
    proof (rule exI[of _ "Suc (max b c)"], intro allI impI)
      fix i assume h: "i<Suc p" "occurred e i"
      then show "\<exists>n<Suc (max b c). e n = Some i"
        proof (cases "i=p")
          case True then show ?thesis using h c by (intro exI[of _ c]) auto
        next
          case False
          then obtain n where "n<b" "e n = Some i" using h b less_Suc_eq by blast
          then show ?thesis by (intro exI[of _ n]) auto
        qed
    qed
  qed
qed

lemma compile_inverse_codes:
  assumes uniq: "unique_stream e"
  shows "inverse_codes (shifted e) (compile (occurred e) e)"
proof (unfold inverse_codes_def, intro allI)
  fix d n
  let ?p = "cyc d"
  let ?b = "max (pre d) (wait_all (occurred e) e ?p)"
  have eq: "reads d (shifted e m) = reads d m" if hi: "?b \<le> m" for m
  proof -
    have low: "pre d \<le> m" using hi by simp
    have "?p dvd offset e m"
    proof (cases "e m")
      case None then show ?thesis by (simp add: offset_def)
    next
      case (Some i)
      have "i \<ge> ?p"
      proof (rule ccontr)
        assume "\<not> i \<ge> ?p"
        then have "i < ?p" by simp
        then obtain k where k: "k < wait_all (occurred e) e ?p" "e k = Some i"
          using wait_all_terminates[where p="?p" and e=e] Some unfolding occurred_def by blast
        have "k=m" using k Some uniq unfolding unique_stream_def by blast
        then show False using k hi by simp
      qed
      then have "?p dvd (fact (Suc i)::nat)" by (intro dvd_fact) (auto simp: cyc_def)
      then show ?thesis unfolding offset_def Some by simp
    qed
    then obtain j where o: "offset e m = ?p*j" by (auto elim: dvdE)
    show ?thesis unfolding o by (rule repeat_period[where b="pre d" and P="reads d" and p="?p"]) (simp_all add: reads_period low)
  qed
  show "reads (compile (occurred e) e d) n = reads d (shifted e n)" unfolding compile_def
    by (rule reads_encode[OF positive]) (simp add: eq reads_period)
qed

definition single where
  "single E = events (\<lambda>i j k. j \<noteq> 0 \<or> \<not> E i k)"

lemma single_iff:
  "single E n = Some i \<longleftrightarrow> (\<exists>s. n=tick i 0 s \<and> E i s \<and> (\<forall>k<s. \<not>E i k))"
proof -
  let ?R = "\<lambda>i j k. j \<noteq> (0::nat) \<or> \<not> E i k"
  have eq: "fails ?R i j s = (j=0 \<and> (\<exists>v\<le>s. E i v))" for i j s
    unfolding fails_def by (cases j) auto
  have pulse_iff: "pulse ?R i j s \<longleftrightarrow>
        (j=0 \<and> E i s \<and> (\<forall>k<s. \<not>E i k))" for j s
  proof
    assume p: "pulse ?R i j s"
    then obtain v where j: "j=0" and v: "v\<le>s" "E i v"
      unfolding pulse_def eq by blast
    have no: "\<not>E i k" if "k<s" for k
    proof
      assume "E i k"
      then have "fails ?R i j k" unfolding eq using j by (intro conjI exI[of _ k]; simp)
      then show False using p that unfolding pulse_def by blast
    qed
    then have "s=v" using v by (metis le_neq_implies_less)
    then show "j=0 \<and> E i s \<and> (\<forall>k<s. \<not>E i k)" using j no v by blast
  next
    assume h: "j=0 \<and> E i s \<and> (\<forall>k<s. \<not>E i k)"
    show "pulse ?R i j s" unfolding pulse_def eq using h by (auto; meson le_less_trans order_refl)
  qed
  show ?thesis unfolding single_def occurs pulse_iff by auto
qed

lemma single_unique: "unique_stream (single E)"
  unfolding unique_stream_def single_iff by (metis less_linear)
lemma single_labels: "occurred (single E) i = (\<exists>s. E i s)"
  unfolding occurred_def single_iff by (metis LeastI not_less_Least)

theorem single_label_finite: "finite {n. single E n = Some i}"
  proof (cases "\<exists>m. single E m = Some i")
  case True
  then obtain m where "single E m = Some i" by blast
  then have "{n. single E n = Some i} \<subseteq> {m}"
    using single_unique[of E] unfolding unique_stream_def by auto
  then show ?thesis by (rule finite_subset) simp
next
  case False then show ?thesis by simp
qed

theorem enumeration_to_selector:
 "inverse_codes (shifted (single E)) (compile (\<lambda>i. \<exists>s. E i s) (single E))"
  proof -
  have "occurred (single E) = (\<lambda>i. \<exists>s. E i s)" by (rule ext, rule single_labels)
  then show ?thesis using compile_inverse_codes[OF single_unique, of E] by simp
qed

theorem selector_to_enumeration:
 "inverse_codes (shifted (single E)) C \<Longrightarrow> recover C (single E) i = (\<exists>s. E i s)"
  using bounded_recovery[where e="single E" and C=C and k=i, OF _ single_label_finite]
    single_labels[of E i] by (simp add: occurred_def)

theorem enumeration_rr: "reflects_unary (shifted (single E))"
  unfolding single_def by (subst factorial_reflection[OF sparse_events]) (fold single_def, simp add: single_label_finite)

section \<open>Bounded tests on an event code\<close>
lemma tick_bounds:
  assumes "n=tick i j s"
  shows "i \<le> n" "j \<le> n" "s \<le> n"
proof -
  let ?a = "prod_encode (j,s)"
  have b: "prod_encode (i,?a) \<le> n" unfolding assms tick_def
    by (rule order_trans[OF le_prod_encode_2 sq_bound])
  have aa: "?a \<le> n" by (rule order_trans[OF le_prod_encode_2 b])
  show "i\<le>n" by (rule order_trans[OF le_prod_encode_1 b])
  show "j\<le>n" by (rule order_trans[OF le_prod_encode_1 aa])
  show "s\<le>n" by (rule order_trans[OF le_prod_encode_2 aa])
qed

theorem bounded_events:
  "events R n = Some i \<longleftrightarrow> i\<le>n \<and> (\<exists>j\<le>n. \<exists>s\<le>n. n = tick i j s \<and> pulse R i j s)"
proof
  assume "events R n = Some i"
  then obtain j s where js: "n=tick i j s" "pulse R i j s" unfolding occurs by blast
  show "i\<le>n \<and> (\<exists>j\<le>n. \<exists>s\<le>n. n = tick i j s \<and> pulse R i j s)"
    by (rule conjI, rule tick_bounds(1)[OF js(1)], rule exI[of _ j], rule conjI, rule tick_bounds(2)[OF js(1)], rule exI[of _ s]) (use tick_bounds(3)[OF js(1)] js in blast)
next
  assume "i\<le>n \<and> (\<exists>j\<le>n. \<exists>s\<le>n. n = tick i j s \<and> pulse R i j s)"
  then show "events R n = Some i" unfolding occurs by blast
qed

theorem regular_codes:
 "reflects_unary f \<longleftrightarrow> (\<forall>d. \<exists>a. \<forall>n. reads d (f n) = reads a n)"
proof
  assume "reflects_unary f"
  then have ic: "inverse_codes f (first_good (bad f))" by (rule search_stops)
  show "\<forall>d. \<exists>a. \<forall>n. reads d (f n) = reads a n"
  proof
    fix d
    show "\<exists>a. \<forall>n. reads d (f n) = reads a n"
      by (rule exI[of _ "first_good (bad f) d"]) (use ic in \<open>simp add: inverse_codes_def\<close>)
  qed
next
  assume rr: "\<forall>d. \<exists>a. \<forall>n. reads d (f n) = reads a n"
  show "reflects_unary f" unfolding reflects_unary_def periodic_dfa finite_code
  proof (intro allI impI)
    fix P assume "\<exists>d. reads d = P"
    then obtain d where h: "P=reads d" by auto
    obtain a where a: "\<And>n. reads d (f n) = reads a n" using rr[rule_format, of d] by blast
    show "\<exists>a. reads a = (\<lambda>n. P (f n))" by (rule exI[of _ a], rule ext) (simp add: h a)
  qed
qed

theorem matrix_on_codes:
 "(\<forall>d. \<exists>a. \<forall>n. reads d (shifted (events R) n) = reads a n) \<longleftrightarrow>
   (\<forall>i. \<exists>j. \<forall>k. R i j k)"
  by (simp only: regular_codes[symmetric] factorial_reflection[OF sparse_events] row_finite)

section \<open>Quantifier normal forms relative to a finite-stage evaluator\<close>

text \<open>The following result uses an arbitrary evaluator U. Its outputs
are compared even when different running times yield distinct answers.
No recursion-theoretic completeness assumption is made on U.\<close>
definition builds :: "(nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat option) \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> bool" where
 "builds U f = (\<exists>t C. inverse_codes f C \<and>
    (\<forall>d. \<exists>s. U t d s = Some (C d)) \<and>
    (\<forall>d s a. U t d s = Some a \<longrightarrow> a=C d))"

theorem builds_normal_form:
 "builds U f \<longleftrightarrow>
   (\<exists>t. \<forall>d n r q. \<exists>s a. U t d s = Some a \<and>
      reads a n = reads d (f n) \<and> (U t d r = None \<or> U t d r = Some a) \<and>
      (U t d q = None \<or> U t d q = Some a))"
proof -
  let ?ok = "\<lambda>t d n r q s a. U t d s = Some a \<and>
      reads a n = reads d (f n) \<and> (U t d r = None \<or> U t d r = Some a) \<and>
      (U t d q = None \<or> U t d q = Some a)"
  show ?thesis
  proof
    assume "builds U f"
    then obtain t C where c: "inverse_codes f C"
      and total: "\<And>d. \<exists>s. U t d s = Some (C d)"
      and agree: "\<And>d s a. U t d s = Some a \<Longrightarrow> a=C d"
      unfolding builds_def by blast
    have same: "U t d s = None \<or> U t d s = Some (C d)" for d s
      using agree[of d s] by (cases "U t d s") auto
    show "\<exists>t. \<forall>d n r q. \<exists>s a. ?ok t d n r q s a"
    proof (rule exI[of _ t], intro allI)
      fix d n r q
      obtain s where h: "U t d s = Some (C d)" using total[of d] by blast
      show "\<exists>s a. ?ok t d n r q s a"
        by (rule exI[of _ s], rule exI[of _ "C d"]) (use c h same[of d r] same[of d q] in \<open>simp add: inverse_codes_def\<close>)
    qed
  next
    assume "\<exists>t. \<forall>d n r q. \<exists>s a. ?ok t d n r q s a"
    then obtain t where ok: "\<And>d n r q. \<exists>s a. ?ok t d n r q s a" by blast
    have ex: "\<forall>d. \<exists>a. \<exists>s. U t d s = Some a"
    proof
      fix d show "\<exists>a s. U t d s = Some a" using ok[of d 0 0 0] by blast
    qed
    then obtain C where answers: "\<And>d. \<exists>s. U t d s = Some (C d)" using choice[OF ex] by blast
    have read: "reads (C d) n = reads d (f n)" for d n
    proof -
      obtain r where hr: "U t d r = Some (C d)" using answers[of d] by blast
      show ?thesis using ok[of d n r r] hr by auto
    qed
    have agree: "U t d s = Some a \<Longrightarrow> a = C d" for d s a
    proof -
      obtain r where hr: "U t d r = Some (C d)" using answers[of d] by blast
      show "U t d s = Some a \<Longrightarrow> a = C d" using ok[of d 0 r s] hr by auto
    qed
    show "builds U f" unfolding builds_def inverse_codes_def
      by (rule exI[of _ t], rule exI[of _ C]) (intro conjI allI impI read answers agree; assumption)
  qed
qed

end


