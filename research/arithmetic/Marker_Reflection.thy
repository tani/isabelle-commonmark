theory Marker_Reflection imports Matrix_Events begin

text \<open>The input is unary. A False denotes a, a True denotes the unique b.
  The state carrier is countable and the reachable part must be finite.\<close>

abbreviation as0 where "as0 n \<equiv> replicate n False"
definition marked_word :: "(nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> bool list" where
 "marked_word d m = (if even m then as0 m else
     (let n=m div 2 in as0 (n+d n) @ True # as0 (n-d n)))"

lemma marked_length:
  assumes small: "\<And>n. 2*d n \<le> n"
  shows "length (marked_word d m) = m"
  using small[of "m div 2"] by (auto simp: marked_word_def Let_def; presburger)

definition reader :: "(bool list \<Rightarrow> bool) \<Rightarrow> bool" where
 "reader P \<longleftrightarrow> (\<exists>r :: bool list \<Rightarrow> nat \<times> bool. \<exists>step F. finite (range r) \<and>
   (\<forall>w b. r (w@[b]) = step b (r w)) \<and> (\<forall>w. P w = (r w \<in> F)))"

lemma up_comb:
  assumes "upred P" "upred Q"
  shows "upred (\<lambda>n. joinB (P n) (Q n))"
proof -
  obtain p b where p: "p>0" and pp: "\<And>n. b\<le>n \<Longrightarrow> P (n+p)=P n"
    using assms(1) unfolding upred_def by blast
  obtain q c where q: "q>0" and qq: "\<And>n. c\<le>n \<Longrightarrow> Q (n+q)=Q n"
    using assms(2) unfolding upred_def by blast
  show ?thesis unfolding upred_def
  proof (rule exI[of _ "p*q"], rule conjI, use p q in simp, rule exI[of _ "max b c"], intro allI impI)
    fix n assume n: "max b c \<le> n"
    have eq1: "P (n+p*q)=P n" by (rule repeat_period[where P=P and p=p and b=b, OF pp]) (use n in auto)
    have eq2: "Q (n+q*p)=Q n" by (rule repeat_period[where P=Q and p=q and b=c, OF qq]) (use n in auto)
    show "joinB (P (n+p*q)) (Q (n+p*q)) = joinB (P n) (Q n)" by (simp only: eq1 eq2[unfolded mult.commute[of q p]])
  qed
qed

lemma up_union:
  assumes "finite S" "\<And>i. i\<in>S \<Longrightarrow> upred (P i)"
  shows "upred (\<lambda>n. \<exists>i\<in>S. P i n)"
  using assms
proof (induction rule: finite_induct)
  case empty show ?case unfolding upred_def by (intro exI[of _ 1] conjI exI[of _ 0]) simp_all
next
  case (insert i S)
  have h: "upred (P i)" using insert by auto
  have g: "upred (\<lambda>n. \<exists>i\<in>S. P i n)" by (rule insert.IH) (use insert.prems in auto)
  show ?case using up_comb[OF h g, of "(\<or>)"] by simp
qed

lemma up_axis:
  assumes f: "finite (range r)" and st: "\<And>w b. r (w@[b])=step b (r w)"
  shows "upred (\<lambda>n. T (r (w @ as0 n)))"
proof -
  let ?h = "\<lambda>n. r (w @ as0 n)"
  have fin: "finite (range ?h)" by (rule finite_subset[OF _ f]) auto
  have "\<not>inj ?h" using finite_imageD[OF fin] by auto
  then obtain i j where ij: "i<j" and eq: "?h i=?h j" unfolding inj_def by (metis nat_neq_iff)
  have s: "?h (Suc n)=step False (?h n)" for n
    using st[of "w @ as0 n" False] by (simp add: replicate_append_same)
  have ext: "?h (i+k)=?h (j+k)" for k by (induction k) (simp_all only: add_0_right add_Suc_right s eq)
  show ?thesis unfolding upred_def
  proof (rule exI[of _ "j-i"], rule conjI, use ij in simp, rule exI[of _ i], intro allI impI)
    fix n assume "i\<le>n"
    then have 1: "n+(j-i)=j+(n-i)" "i+(n-i)=n" using ij by arith+
    show "T (?h (n+(j-i)))=T (?h n)" using ext[of "n-i"] by (simp only: 1)
  qed
qed

lemma minus_up:
  assumes h: "upred P" and small: "\<And>n. 2*d n \<le> n"
    and fin: "\<And>p. p>0 \<Longrightarrow> finite {n. \<not> p dvd d n}"
  shows "upred (\<lambda>n. P (n-d n))"
proof -
  obtain p b where p: "p>0" and pp: "\<And>n. b\<le>n \<Longrightarrow> P (n+p)=P n"
    using h unfolding upred_def by blast
  obtain c where c: "\<And>n. c\<le>n \<Longrightarrow> p dvd d n" using fin[OF p] unfolding finite_exceptions by blast
  have e: "P (n-d n)=P n" if n: "2*b+c\<le>n" for n
  proof -
    have cn: "c \<le> n" using n by arith
    obtain k where k: "d n = p*k" using c[OF cn] by (auto elim: dvdE)
    have bn: "b\<le>n-d n" using n small[of n] by arith
    have eq: "n-d n+p*k=n" using k small[of n] by arith
    show ?thesis using repeat_period[where P=P and p=p and b=b, OF pp bn, of k] by (simp only: eq)
  qed
  show ?thesis unfolding upred_def
    proof (rule exI[of _ p], rule conjI, rule p, rule exI[of _ "2*b+c"], intro allI impI)
    fix n assume a: "2*b+c \<le> n"
    have u: "b\<le>n" "2*b+c\<le>n+p" using a by arith+
    show "P (n+p-d (n+p)) = P (n-d n)" by (simp only: e[OF u(2)] e[OF a] pp[OF u(1)])
  qed
qed

lemma up_odd: "upred P \<Longrightarrow> upred (\<lambda>n. P (2*n+1))"
proof -
  assume "upred P"
  then obtain p b where p: "p>0" and pp: "\<And>n. b\<le>n \<Longrightarrow> P (n+p)=P n"
    unfolding upred_def by blast
  have e: "2*(n+p)+1=2*n+1+p+p" for n by arith
  show ?thesis unfolding upred_def
    proof (rule exI[of _ p], rule conjI, rule p, rule exI[of _ b], intro allI impI)
    fix n assume h: "b\<le>n"
    have a: "b \<le> 2*n+1" "b \<le> 2*n+1+p" using h by arith+
    show "P (2*(n+p)+1)=P (2*n+1)" by (simp only: e pp[OF a(1)] pp[OF a(2)])
  qed
qed

lemma up_interleave:
  assumes "upred P" "upred Q"
  shows "upred (\<lambda>n. if even n then P n else Q (n div 2))"
proof -
  have a: "upred even" unfolding upred_def by (intro exI[of _ 2] conjI exI[of _ 0]) simp_all
  obtain p b where p: "p>0" and pp: "\<And>n. b\<le>n \<Longrightarrow> Q (n+p)=Q n"
    using assms(2) unfolding upred_def by blast
  have h: "upred (\<lambda>n. Q (n div 2))" unfolding upred_def
    proof (rule exI[of _ "2*p"], rule conjI, use p in simp, rule exI[of _ "2*b"], intro allI impI)
    fix n assume "2*b\<le>n"
    then have h: "b \<le> n div 2" by presburger
    have eq: "(n+2*p) div 2 = n div 2+p" by presburger
    show "Q ((n+2*p) div 2)=Q (n div 2)" by (simp only: eq pp[OF h])
  qed
  have x: "upred (\<lambda>n. even n \<and> P n)" by (rule up_comb[OF a assms(1), where joinB="(\<and>)"])
  have y: "upred (\<lambda>n. \<not>even n \<and> Q (n div 2))" by (rule up_comb[OF a h, of "\<lambda>x y. \<not>x \<and> y"])
  show ?thesis using up_comb[OF x y, of "(\<or>)"] by (simp add: if_bool_eq_disj)
qed

section \<open>Binary readers on shifted markers\<close>

definition reflects_binary :: "(nat \<Rightarrow> bool list) \<Rightarrow> bool" where
  "reflects_binary f \<longleftrightarrow> (\<forall>P. reader P \<longrightarrow> unary_dfa (\<lambda>n. P (f n)))"

lemma binary_sufficient:
  assumes small: "\<And>n. 2*d n \<le> n"
    and fin: "\<And>p. p>0 \<Longrightarrow> finite {n. \<not> p dvd d n}"
  shows "reflects_binary (marked_word d)"
proof (unfold reflects_binary_def, intro allI impI)
  fix P assume "reader P"
  then obtain r :: "bool list \<Rightarrow> nat \<times> bool" and step F where
    f: "finite (range r)" and st: "\<And>w b. r (w@[b]) = step b (r w)"
    and result: "\<And>w. P w = (r w \<in> F)" unfolding reader_def by blast
  let ?w = "\<lambda>i. SOME u. r u = i"
  have choice: "r (?w i) = i" if "i \<in> range r" for i
    by (rule someI_ex) (use that in auto)
  have next_word: "r (u@v) = r (w@v)" if "r u = r w" for u w v
    by (induction v rule: rev_induct) (simp_all only: append_Nil2 append_assoc[symmetric] st that)
  have base: "upred (\<lambda>n. P (as0 n))"
    using up_axis[OF f st, where T="\<lambda>i. i\<in>F" and w="[]"] by (simp add: result)
  let ?test = "\<lambda>i n. r (as0 (n+d n)) = i \<and> P ((?w i@[True]) @ as0 (n-d n))"
  have each: "upred (?test i)" for i
  proof -
    have left: "upred (\<lambda>n. r (as0 n) = i)"
      using up_axis[OF f st, where T="\<lambda>j. j=i" and w="[]"] by simp
    have plus: "upred (\<lambda>n. r (as0 (n+d n)) = i)"
      using shifts_sufficient[OF fin] left unfolding reflects_unary_def by blast
    have right: "upred (\<lambda>n. P ((?w i@[True]) @ as0 n))"
      unfolding result by (rule up_axis[OF f st, where T="\<lambda>j. j\<in>F"])
    have minus: "upred (\<lambda>n. P ((?w i@[True]) @ as0 (n-d n)))"
      by (rule minus_up[OF right small fin])
    show ?thesis by (rule up_comb[OF plus minus, where joinB="(\<and>)"])
  qed
  have u: "upred (\<lambda>n. \<exists>i\<in>range r. ?test i n)"
    by (rule up_union[OF f, where P="?test"]) (rule each)
  have eq: "(\<exists>i\<in>range r. ?test i n) = P (as0 (n+d n) @ True # as0 (n-d n))" for n
  proof -
    let ?a = "as0 (n+d n)"
    have e: "r ((?w (r ?a)@[True]) @ as0 (n-d n)) = r (?a @ True # as0 (n-d n))"
      using next_word[OF choice[OF rangeI[of r ?a]], of "True # as0 (n-d n)"] by simp
    have c: "P ((?w (r ?a)@[True]) @ as0 (n-d n)) = P (?a @ True # as0 (n-d n))"
      by (simp only: result e)
    show ?thesis
    proof
      assume "\<exists>i\<in>range r. ?test i n"
      then obtain i where a: "r ?a = i" "P ((?w i@[True]) @ as0 (n-d n))" by blast
      show "P (?a @ True # as0 (n-d n))" using a(2) by (simp only: a(1)[symmetric] c)
    next
      assume y: "P (?a @ True # as0 (n-d n))"
      have z: "P ((?w (r ?a)@[True]) @ as0 (n-d n))" using y c by simp
      show "\<exists>i\<in>range r. ?test i n" by (rule bexI[of _ "r ?a"], rule conjI, rule refl, rule z, rule rangeI)
    qed
  qed
  have middle: "upred (\<lambda>n. P (as0 (n+d n) @ True # as0 (n-d n)))"
    using u by (simp only: eq)
  show "unary_dfa (\<lambda>n. P (marked_word d n))"
    using up_interleave[OF base middle] by (simp only: marked_word_def Let_def periodic_dfa if_distrib)
qed

fun lead :: "bool list \<Rightarrow> nat" where
  "lead [] = 0"
| "lead (b#bs) = (if b then 0 else Suc (lead bs))"

lemma lead_snoc:
  "lead (w@[b]) = (if True \<in> set w \<or> b then lead w else Suc (lead w))"
  by (induction w) auto

lemma lead_marker [simp]: "lead (as0 n @ True # w) = n"
  by (induction n) simp_all

lemma reader_lead:
  assumes "unary_dfa P"
  shows "reader (\<lambda>w. P (lead w))"
proof -
  obtain r :: "nat \<Rightarrow> nat" and step F where
    fin: "finite (range r)" and move: "\<And>n. r (Suc n) = step (r n)"
    and acc: "\<And>n. P n = (r n \<in> F)" using assms unfolding unary_dfa_def by blast
  let ?s = "\<lambda>w. (r (lead w), True \<in> set w)"
  let ?t = "\<lambda>b x. (if snd x \<or> b then fst x else step (fst x), snd x \<or> b)"
  have f: "finite (range ?s)" by (rule finite_subset[of _ "range r \<times> UNIV"]) (auto simp: fin)
  have st: "?s (w@[b]) = ?t b (?s w)" for w b by (simp add: lead_snoc move)
  show ?thesis unfolding reader_def
    by (rule exI[of _ ?s], rule exI[of _ ?t], rule exI[of _ "F \<times> UNIV"]) (intro conjI f allI st; simp add: acc)
qed

lemma binary_necessary:
  assumes h: "reflects_binary (marked_word d)"
  shows "reflects_unary (\<lambda>n. n+d n)"
proof (unfold reflects_unary_def, intro allI impI)
  fix P assume p: "upred P"
  have r: "reader (\<lambda>w. P (lead w))" by (rule reader_lead[OF period_dfa[OF p]])
  have u: "unary_dfa (\<lambda>m. P (lead (marked_word d m)))"
    using h r unfolding reflects_binary_def by blast
  have l: "lead (marked_word d (2*n+1)) = n+d n" for n
    by (simp add: marked_word_def Let_def)
  show "upred (\<lambda>n. P (n+d n))" using up_odd[OF dfa_period[OF u]] by (simp only: l)
qed

theorem marker_reflection:
  assumes small: "\<And>n. 2*d n \<le> n" and sparse: "sparse_shifts d"
  shows "reflects_binary (marked_word d) \<longleftrightarrow> (\<forall>p>0. finite {n. \<not> p dvd d n})"
  using binary_necessary[of d] sparse_reflection[OF sparse] binary_sufficient[OF small] by blast

theorem marker_factorial:
  assumes small: "\<And>n. 2*offset e n \<le> n" and sparse: "sparse_shifts (offset e)"
  shows "reflects_binary (marked_word (offset e)) \<longleftrightarrow> (\<forall>i. finite {n. e n = Some i})"
  by (simp only: marker_reflection[OF small sparse] sparse_reflection[OF sparse,symmetric]
    factorial_reflection[OF sparse])


section \<open>Uniform mathematical encoding of a quantified matrix\<close>

lemma double_tick: "2*fact (Suc i) \<le> tick i j s"
proof -
  let ?a = "fact (Suc i) :: nat"
  let ?b = "prod_encode (i,prod_encode (j,s))"
  let ?z = "prod_encode (?a, ?b)"
  have gt: "0 < ?a" by simp
  have l: "2 \<le> prod_encode (a, b)" if a_pos: "0<a" for a b :: nat
  proof -
    obtain u where h: "a = Suc u" using a_pos by (cases a) auto
    show ?thesis unfolding h by (simp add: prod_encode_def; linarith)
  qed
  have "2 * ?a \<le> ?z * ?z" by (rule mult_mono[OF l[OF gt] le_prod_encode_1]) simp_all
  then show ?thesis by (simp only: tick_def power2_eq_square)
qed

lemma event_small: "2 * offset (events R) n \<le> n"
proof (cases "events R n")
  case None then show ?thesis by (simp add: offset_def)
next
  case (Some i)
  then obtain j s where eq: "n = tick i j s" by (auto simp: occurs)
  show ?thesis by (simp only: offset_def Some[unfolded eq] option.case eq double_tick)
qed

theorem length_preserving_rows:
  "length (marked_word (offset (events R)) m) = m"
  "reflects_binary (marked_word (offset (events R))) \<longleftrightarrow> (\<forall>i. \<exists>j. \<forall>k. R i j k)"
  by (rule marked_length[OF event_small], simp only: marker_factorial[OF event_small sparse_events] row_finite)

definition marked_changes where
  "marked_changes f k =
     {n::nat. lead (f (2*n+1)) mod fact (Suc (Suc k)) \<noteq> n mod fact (Suc (Suc k))}"

lemma marker_visibility:
  "n \<in> marked_changes (marked_word (offset e)) k \<longleftrightarrow> (\<exists>i\<le>k. e n = Some i)"
proof -
  have l: "lead (marked_word (offset e) (2*n+1)) = n+offset e n"
    by (simp add: marked_word_def Let_def)
  show ?thesis by (simp only: marked_changes_def mem_Collect_eq l
    mod_eq_dvd_iff_nat[OF le_add1] add_diff_cancel_left' visible_prefix)
qed

theorem marker_recovery:
  "marked_changes (marked_word (offset e)) k -
     (\<Union>j<k. marked_changes (marked_word (offset e)) j) = {n. e n = Some k}"
proof (rule set_eqI)
  fix n
  show "n \<in> marked_changes (marked_word (offset e)) k -
     (\<Union>j<k. marked_changes (marked_word (offset e)) j) \<longleftrightarrow> n \<in> {n. e n = Some k}"
    by (simp only: Diff_iff UN_iff lessThan_iff mem_Collect_eq marker_visibility; cases "e n";
       auto; force)
qed

section \<open>Explicit finite regular tests for recovery\<close>

definition left_test where
  "left_test p r w \<longleftrightarrow> lead w mod p = r"

lemma reader_left_test:
  assumes p: "p>0"
  shows "reader (left_test p r)"
proof -
  have u: "upred (\<lambda>n. n mod p = r)"
    unfolding upred_def by (intro exI[of _ p] conjI p exI[of _ 0] allI impI) simp
  have eq: "left_test p r = (\<lambda>w. lead w mod p = r)"
    by (rule ext, simp add: left_test_def)
  show ?thesis unfolding eq by (rule reader_lead[OF period_dfa[OF u]])
qed

lemma residue_union:
  "marked_changes f k =
    (\<Union>r<fact (Suc (Suc k)). {n. n mod fact (Suc (Suc k)) = r \<and>
            \<not> left_test (fact (Suc (Suc k))) r (f (2*n+1))})"
  unfolding marked_changes_def left_test_def by auto

ML \<open>
  val results = @{thms marked_length binary_sufficient binary_necessary
    marker_reflection marker_factorial length_preserving_rows marker_visibility
    marker_recovery reader_left_test residue_union}
  val _ = if null (Thm_Deps.all_oracles results) andalso forall (null o Thm.hyps_of) results
          then () else error "Unexpected proof dependency"
\<close>

end
