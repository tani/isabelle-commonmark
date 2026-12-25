theory Depth_Minimization imports Certification_By_Execution Matrix_Events begin

section \<open>Certified depth-zero tables on unary inputs\<close>

type_synonym tiny = "(unit,bool,bool,unit,unit) grammar"

definition wrap :: "bp \<Rightarrow> tiny" where
  "wrap p = Grammar 4 False (\<lambda>_. True) () [((), inline_rhs p)]"

lemma wrap_ok [simp]: "well_formed (wrap p)"
  by (simp add: wrap_def well_formed_def inj_def)

lemma wrap_input [simp]: "input_attributes (wrap p) xs = pair_store (length xs) []"
proof -
  have eq: "map (\<lambda>_. True) xs = replicate (length xs) True" by (induction xs) auto
  show ?thesis by (auto simp: fun_eq_iff input_attributes_def wrap_def pair_store_def eq)
qed

lemma wrap_start [simp]: "start_phrase (wrap p) = p"
  by (simp add: wrap_def Let_def)

lemma wrap_depth [simp]: "grammar_nesting (wrap p) = phrase_nesting p"
  by (simp only: grammar_nesting_def wrap_start)

fun lookup_word :: "nat \<Rightarrow> (nat \<Rightarrow> unit list) \<Rightarrow> bp" where
  "lookup_word 0 f = Silent"
| "lookup_word (Suc m) f = Predict (\<lambda>v. if marked False v then
     Discard False ;; lookup_word m (\<lambda>n. f (Suc n)) else say (f 0))"

lemma say_depth [simp]: "phrase_nesting (say ys) = 0"
  by (induction ys) simp_all

lemma lookup_depth [simp]: "phrase_nesting (lookup_word m f) = 0"
proof (induction m arbitrary: f)
  case 0 then show ?case by simp
next
  case (Suc m)
  have d: "phrase_nesting (if marked False v then
    Discard False ;; lookup_word m (\<lambda>n. f (Suc n)) else say (f 0)) = 0" for v
    by (simp add: Suc.IH split: if_splits)
  show ?case by (simp only: lookup_word.simps phrase_nesting.simps(6) d) simp
qed

lemma lookup_derivation:
  "(\<And>j. m \<le> j \<Longrightarrow> f j = []) \<Longrightarrow>
     \<exists>t. derives B (lookup_word m f) (pair_store n []) (f n) t"
proof (induction m arbitrary: n f)
  case 0 then show ?case by (auto intro: derives.skip)
next
  case (Suc m)
  show ?case
  proof (cases n)
    case 0
    show ?thesis unfolding lookup_word.simps 0
      by (intro exI[of _ "pair_store 0 []"] derives.inspect) (simp add: marked_def peek_def derives_say)
  next
    case (Suc r)
    obtain t where d: "derives B (lookup_word m (\<lambda>n. f (Suc n))) (pair_store r []) (f (Suc r)) t"
      by (rule exE[OF Suc.IH[where n=r and f="\<lambda>n. f (Suc n)"]]) (auto intro: Suc.prems)
    show ?thesis unfolding lookup_word.simps Suc
      by (intro exI[of _ t] derives.inspect) (simp add: marked_def peek_def derives_seq0[OF pop_mark d])
  qed
qed

lemma tabulate:
  fixes f :: "nat \<Rightarrow> unit list"
  assumes fin: "finite {n. f n \<noteq> []}"
  obtains G :: tiny where "certified G" "grammar_nesting G = 0"
    "\<And>xs. generates G xs (f (length xs))"
proof -
  obtain m where m: "\<And>n. m \<le> n \<Longrightarrow> f n = []"
    using fin unfolding finite_exceptions by blast
  let ?G = "wrap (lookup_word m f)"
  have tr: "\<exists>b. translates ?G xs (f (length xs)) b \<and> b \<le> length xs" for xs
    by (subst translates_within[OF wrap_ok]) (simp, unfold wrap_start wrap_input, rule lookup_derivation[OF m])
  have cert: "certified ?G"
    unfolding certified_def
  proof (intro conjI wrap_ok allI)
    fix xs :: "unit list"
    obtain b where b: "translates ?G xs (f (length xs)) b" "b \<le> length xs"
      using tr by blast
    show "\<exists>ys b. translates ?G xs ys b \<and> b+2 \<le> multiplier ?G * (length xs+1)"
      by (intro exI conjI, rule b(1)) (use b(2) in \<open>simp add: wrap_def; linarith\<close>)
  qed
  show thesis by (rule that[OF cert]) (simp, use tr in \<open>auto simp: generates_def\<close>)
qed

section \<open>Growth obstruction on an arbitrary infinite subsequence\<close>

definition bursts :: "(nat \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> unit list" where
 "bursts P h n = (if P n then replicate ((n+1)^h) () else [])"

lemma bursts_obstruction:
  fixes G :: "('v,'i::finite,'a::finite,unit,unit) grammar"
  assumes cert: "certified G" and gen: "\<And>xs. generates G xs (bursts P h (length xs))"
   and low: "grammar_nesting G < h"
  shows "finite {n. P n}"
proof -
  let ?d = "grammar_nesting G"
  let ?c = "grammar_work G * (2 * multiplier G) ^ ?d"
  show ?thesis unfolding finite_exceptions
  proof (intro exI[of _ ?c] allI impI notI)
    fix n assume n: "?c \<le> n" and p: "P n"
    have "(n+1) * (n+1)^?d = (n+1)^Suc ?d" by (simp only: power_Suc)
    also have "\<dots> \<le> (n+1)^h" by (rule power_increasing) (use low in auto)
    also have "\<dots> \<le> grammar_work G * (2 * multiplier G * (n+1)) ^ ?d"
      using grammar_output_bound[OF cert gen, of "replicate n ()"] by (simp add: bursts_def p)
    also have "\<dots> = ?c * (n+1)^?d" by (simp only: power_mult_distrib mult.assoc)
    finally have "(n+1) * (n+1)^?d \<le> ?c * (n+1)^?d" .
    then have "n+1 \<le> ?c" by (simp only: mult_le_cancel2; simp)
    then show False using n by simp
  qed
qed

definition low_depth where
  "low_depth P h k \<longleftrightarrow> (\<exists>G::tiny. certified G \<and> grammar_nesting G \<le> k \<and>
    (\<forall>xs. generates G xs (bursts P h (length xs))))"

theorem finite_support_iff:
  assumes "k<h"
  shows "low_depth P h k \<longleftrightarrow> finite {n. P n}"
proof
  assume "low_depth P h k"
  then show "finite {n. P n}" using assms
    unfolding low_depth_def by (meson bursts_obstruction le_less_trans)
next
  assume fin: "finite {n. P n}"
  have "finite {n. bursts P h n \<noteq> []}" by (rule finite_subset[OF _ fin]) (auto simp: bursts_def)
  then show "low_depth P h k" by (rule tabulate) (unfold low_depth_def, force)
qed

theorem minimizing_row:
  "k<h \<Longrightarrow> low_depth (\<lambda>n. events R n = Some i) h k \<longleftrightarrow> (\<exists>j. \<forall>l. R i j l)"
  by (simp only: finite_support_iff row_finite)

theorem bit_row:
  "unary_dfa (\<lambda>n. events R n = Some i) \<longleftrightarrow> (\<exists>j. \<forall>l. R i j l)"
proof (unfold periodic_dfa[symmetric] row_finite[symmetric], rule iffI)
  assume "upred (\<lambda>n. events R n = Some i)"
  then obtain p b where p: "0<p" and per: "\<And>n. b \<le> n \<Longrightarrow>
    (events R (n+p) = Some i) = (events R n = Some i)" unfolding upred_def by auto
  obtain c where c: "\<And>n. c \<le> n \<Longrightarrow> offset (events R) n \<noteq> 0 \<Longrightarrow> offset (events R) (n+p)=0"
    using sparse_events[of R] p unfolding sparse_shifts_def by blast
  show "finite {n. events R n = Some i}" unfolding finite_exceptions
  proof (intro exI[of _ "max b c"] allI impI notI)
    fix n assume n: "max b c \<le> n" and e: "events R n = Some i"
    have later: "events R (n+p) = Some i" using per[of n] e n by simp
    show False using c[of n] n by (simp add: e later offset_def)
  qed
next
  assume "finite {n. events R n = Some i}"
  then obtain b where b: "\<And>n. b \<le> n \<Longrightarrow> events R n \<noteq> Some i" unfolding finite_exceptions by blast
  show "upred (\<lambda>n. events R n = Some i)" unfolding upred_def
    by (intro exI[of _ 1] conjI exI[of _ b] allI impI) (simp_all add: b)
qed

section \<open>Exact power outputs via Pascal's identity\<close>

fun serial :: "nat \<Rightarrow> bp \<Rightarrow> bp" where
  "serial 0 p = Silent"
| "serial (Suc m) p = (p ;; serial m p)"

lemma serial_depth [simp]: "phrase_nesting (serial (Suc m) p) = phrase_nesting p"
  by (induction m) simp_all

lemma serial_output:
  "derives B p s (replicate l ()) s \<Longrightarrow> derives B (serial m p) s (replicate (m*l) ()) s"
proof (induction m)
  case 0 show ?case by (simp add: derives.skip)
next
  case (Suc m)
  show ?case using derives.seq[OF Suc.prems Suc.IH[OF Suc.prems]] by (simp add: replicate_add add.commute)
qed

fun power_phrase :: "nat \<Rightarrow> nat \<Rightarrow> bp" where
  "power_phrase 0 k = enumerate_subsets k"
| "power_phrase (Suc h) k = serial (Suc k) (power_phrase h k ;; power_phrase h (Suc k))"

lemma power_depth: "phrase_nesting (power_phrase h k) = h+k"
proof (induction h arbitrary: k)
  case 0 show ?case by (simp add: enum_depth)
next
  case (Suc h) show ?case
    by (simp only: power_phrase.simps serial_depth phrase_nesting.simps(5) Suc.IH; simp)
qed

lemma power_output:
  assumes room: "length bs + 2*n + 1 \<le> B"
  shows "derives B (power_phrase h k) (pair_store n bs)
   (replicate ((n+1)^h * (n choose k)) ()) (pair_store n bs)"
proof (induction h arbitrary: k)
  case 0 show ?case by (simp add: enumerate_correct[OF room])
next
  case (Suc h)
  have d: "(n+1)^Suc h * (n choose k) =
       Suc k * ((n+1)^h * (n choose k) + (n+1)^h * (n choose Suc k))"
  proof -
    have "(n+1)^Suc h * (n choose k) = (n+1)^h * (Suc n * (n choose k))"
      by (simp add: power_Suc algebra_simps)
    also have "\<dots> = (n+1)^h * (Suc k * (Suc n choose Suc k))" by (simp only: Suc_times_binomial)
    finally show ?thesis by (simp add: algebra_simps)
  qed
  show ?case unfolding power_phrase.simps d
    by (rule serial_output) (simp only: replicate_add, rule derives.seq[OF Suc.IH Suc.IH])
qed

definition gate :: "bp \<Rightarrow> nat \<Rightarrow> bp" where
  "gate p h = (p ;; Predict (\<lambda>v. if marked True v then power_phrase h 0 else Silent))"

definition reports :: "bp \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow> bool" where
  "reports p P \<longleftrightarrow> (\<forall>n. derives (2*n+2) p (pair_store n []) [] (pair_store n [P n]))"

lemma gate_semantics:
  assumes "reports p P"
  shows "\<exists>b. translates (wrap (gate p h)) xs (bursts P h (length xs)) b \<and> b \<le> 2*length xs+2"
proof -
  let ?n = "length xs"
  have inpt: "derives (2*?n+2) p (pair_store ?n []) [] (pair_store ?n [P ?n])"
    using assms unfolding reports_def by blast
  have out: "derives (2*?n+2) (power_phrase h 0) (pair_store ?n [P ?n])
      (replicate ((?n+1)^h) ()) (pair_store ?n [P ?n])"
    using power_output[of "[P ?n]" ?n "2*?n+2" h 0] by simp
  have post: "derives (2*?n+2) (Predict (\<lambda>v. if marked True v then power_phrase h 0 else Silent))
      (pair_store ?n [P ?n]) (bursts P h ?n) (pair_store ?n [P ?n])"
    by (rule derives.inspect, insert out, cases "P ?n"; simp_all add: bursts_def marked_def peek_def derives.skip)
  have room: "?n \<le> 2*?n+2" by arith
  show ?thesis
    by (subst translates_within[OF wrap_ok room], unfold wrap_start wrap_input gate_def,
        rule exI, rule derives_seq0[OF inpt post])
qed

theorem gated_certified:
  assumes "reports p P"
  shows "certified (wrap (gate p h))"
    and "generates (wrap (gate p h)) xs (bursts P h (length xs))"
proof -
  show "generates (wrap (gate p h)) xs (bursts P h (length xs))"
    using gate_semantics[OF assms, where h=h and xs=xs] unfolding generates_def by blast
  show "certified (wrap (gate p h))" unfolding certified_def
  proof (intro conjI wrap_ok allI)
    fix xs :: "unit list"
    obtain b where b: "translates (wrap (gate p h)) xs (bursts P h (length xs)) b"
      "b \<le> 2 * length xs+2" using gate_semantics[OF assms] by blast
    show "\<exists>ys b. translates (wrap (gate p h)) xs ys b \<and>
           b+2 \<le> multiplier (wrap (gate p h)) * (length xs+1)"
      by (intro exI conjI, rule b(1)) (use b(2) in \<open>simp add: wrap_def; linarith\<close>)
  qed
qed


lemma gate_depth:
  assumes d: "phrase_nesting p \<le> h"
  shows "grammar_nesting (wrap (gate p h)) = h"
proof -
  let ?f = "\<lambda>v. phrase_nesting (if marked True v then power_phrase h 0 else Silent)"
  have u: "Max (range ?f) \<le> h"
    by (rule Max.boundedI) (auto simp: power_depth split: if_splits)
  have in_set: "h \<in> range ?f"
    by (rule image_eqI[where x="\<lambda>_. Some True"]) (simp_all add: marked_def power_depth)
  have l: "h \<le> Max (range ?f)" by (intro Max_ge in_set) simp
  have eq: "Max (range ?f) = h" by (rule order_antisym[OF u l])
  show ?thesis by (simp only: wrap_depth gate_def phrase_nesting.simps eq max_absorb2[OF d])
qed


section \<open>Certification as absence of a reported event\<close>

definition checked :: "bp \<Rightarrow> bp" where
 "checked p = (p ;; Predict (\<lambda>v. if marked True v then Discard True ;; Discard True else Silent))"

lemma checked_depth: "grammar_nesting (wrap (checked p)) = phrase_nesting p"
proof -
  have d: "phrase_nesting (if marked True v then Discard True ;; Discard True else Silent) = 0" for v
    by (simp split: if_splits)
  show ?thesis by (simp only: wrap_depth checked_def phrase_nesting.simps d; simp)
qed

theorem checked_certification:
  assumes rep: "reports p P"
  shows "certified (wrap (checked p)) \<longleftrightarrow> (\<forall>n. \<not>P n)"
proof
  assume cert: "certified (wrap (checked p))"
  show "\<forall>n. \<not>P n"
  proof (intro allI notI)
    fix n assume hn: "P n"
    obtain ys b where t: "translates (wrap (checked p)) (replicate n ()) ys b"
      using cert unfolding certified_def by blast
    obtain u r k v s l where d: "derive p (pair_store n []) u r k"
      and post: "derive (if marked True (peek r) then Discard True ;; Discard True else Silent) r (v::unit list) s l"
      using t unfolding translates_def start_expansion wrap_start wrap_input checked_def
        derive.simps length_replicate by blast
    obtain m where o1: "derive p (pair_store n []) [] (pair_store n [P n]) m"
      using rep unfolding reports_def derives_iff by blast
    have eq: "r = pair_store n [P n]" using derive_deterministic[of p] d o1
      unfolding deterministic_def by blast
    show False using post by (auto simp: eq hn marked_def peek_def)
  qed
next
  assume none: "\<forall>n. \<not>P n"
  show "certified (wrap (checked p))"
    unfolding certified_def
  proof (intro conjI wrap_ok allI)
    fix xs :: "unit list"
    let ?n = "length xs"
    have inpt: "derives (2*?n+2) p (pair_store ?n []) [] (pair_store ?n [P ?n])"
      using rep unfolding reports_def by blast
    have post: "derives (2*?n+2) (Predict (\<lambda>v. if marked True v then Discard True ;; Discard True else Silent))
      (pair_store ?n [P ?n]) ([]::unit list) (pair_store ?n [P ?n])"
      by (rule derives.inspect, simp add: none marked_def peek_def derives.skip)
    have room: "?n \<le> 2*?n+2" by arith
    have tr: "\<exists>b. translates (wrap (checked p)) xs [] b \<and> b \<le> 2*?n+2"
      by (subst translates_within[OF wrap_ok room], unfold wrap_start wrap_input checked_def,
         rule exI, rule derives_seq0[OF inpt post])
    then obtain b where b: "translates (wrap (checked p)) xs [] b" "b \<le> 2*?n+2" by blast
    show "\<exists>ys b. translates (wrap (checked p)) xs ys b \<and> b+2 \<le> multiplier (wrap (checked p)) * (length xs+1)"
      by (intro exI conjI, rule b(1)) (use b(2) in \<open>simp add: wrap_def; linarith\<close>)
  qed
qed


definition minimizes_to where
  "minimizes_to G k \<longleftrightarrow> (\<exists>H::tiny. certified H \<and> grammar_nesting H \<le> k \<and>
       generates G = generates H)"

theorem diagnostic_gate:
  assumes rep: "reports p P" and d: "phrase_nesting p \<le> h" and low: "k < h"
  shows "certified (wrap (gate p h))"
    and "grammar_nesting (wrap (gate p h)) = h"
    and "minimizes_to (wrap (gate p h)) k \<longleftrightarrow> finite {n. P n}"
proof -
  show "certified (wrap (gate p h))" by (rule gated_certified[OF rep])
  show "grammar_nesting (wrap (gate p h)) = h" by (rule gate_depth[OF d])
  let ?G = "wrap (gate p h)"
  have g: "generates ?G xs (bursts P h (length xs))" for xs
    by (rule gated_certified(2)[OF rep])
  have eq: "generates ?G = generates H \<longleftrightarrow> (\<forall>xs. generates H xs (bursts P h (length xs)))"
    for H :: tiny
  proof
    assume "generates ?G = generates H" then show "\<forall>xs. generates H xs (bursts P h (length xs))"
      using g by metis
  next
    assume H: "\<forall>xs. generates H xs (bursts P h (length xs))"
    show "generates ?G = generates H"
      by (rule ext, rule ext) (metis H g generates_unique)
  qed
  show "minimizes_to ?G k \<longleftrightarrow> finite {n. P n}"
    unfolding minimizes_to_def finite_support_iff[OF low, symmetric] low_depth_def eq by blast
qed


section \<open>Bounded evaluation as the matrix of minimization\<close>

theorem minimization_by_execution:
  "certified G \<and> minimizes_to G k \<longleftrightarrow>
   (\<exists>H::tiny. grammar_nesting H \<le> k \<and>
    (\<forall>xs. execute G xs \<noteq> None \<and> execute G xs = execute H xs))"
proof
  assume "certified G \<and> minimizes_to G k"
  then obtain H :: tiny where g: "certified G" and h: "certified H"
    and k: "grammar_nesting H \<le> k" and eq: "generates G = generates H"
    unfolding minimizes_to_def by blast
  have eq': "execute G xs = execute H xs" for xs
  proof -
    obtain ys where y: "execute G xs = Some ys" using execute_total[OF g] by blast
    have "generates H xs ys" using execute_sound[OF y] eq by simp
    then show ?thesis using execute_complete[OF h] y by metis
  qed
  show "\<exists>H::tiny. grammar_nesting H \<le> k \<and>
    (\<forall>xs. execute G xs \<noteq> None \<and> execute G xs = execute H xs)"
    by (intro exI[of _ H] conjI k allI eq') (use g in \<open>simp only: certification_by_execution; blast\<close>)
next
  assume "\<exists>H::tiny. grammar_nesting H \<le> k \<and>
    (\<forall>xs. execute G xs \<noteq> None \<and> execute G xs = execute H xs)"
  then obtain H :: tiny where k: "grammar_nesting H \<le> k"
    and h: "\<forall>xs. execute G xs \<noteq> None \<and> execute G xs = execute H xs" by blast
  have cg: "certified G" and ch: "certified H" using h unfolding certification_by_execution by metis+
  have eq: "generates G = generates H"
    by (rule ext, rule ext, simp only: execute_correct[OF cg,symmetric] execute_correct[OF ch,symmetric])
      (use h in metis)
  then show "certified G \<and> minimizes_to G k" using cg ch k unfolding minimizes_to_def by blast
qed


text \<open>As a consistency check on the input convention, the constant signal
  needs just one push. It exercises both branches of the guard.\<close>

lemma constant_report [simp]: "reports (Store True b) (\<lambda>n. b)"
  unfolding reports_def by (intro allI, rule push_frame) simp

corollary constant_check:
  "certified (wrap (checked (Store True b))) \<longleftrightarrow> \<not>b"
  by (simp only: checked_certification[OF constant_report]; simp)

theorem exact_power:
  "certified (wrap (power_phrase h 0))"
  "grammar_nesting (wrap (power_phrase h 0)) = h"
  "generates (wrap (power_phrase h 0)) xs (replicate ((length xs+1)^h) ())"
proof -
  let ?G = "wrap (power_phrase h 0)"
  have t: "\<exists>b. translates ?G ys (replicate ((length ys+1)^h) ()) b \<and> b \<le> 2*length ys+1"
    for ys
  proof -
    have d: "derives (2*length ys+1) (power_phrase h 0) (pair_store (length ys) [])
        (replicate ((length ys+1)^h) ()) (pair_store (length ys) [])"
      using power_output[of "[]" "length ys" "2*length ys+1" h 0] by simp
    show ?thesis by (subst translates_within[OF wrap_ok]) (simp, unfold wrap_start wrap_input, rule exI, rule d)
  qed
  show "grammar_nesting ?G = h" by (simp only: wrap_depth power_depth add_0_right)
  show "generates ?G xs (replicate ((length xs+1)^h) ())" using t unfolding generates_def by blast
  show "certified ?G" unfolding certified_def
  proof (intro conjI wrap_ok allI)
    fix ys :: "unit list"
    obtain b where b: "translates ?G ys (replicate ((length ys+1)^h) ()) b" "b \<le> 2*length ys+1"
      using t by blast
    show "\<exists>zs b. translates ?G ys zs b \<and> b+2 \<le> multiplier ?G * (length ys+1)"
      by (intro exI conjI, rule b(1)) (use b(2) in \<open>simp add: wrap_def; linarith\<close>)
  qed
qed


ML \<open>
  val results = @{thms tabulate bursts_obstruction finite_support_iff minimizing_row
    bit_row power_depth power_output checked_depth checked_certification
    diagnostic_gate minimization_by_execution exact_power constant_check}
  val _ = if null (Thm_Deps.all_oracles results) andalso forall (null o Thm.hyps_of) results
          then () else error "Unexpected proof dependency"
\<close>

end
