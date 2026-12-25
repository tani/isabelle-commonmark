theory Grammar_To_Offline
  imports Stack_To_Offline Offline_To_Grammar
begin

section \<open>Certified grammars run on off-line transducers\<close>

subsection \<open>The copy phase stays in the window\<close>

lemma window_I:
  assumes "- int n \<le> h" and "h \<le> stack_base i0 i" and "Suc n \<le> B"
  shows "h \<in> window i0 B i"
  using assms by (cases "i = i0") auto

lemma copy_within:
  assumes K: "3 \<le> K"
  shows "within xs (front_machine i0 code p q0) (2 * length xs + 3) (ostart Seek None)
      (window i0 (K * (length xs + 1) - 2))"
  unfolding within_def
proof (intro allI impI)
  fix r assume r: "r \<le> 2 * length xs + 3"
  let ?M = "front_machine i0 code p q0"
  let ?n = "length xs"
  let ?B = "K * (?n + 1) - 2"
  have "3 * (?n + 1) \<le> K * (?n + 1)" using K by (rule mult_le_mono1)
  then have B: "?n + 1 \<le> ?B" by simp
  have B': "Suc ?n \<le> ?B" using B by simp
  have zero: "0 \<in> window i0 ?B i" for i
    by (rule window_I[OF _ _ B']) simp_all
  consider (seek) "r \<le> ?n + 1" | (turn) "r = ?n + 2" | (final) "r = 2 * ?n + 3"
    | (copy) "?n + 3 \<le> r" "r \<le> 2 * ?n + 2"
    using r by linarith
  then show "\<exists>D. orun xs ?M r (ostart Seek None) = Some D \<and> (\<forall>i. ohd D i \<in> window i0 ?B i)"
  proof cases
    case seek
    let ?D = "(| ost = Seek, oip = r, ohd = (\<lambda>_. 0), ocell = (\<lambda>_ _. None), oout = [] |)"
    have "orun xs ?M r (ostart Seek None) = Some ?D"
      using seek_iter[of 0 r xs i0 code p q0] seek by (simp add: ostart_def)
    moreover have "\<forall>i. ohd ?D i \<in> window i0 ?B i" using zero by simp
    ultimately show ?thesis by blast
  next
    case turn
    let ?D = "(| ost = Check, oip = ?n, ohd = (\<lambda>_. 0), ocell = (\<lambda>_ _. None), oout = [] |)"
    have eq: "r = Suc (Suc ?n)" using turn by simp
    have "orun xs ?M r (ostart Seek None) = Some ?D"
      unfolding eq by (rule seek_end)
    moreover have "\<forall>i. ohd ?D i \<in> window i0 ?B i" using zero by simp
    ultimately show ?thesis by blast
  next
    case final
    have run: "orun xs ?M r (ostart Seek None) = Some (copy_result i0 code xs q0)"
      unfolding final by (rule copy_phase_run(1)[OF K])
    have ok: "run_ok i0 p q0 (raw i0 (map code xs)) ?B (copy_result i0 code xs q0)"
      by (rule copy_phase_run(2)[OF K])
    show ?thesis using run run_ok_window[OF ok] by blast
  next
    case copy
    define k where "k = r - (?n + 3)"
    have n1: "1 \<le> ?n" and kle: "k \<le> ?n - 1" and eq: "r = Suc (Suc ?n) + Suc k"
      using copy unfolding k_def by linarith+
    have first: "orun xs ?M (Suc k)
        (| ost = Check, oip = ?n, ohd = (\<lambda>_. 0), ocell = (\<lambda>_ _. None), oout = [] |) =
        Some (copy_conf k xs code i0)"
      by (simp only: orun.simps check_to_copy[OF n1] option.case copy_iter[OF n1 kle])
    have run: "orun xs ?M r (ostart Seek None) = Some (copy_conf k xs code i0)"
      unfolding eq by (rule orun_append[OF seek_end first])
    have "ohd (copy_conf k xs code i0) i \<in> window i0 ?B i" for i
    proof (cases "i = i0")
      case True
      have low: "- int ?n \<le> -1 - int k" using kle n1 by linarith
      have mem: "-1 - int k \<in> window i0 ?B i0"
        by (rule window_I[OF low _ B']) simp
      have eq: "ohd (copy_conf k xs code i0) i = -1 - int k" using True by simp
      show ?thesis unfolding eq using mem by (simp only: True)
    next
      case False
      then have eq: "ohd (copy_conf k xs code i0) i = 0" by simp
      show ?thesis unfolding eq by (rule zero)
    qed
    then show ?thesis using run by blast
  qed
qed

lemma within_append:
  assumes a: "within xs M j C W" and run: "orun xs M j C = Some C1"
    and b: "within xs M k C1 W"
  shows "within xs M (j + k) C W"
  unfolding within_def
proof (intro allI impI)
  fix r assume r: "r \<le> j + k"
  show "\<exists>D. orun xs M r C = Some D \<and> (\<forall>i. ohd D i \<in> W i)"
  proof (cases "r \<le> j")
    case True
    then show ?thesis using a unfolding within_def by blast
  next
    case False
    then have le: "r - j \<le> k" and eq: "r = j + (r - j)" using r by linarith+
    obtain D where D: "orun xs M (r - j) C1 = Some D" "\<forall>i. ohd D i \<in> W i"
      using b le unfolding within_def by blast
    have "orun xs M (j + (r - j)) C = Some D" by (rule orun_append[OF run D(1)])
    then show ?thesis using D(2) eq by auto
  qed
qed

lemma within_visited:
  assumes "within xs M k C (window i0 n)"
  shows "card (ovisited xs M k C i) \<le> Suc n"
proof -
  have "ovisited xs M k C i \<subseteq> window i0 n i"
  proof
    fix h assume "h \<in> ovisited xs M k C i"
    then obtain D j where h: "h = ohd D i" "j \<le> k" "orun xs M j C = Some D"
      unfolding ovisited_def by blast
    then show "h \<in> window i0 n i" using assms unfolding within_def by fastforce
  qed
  then have "card (ovisited xs M k C i) \<le> card (window i0 n i)"
    by (intro card_mono) simp_all
  then show ?thesis by simp
qed

subsection \<open>A finite closed set of control states\<close>

definition offline_states :: "'q set \<Rightarrow> ('q,'i,'a) ostate set" where
  "offline_states A = {Seek, Check, Copy} \<union> Run ` A
     \<union> (\<lambda>(r,i,a). WriteState r i a) ` (A \<times> UNIV \<times> UNIV)"

lemma offline_states_finite:
  "finite A \<Longrightarrow> finite (offline_states A :: ('q,'i::finite,'a::finite) ostate set)"
  by (simp add: offline_states_def)

lemma offline_states_closed:
  assumes closed: "\<And>q v. q \<in> A \<Longrightarrow> next_pc (p q v) \<subseteq> A" and q0: "q0 \<in> A"
    and s: "s \<in> offline_states A"
    and step: "front_machine i0 code p q0 s sc h = Some (OStep s' im wm out)"
  shows "s' \<in> offline_states A"
proof -
  have runI: "Run r \<in> offline_states A" if "r \<in> A" for r
    using that by (auto simp: offline_states_def)
  have writeI: "WriteState r j a \<in> offline_states A" if "r \<in> A" for r j a
    unfolding offline_states_def
    by (rule UnI2, rule image_eqI[where x="(r,j,a)"]) (simp_all add: that)
  have base: "Seek \<in> offline_states A" "Check \<in> offline_states A" "Copy \<in> offline_states A"
    by (simp_all add: offline_states_def)
  show ?thesis
  proof (cases s)
    case (Run q)
    then have "q \<in> A" using s by (auto simp: offline_states_def)
    then have "next_pc (p q h) \<subseteq> A" by (rule closed)
    then show ?thesis using step Run
      by (cases "p q h") (auto simp: front_machine_def intro: runI writeI)
  next
    case (WriteState r j a)
    then have "r \<in> A" using s by (auto simp: offline_states_def)
    then show ?thesis using step WriteState by (auto simp: front_machine_def intro: runI)
  qed (use step base runI[OF q0] in \<open>auto simp: front_machine_def split: scanned.splits\<close>)
qed

subsection \<open>Stack programs and grammars\<close>

theorem stack_to_offline:
  fixes p :: "('q,'i,'a,'o) program" and code :: "'inp \<Rightarrow> 'a"
  assumes K: "3 \<le> K" and h: "1 \<le> h" and comp: "stack_computes K h c code i0 p q0 f"
  shows "offline_computes K h (2 * c + 3) None (front_machine i0 code p q0) Seek f"
  unfolding offline_computes_def
proof
  fix xs :: "'inp list"
  let ?M = "front_machine i0 code p q0"
  let ?n = "length xs"
  let ?B = "K * (?n + 1) - 2"
  let ?m = "c * (?n + 1) ^ h"
  have exec: "budget ?B ?m p q0 (raw i0 (map code xs)) (f xs)"
    using comp unfolding stack_computes_def by blast
  have sim: "\<exists>j C. j \<le> 2 * ?m \<and>
      orun xs ?M j (copy_result i0 code xs q0) = Some C \<and>
      ostep xs ?M C = None \<and>
      oout C = oout (copy_result i0 code xs q0 :: (('q,'i,'a) ostate,'i,'a option,'o) oconfig) @ f xs \<and>
      within xs ?M j (copy_result i0 code xs q0) (window i0 ?B)"
    by (rule simulate_budget[OF exec copy_phase_run(2)[OF K]])
  from sim obtain j where "\<exists>C. j \<le> 2 * ?m \<and>
      orun xs ?M j (copy_result i0 code xs q0) = Some C \<and>
      ostep xs ?M C = None \<and>
      oout C = oout (copy_result i0 code xs q0 :: (('q,'i,'a) ostate,'i,'a option,'o) oconfig) @ f xs \<and>
      within xs ?M j (copy_result i0 code xs q0) (window i0 ?B)" by (rule exE)
  then obtain C where all: "j \<le> 2 * ?m \<and>
      orun xs ?M j (copy_result i0 code xs q0) = Some C \<and>
      ostep xs ?M C = None \<and>
      oout C = oout (copy_result i0 code xs q0 :: (('q,'i,'a) ostate,'i,'a option,'o) oconfig) @ f xs \<and>
      within xs ?M j (copy_result i0 code xs q0) (window i0 ?B)" by (rule exE)
  have j: "j \<le> 2 * ?m" using all by (rule conjunct1)
  have run: "orun xs ?M j (copy_result i0 code xs q0) = Some C"
    using all by (elim conjE)
  have halt: "ostep xs ?M C = None" using all by (elim conjE)
  have out: "oout C = oout (copy_result i0 code xs q0 :: (('q,'i,'a) ostate,'i,'a option,'o) oconfig) @ f xs"
    using all by (elim conjE)
  have inside: "within xs ?M j (copy_result i0 code xs q0) (window i0 ?B)"
    using all by (elim conjE)
  let ?k = "(2 * ?n + 3) + j"
  have total: "orun xs ?M ?k (ostart Seek None) = Some C"
    by (rule orun_append[OF copy_phase_run(1)[OF K] run])
  have whole: "within xs ?M ?k (ostart Seek None) (window i0 ?B)"
    by (rule within_append[OF copy_within[OF K] copy_phase_run(1)[OF K] inside])
  have result: "oout C = f xs" using out by (simp add: copy_result_def)
  have linear: "?n + 1 \<le> (?n + 1) ^ h"
    using power_increasing[OF h, of "?n + 1"] by simp
  have "?k \<le> 2 * ?m + 3 * (?n + 1) ^ h" using j linear by linarith
  also have "\<dots> = (2 * c + 3) * (?n + 1) ^ h" by (simp add: distrib_right)
  finally have time: "?k \<le> (2 * c + 3) * (?n + 1) ^ h" .
  have "3 * (?n + 1) \<le> K * (?n + 1)" using K by (rule mult_le_mono1)
  then have B: "Suc ?B \<le> K * (?n + 1)" by simp
  have space: "\<forall>i. card (ovisited xs ?M ?k (ostart Seek None) i) \<le> K * (?n + 1)"
    using within_visited[OF whole] B order_trans by blast
  show "\<exists>k C. orun xs ?M k (ostart Seek None) = Some C \<and> ostep xs ?M C = None \<and>
      oout C = f xs \<and> k \<le> (2 * c + 3) * (length xs + 1) ^ h \<and>
      (\<forall>i. card (ovisited xs ?M k (ostart Seek None) i) \<le> K * (length xs + 1))"
    by (intro exI[of _ ?k] exI[of _ C] conjI total halt result time space)
qed

theorem grammar_to_offline:
  fixes G :: "('v,'i::finite,'a::finite,'inp,'o::finite) grammar"
  assumes cert: "certified G" and depth: "grammar_nesting G \<le> h" and h: "1 \<le> h"
    and gen: "\<And>xs ys. generates G xs ys \<longleftrightarrow> ys = f xs"
  shows "\<exists>(Q :: (nat,'i,'a) ostate set)
      (M :: ((nat,'i,'a) ostate,'i,'a option,'inp,'o) offline) s0.
    finite Q \<and> s0 \<in> Q \<and>
    (\<forall>s\<in>Q. \<forall>sc v s' im wm out. M s sc v = Some (OStep s' im wm out) \<longrightarrow> s' \<in> Q) \<and>
    offline_computes (multiplier G) h
      (2 * (grammar_work G * (2 * multiplier G) ^ h) + 3) None M s0 f"
proof -
  obtain g :: "('i,'a,'o) pc \<Rightarrow> nat"
    where inj: "inj_on g (addresses (body (compile_grammar G)))"
    using finite_imp_inj_to_nat_seg[OF addresses_finite] by blast
  note res = grammar_to_stack_embed[OF cert depth gen inj]
  have K: "3 \<le> multiplier G"
    using certified_well_formed[OF cert] by (simp add: well_formed_def)
  let ?A = "g ` addresses (body (compile_grammar G))"
  let ?q0 = "g [body (compile_grammar G)]"
  let ?p = "\<lambda>n v. map_action g
      (dispatch (inv_into (addresses (body (compile_grammar G))) g n) v)"
  let ?M = "front_machine (raw_lane G) (raw_code G) ?p ?q0
      :: ((nat,'i,'a) ostate,'i,'a option,'inp,'o) offline"
  let ?Q = "offline_states ?A :: (nat,'i,'a) ostate set"
  have fin: "finite ?Q" by (rule offline_states_finite[OF res(1)])
  have start: "Seek \<in> ?Q" by (simp add: offline_states_def)
  have closed: "\<forall>s\<in>?Q. \<forall>sc v s' im wm out.
      ?M s sc v = Some (OStep s' im wm out) \<longrightarrow> s' \<in> ?Q"
  proof (intro ballI allI impI)
    fix s sc v s' im wm out
    assume s: "s \<in> ?Q" and step: "?M s sc v = Some (OStep s' im wm out)"
    have cl: "next_pc (?p q w) \<subseteq> ?A" if "q \<in> ?A" for q w
      using res(3) that by blast
    show "s' \<in> ?Q" by (rule offline_states_closed[OF cl res(2) s step])
  qed
  have comp: "offline_computes (multiplier G) h
      (2 * (grammar_work G * (2 * multiplier G) ^ h) + 3) None ?M Seek f"
    by (rule stack_to_offline[OF K h res(4)])
  show ?thesis
    by (intro exI[of _ ?Q] exI[of _ ?M] exI[of _ Seek] conjI fin start closed comp)
qed

ML \<open>
  val endpoints = @{thms offline_unique copy_phase_run simulate_budget stack_to_offline
    grammar_to_offline}
  val _ = if null (Thm_Deps.all_oracles endpoints) andalso forall (null o Thm.hyps_of) endpoints
          then () else error "Unexpected proof dependency"
\<close>

end
