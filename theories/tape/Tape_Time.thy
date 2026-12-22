theory Tape_Time
  imports Tape_Cost Tape_Run Tape_Normalize_Time
begin

section \<open>From ranked scripts to local transitions\<close>

text \<open>One dispatch contributes at most two sweeps and three boundary
  steps. The continuation is arbitrary, as is the prefix already written
  to the output. Thus appending output never incurs a copying charge.\<close>

lemma withinL_dispatch:
  assumes first: "withinL d k s t" and rest: "withinL d (a * k) t u"
    and bound: "1 + a \<le> b"
  shows "withinL d (b * k) s u"
  by (rule withinL_mono[OF withinL_trans[OF first rest]])
    (use mult_right_mono[OF bound, of k] in \<open>simp add: distrib_right\<close>)

lemma withinL_dispatch_pair:
  assumes first: "withinL d k s t" and left: "withinL d (a * k) t u"
    and right: "withinL d (b * k) u v" and bound: "1 + (a + b) \<le> c"
  shows "withinL d (c * k) s v"
  by (rule withinL_dispatch[OF first _ bound])
    (simp only: distrib_right withinL_trans[OF left right])

lemma script_time:
  fixes M :: "('i::finite,'a::finite) transducer"
  assumes run: "runs n a s ys t" and pos: "0 < n" and fit: "fits n s"
  shows "withinL (local_table M) (remaining n a s * (2*n+3))
    (at_front n (Ready (Inr (a # r))) s out)
    (at_front n (Ready (Inr r)) t (rev ys @ out))"
  using run fit
proof (induction arbitrary: r out rule: runs.induct)
  case (skip s)
  show ?case by (simp only: remaining.simps work.simps mult_1 rev.simps append_Nil,
    rule timed_jump[OF pos]) (simp add: code_of_def)
next
  case (put s i a)
  show ?case by (simp only: remaining.simps work.simps mult_1 rev.simps append_Nil,
    rule timed_push[where s=s and i=i and x=a, OF pos _ put.hyps]) (simp add: code_of_def)
next
  case (toss s i a xs)
  show ?case by (simp only: remaining.simps work.simps mult_1 rev.simps append_Nil,
    rule timed_pop[where s=s and i=i and x=a, OF pos _ toss.prems toss.hyps]) (simp add: code_of_def)
next
  case (send c s)
  show ?case by (simp only: remaining.simps work.simps mult_1 rev.simps append_Nil append_Cons,
    rule timed_emit[OF pos]) (simp add: code_of_def)
next
  case (seq a s u t b v w)
  have mid: "fits n t" by (rule effects_fits[OF script_effects[OF seq.hyps(1)] seq.prems])
  show ?case
    by (simp only: rev_append append_assoc,
        rule withinL_dispatch_pair[OF _ seq.IH(1)[OF seq.prems, of "b # r" out]
          seq.IH(2)[OF mid] remaining_seq[OF seq.prems mid]], rule timed_jump[OF pos])
       (simp add: code_of_def)
next
  case (inspect f s u t)
  show ?case by (rule withinL_dispatch[OF _ inspect.IH[OF inspect.prems] remaining_inspect[where f=f, OF inspect.prems]],
      rule timed_jump[OF pos]) (simp add: code_of_def)
next
  case (stop g s R a)
  have cost: "remaining n (Loop R g a) s = 1" by (simp add: credit_def stop.hyps)
  show ?case by (simp only: cost mult_1 rev.simps append_Nil, rule timed_jump[OF pos])
    (simp add: code_of_def stop.hyps)
next
  case (more g s a u t R v w)
  have mid: "fits n t" by (rule effects_fits[OF script_effects[OF more.hyps(2)] more.prems])
  show ?case
    by (simp only: rev_append append_assoc,
        rule withinL_dispatch_pair[OF _ more.IH(1)[OF more.prems, of "Loop R g a # r" out]
          more.IH(2)[OF mid]], rule timed_jump[OF pos], simp add: code_of_def more.hyps(1),
        rule remaining_loop[where g=g and s=s, OF more.hyps(1) more.prems mid]) (use more.hyps(4) in simp)
qed

subsection \<open>The complete run, including preparation and acceptance\<close>

definition time_budget :: "nat \<Rightarrow> ('i,'a) script \<Rightarrow> nat" where
  "time_budget n a = (2*n + 3 + work n a) * (2*n + 3)"

lemma time_budget_covers:
  assumes len: "l \<le> n" and fit: "fits n s"
  shows "1 + ((2*l+1) * (2*n+3) + (remaining n a s * (2*n+3) + (2*n+3))) \<le> time_budget n a"
proof -
  let ?k = "2*n+3"
  have norm: "(2*l+1) * ?k \<le> (2*n+1) * ?k" by (intro mult_right_mono) (use len in simp_all)
  have body: "remaining n a s * ?k \<le> work n a * ?k"
    by (rule mult_right_mono[OF remaining_bound[OF fit]]) simp
  show ?thesis unfolding time_budget_def using norm body by (simp add: algebra_simps; linarith)
qed

lemma compile_time:
  fixes M :: "('i::finite,'a::finite) transducer"
  assumes ok: "proper M"
    and run: "runs (capacity M xs) (body M) (line_store M (line_tokens xs)) ys t"
  shows "withinL (local_table M) (time_budget (capacity M xs) (body M)) (initial M xs)
    (at_front (capacity M xs) Accept t (rev ys))"
proof -
  let ?n = "capacity M xs"
  let ?k = "2 * ?n + 3"
  let ?s = "raw_store M xs"
  let ?u = "line_store M (line_tokens xs)"
  have room: "length xs + 1 \<le> ?n" by (rule capacity_room[OF ok])
  have pos: "0 < ?n" using room by simp
  have len: "length (line_tokens xs) \<le> ?n" by (rule order_trans[OF line_tokens_length room])
  have fit: "fits ?n ?u" using len by (simp add: fits_def line_store_def)
  have boot: "withinL (local_table M) 1 (initial M xs)
      (at_front ?n (Ready (Inl (Scan AtStart))) ?s [])"
    by (rule withinL_one) (simp add: initial_def boot_def)
  have norm: "withinL (local_table M) ((2 * length xs + 1) * ?k)
      (at_front ?n (Ready (Inl (Scan AtStart))) ?s [])
      (at_front ?n (Ready (Inr [body M])) ?u [])"
  proof -
    have empty: "?s (line_track M) = []" using ok by (auto simp: proper_def raw_store_def)
    have ne: "input_track M \<noteq> line_track M" using ok by (simp add: proper_def)
    have inv: "\<And>c. extract_raw M (inject_raw M c) = c" using ok by (simp add: proper_def)
    have input: "?s (input_track M) = map (inject_raw M) xs" by (simp add: raw_store_def)
    have space: "length (?s (line_track M)) + length (line_tokens xs) \<le> ?n" using len empty by simp
    show ?thesis unfolding code_of_def
      using norm_pass_time[where inject="inject_raw M" and decode="extract_raw M" and s="?s"
        and tok="inject_line M" and p=dispatch and out="[]",
        OF inv ne pos input raw_fits[OF ok] space, of "[body M]"] by (simp only: empty append_Nil2 prepared_store)
  qed
  have main: "withinL (local_table M) (remaining ?n (body M) ?u * ?k)
      (at_front ?n (Ready (Inr [body M])) ?u [])
      (at_front ?n (Ready (Inr [])) t (rev ys))"
    using script_time[where M=M and r="[]" and out="[]", OF run pos fit] by simp
  have finish: "withinL (local_table M) ?k (at_front ?n (Ready (Inr [])) t (rev ys))
      (at_front ?n Accept t (rev ys))"
    by (rule timed_finish[OF pos]) (simp add: code_of_def)
  show ?thesis
    by (rule withinL_mono[OF withinL_trans[OF boot withinL_trans[OF norm withinL_trans[OF main finish]]]],
        rule time_budget_covers[OF _ fit]) (use room in simp)
qed

subsection \<open>A fixed polynomial in the number of input scalars\<close>

lemma time_budget_polynomial:
  fixes a :: "('i::finite,'a::finite) script"
  assumes depth: "nesting a \<le> d" and positive: "1 \<le> d"
  shows "time_budget n a \<le> (1 + work 0 a) * (2 * n + 3) ^ Suc d"
proof -
  let ?k = "2 * n + 3"
  have prepare: "?k \<le> ?k ^ d" using power_increasing[OF positive, of "?k"] by simp
  have main: "work n a \<le> work 0 a * ?k ^ d"
    by (rule order_trans[OF work_polynomial[OF depth]], rule mult_left_mono, rule power_mono) simp_all
  have sum: "?k + work n a \<le> (1 + work 0 a) * ?k ^ d"
    using add_mono[OF prepare main] by (simp add: distrib_right)
  have "time_budget n a \<le> ((1 + work 0 a) * ?k ^ d) * ?k"
    unfolding time_budget_def by (rule mult_right_mono[OF sum]) simp
  then show ?thesis by (simp only: power_Suc mult_ac)
qed

text \<open>The degree depends on the program alone: at least one power for
  normalization, or the maximum loop nesting if larger, then one more
  power for the local sweeps. No evaluation of the finite control table
  or enumeration of all possible columns is needed to apply the bound.\<close>

definition time_degree :: "('i,'a) transducer \<Rightarrow> nat" where
  "time_degree M = Suc (max 1 (nesting (body M)))"

definition time_coefficient :: "('i,'a) transducer \<Rightarrow> nat" where
  "time_coefficient M = (1 + work 0 (body M)) * (2 * factor M + 3) ^ time_degree M"

lemma capacity_polynomial:
  fixes M :: "('i::finite,'a::finite) transducer"
  shows "time_budget (capacity M xs) (body M) \<le> time_coefficient M * (length xs + 1) ^ time_degree M"
proof -
  have width: "2 * capacity M xs + 3 \<le> (2 * factor M + 3) * (length xs + 1)"
    unfolding capacity_def by (simp add: algebra_simps; linarith)
  have "time_budget (capacity M xs) (body M) \<le>
      (1 + work 0 (body M)) * (2 * capacity M xs + 3) ^ time_degree M"
    unfolding time_degree_def by (rule time_budget_polynomial) simp_all
  also have "\<dots> \<le> (1 + work 0 (body M)) * ((2 * factor M + 3) * (length xs + 1)) ^ time_degree M"
    by (rule mult_left_mono, rule power_mono[OF width]) simp_all
  also have "\<dots> = time_coefficient M * (length xs + 1) ^ time_degree M"
    by (simp only: time_coefficient_def power_mult_distrib mult.assoc)
  finally show ?thesis .
qed

theorem compile_polynomial:
  fixes M :: "('i::finite,'a::finite) transducer"
  assumes ok: "proper M"
    and run: "runs (capacity M xs) (body M) (line_store M (line_tokens xs)) ys t"
  obtains m z where
    "m \<le> time_coefficient M * (length xs + 1) ^ time_degree M"
    "stepsL (local_table M) m (initial M xs) z"
    "control z = Accept" "stepL (local_table M) z = None" "result z = ys"
proof -
  let ?z = "at_front (capacity M xs) Accept t (rev ys)"
  obtain m where cost: "m \<le> time_coefficient M * (length xs + 1) ^ time_degree M"
    and steps: "stepsL (local_table M) m (initial M xs) ?z"
    using withinL_mono[OF compile_time[OF ok run] capacity_polynomial] unfolding withinL_def by auto
  show thesis by (rule that[OF cost steps]) simp_all
qed

end
