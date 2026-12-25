theory Script_Time
  imports Script_Cost Compiled_Transducer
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
  fixes M :: "('i::finite,'a::finite,'inp,'out::finite) transducer"
  assumes run: "runs n a s ys t" and pos: "0 < n" and fit: "fits n s"
  shows "withinL (local_table M) (remaining n a s * (2*n+3))
    (at_front n (Ready (a # r)) s out)
    (at_front n (Ready r) t (rev ys @ out))"
  unfolding local_table_def
  using run fit
proof (induction arbitrary: r out rule: runs.induct)
  case (skip s)
  show ?case by (simp only: remaining.simps work.simps mult_1 rev.simps append_Nil,
    rule timed_jump[OF pos]) simp
next
  case (put s i a)
  show ?case by (simp only: remaining.simps work.simps mult_1 rev.simps append_Nil,
    rule timed_push[where s=s and i=i and x=a, OF pos _ put.hyps]) simp
next
  case (toss s i a xs)
  show ?case by (simp only: remaining.simps work.simps mult_1 rev.simps append_Nil,
    rule timed_pop[where s=s and i=i and x=a, OF pos _ toss.prems toss.hyps]) simp
next
  case (send c s)
  show ?case by (simp only: remaining.simps work.simps mult_1 rev.simps append_Nil append_Cons,
    rule timed_emit[OF pos]) simp
next
  case (seq a s u t b v w)
  have mid: "fits n t" by (rule effects_fits[OF script_effects[OF seq.hyps(1)] seq.prems])
  show ?case
    by (simp only: rev_append append_assoc,
        rule withinL_dispatch_pair[OF _ seq.IH(1)[OF seq.prems, of "b # r" out]
          seq.IH(2)[OF mid] remaining_seq[OF seq.prems mid]], rule timed_jump[OF pos]) simp
next
  case (inspect f s u t)
  show ?case by (rule withinL_dispatch[OF _ inspect.IH[OF inspect.prems] remaining_inspect[where f=f, OF inspect.prems]],
      rule timed_jump[OF pos]) simp
next
  case (stop g s R a)
  have cost: "remaining n (Loop R g a) s = 1" by (simp add: credit_def stop.hyps)
  show ?case by (simp only: cost mult_1 rev.simps append_Nil, rule timed_jump[OF pos])
    (simp add: stop.hyps)
next
  case (more g s a u t R v w)
  have mid: "fits n t" by (rule effects_fits[OF script_effects[OF more.hyps(2)] more.prems])
  show ?case
    by (simp only: rev_append append_assoc,
        rule withinL_dispatch_pair[OF _ more.IH(1)[OF more.prems, of "Loop R g a # r" out]
          more.IH(2)[OF mid]], rule timed_jump[OF pos], simp add: more.hyps(1),
        rule remaining_loop[where g=g and s=s, OF more.hyps(1) more.prems mid]) (use more.hyps(4) in simp)
qed

subsection \<open>The complete run, including acceptance\<close>

text \<open>One boot step, the body, and the accepting step. The input is read
  in place, so no preliminary pass is charged.\<close>

definition time_budget :: "nat \<Rightarrow> ('i,'a,'out) script \<Rightarrow> nat" where
  "time_budget n a = (2 + work n a) * (2*n + 3)"

lemma time_budget_covers:
  assumes fit: "fits n s"
  shows "1 + (remaining n a s * (2*n+3) + (2*n+3)) \<le> time_budget n a"
proof -
  let ?k = "2*n+3"
  have body: "remaining n a s * ?k \<le> work n a * ?k"
    by (rule mult_right_mono[OF remaining_bound[OF fit]]) simp
  have "1 \<le> ?k" by simp
  then show ?thesis unfolding time_budget_def using body by (simp add: algebra_simps)
qed

lemma runs_within_time_budget:
  fixes M :: "('i::finite,'a::finite,'inp,'out::finite) transducer"
  assumes ok: "proper M"
    and run: "runs (capacity M xs) (body M) (raw_store M xs) ys t"
  shows "withinL (local_table M) (time_budget (capacity M xs) (body M)) (initial M xs)
    (at_front (capacity M xs) Accept t (rev ys))"
proof -
  let ?n = "capacity M xs"
  let ?k = "2 * ?n + 3"
  let ?s = "raw_store M xs"
  have room: "length xs + 1 \<le> ?n" by (rule capacity_room[OF ok])
  have pos: "0 < ?n" using room by simp
  have fit: "fits ?n ?s" by (rule raw_fits[OF ok])
  have boot: "withinL (local_table M) 1 (initial M xs)
      (at_front ?n (Ready [body M]) ?s [])"
    by (rule withinL_one) (simp add: initial_def boot_def local_table_def)
  have main: "withinL (local_table M) (remaining ?n (body M) ?s * ?k)
      (at_front ?n (Ready [body M]) ?s [])
      (at_front ?n (Ready []) t (rev ys))"
    using script_time[where M=M and r="[]" and out="[]", OF run pos fit] by simp
  have finish: "withinL (local_table M) ?k (at_front ?n (Ready []) t (rev ys))
      (at_front ?n Accept t (rev ys))"
    unfolding local_table_def by (rule timed_finish[OF pos]) simp
  show ?thesis
    by (rule withinL_mono[OF withinL_trans[OF boot withinL_trans[OF main finish]]],
        rule time_budget_covers[OF fit])
qed

subsection \<open>A fixed polynomial in the number of input symbols\<close>

lemma time_budget_polynomial:
  fixes a :: "('i::finite,'a::finite,'out) script"
  assumes depth: "nesting a \<le> d"
  shows "time_budget n a \<le> (2 + work 0 a) * (2 * n + 3) ^ Suc d"
proof -
  let ?k = "2 * n + 3"
  have one: "1 \<le> ?k ^ d" by simp
  have main: "work n a \<le> work 0 a * ?k ^ d"
    by (rule order_trans[OF work_polynomial[OF depth]], rule mult_left_mono, rule power_mono) simp_all
  have "2 * 1 \<le> 2 * ?k ^ d" using one by (rule mult_left_mono) simp
  then have sum: "2 + work n a \<le> (2 + work 0 a) * ?k ^ d"
    using add_mono[of "2 * 1" "2 * ?k ^ d" "work n a" "work 0 a * ?k ^ d"] main
    by (simp add: distrib_right)
  have "time_budget n a \<le> ((2 + work 0 a) * ?k ^ d) * ?k"
    unfolding time_budget_def by (rule mult_right_mono[OF sum]) simp
  then show ?thesis by (simp only: power_Suc mult_ac)
qed

text \<open>The degree is one more than the loop nesting of the body: the
  nesting contributes one power of the tape width through loops and
  the local sweeps one more. No evaluation of the finite control table
  or enumeration of all possible columns is needed to apply the bound.\<close>

definition time_degree :: "('i,'a,'inp,'out) transducer \<Rightarrow> nat" where
  "time_degree M = Suc (nesting (body M))"

definition time_coefficient :: "('i,'a,'inp,'out) transducer \<Rightarrow> nat" where
  "time_coefficient M = (2 + work 0 (body M)) * (2 * factor M + 3) ^ time_degree M"

lemma capacity_polynomial:
  fixes M :: "('i::finite,'a::finite,'inp,'out::finite) transducer"
  shows "time_budget (capacity M xs) (body M) \<le> time_coefficient M * (length xs + 1) ^ time_degree M"
proof -
  have width: "2 * capacity M xs + 3 \<le> (2 * factor M + 3) * (length xs + 1)"
    unfolding capacity_def by (simp add: algebra_simps; linarith)
  have "time_budget (capacity M xs) (body M) \<le>
      (2 + work 0 (body M)) * (2 * capacity M xs + 3) ^ time_degree M"
    unfolding time_degree_def by (rule time_budget_polynomial) simp
  also have "\<dots> \<le> (2 + work 0 (body M)) * ((2 * factor M + 3) * (length xs + 1)) ^ time_degree M"
    by (rule mult_left_mono, rule power_mono[OF width]) simp_all
  also have "\<dots> = time_coefficient M * (length xs + 1) ^ time_degree M"
    by (simp only: time_coefficient_def power_mult_distrib mult.assoc)
  finally show ?thesis .
qed

theorem runs_polynomial_time:
  fixes M :: "('i::finite,'a::finite,'inp,'out::finite) transducer"
  assumes ok: "proper M"
    and run: "runs (capacity M xs) (body M) (raw_store M xs) ys t"
  obtains m z where
    "m \<le> time_coefficient M * (length xs + 1) ^ time_degree M"
    "stepsL (local_table M) m (initial M xs) z"
    "control z = Accept" "stepL (local_table M) z = None" "result z = ys"
proof -
  let ?z = "at_front (capacity M xs) Accept t (rev ys)"
  obtain m where cost: "m \<le> time_coefficient M * (length xs + 1) ^ time_degree M"
    and steps: "stepsL (local_table M) m (initial M xs) ?z"
    using withinL_mono[OF runs_within_time_budget[OF ok run] capacity_polynomial] unfolding withinL_def by auto
  show thesis by (rule that[OF cost steps]) (simp_all add: local_table_def)
qed

end
