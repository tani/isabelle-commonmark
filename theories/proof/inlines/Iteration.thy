theory Iteration
  imports Invariant
begin

context inline_room
begin

lemma scan_iteration:
  assumes step: "\<And>c xs acc st ws zs q. held (c#xs) acc st ws zs \<Longrightarrow>
    arrives i_step (i_live (c#xs) q archive ws zs) (cvi_step rs q (c#xs) acc st)"
    and inv: "held xs acc st ws zs"
  obtains qf wf zf a b where
    "held [] a b wf zf" "cvi_unwind a b = cvi_run rs q xs acc st"
    "derives n i_scan (i_live xs q archive ws zs) [] (i_live [] qf archive wf zf)"
proof -
  have all: "\<And>q acc st ws zs. held xs acc st ws zs \<Longrightarrow>
    \<exists>qf wf zf a b. held [] a b wf zf \<and> cvi_unwind a b = cvi_run rs q xs acc st \<and>
      derives n i_scan (i_live xs q archive ws zs) [] (i_live [] qf archive wf zf)"
  proof (induction xs rule: measure_induct_rule[where f=length])
    case (less xs)
    show ?case
    proof (cases xs)
      case Nil
      have run: "derives n i_scan (i_live [] q archive ws zs) [] (i_live [] q archive ws zs)"
        unfolding i_scan_def by (rule derives.stop) (simp add: peek_def i_full_def)
      show ?thesis using less.prems run Nil by (simp only: cvi_run.simps; blast)
    next
      case (Cons c rest)
      obtain p ys a b where eq: "cvi_step rs q (c#rest) acc st = (p,ys,a,b)"
        by (cases "cvi_step rs q (c#rest) acc st") auto
      have len: "length ys < length xs" using cvi_step_length[of "c#rest" rs q acc st p ys a b] eq Cons by simp
      have len': "length ys < length (c#rest)" using len Cons by simp
      obtain v z where first: "derives n i_step (i_live (c#rest) q archive ws zs) [] (i_live ys p archive v z)"
        and held: "held ys a b v z"
        using step[of c rest acc st ws zs q] less.prems Cons eq unfolding arrives_def by auto
      obtain qf wf zf af bf where h: "held [] af bf wf zf"
        and result: "cvi_unwind af bf = cvi_run rs p ys a b"
        and tail: "derives n i_scan (i_live ys p archive v z) [] (i_live [] qf archive wf zf)"
        using less.IH[OF len held] by blast
      have run: "derives n i_scan (i_live (c#rest) q archive ws zs) [] (i_live [] qf archive wf zf)"
        unfolding i_scan_def by (rule derives_more0[OF _ first tail[unfolded i_scan_def]]) (use len' in \<open>simp_all add: peek_def i_full_def\<close>)
      have unfold: "cvi_run rs q xs acc st = cvi_run rs p ys a b"
        using Cons eq by (simp only: cvi_run.simps prod.case)
      show ?thesis
        apply (rule exI[where x=qf], rule exI[where x=wf], rule exI[where x=zf], rule exI[where x=af], rule exI[where x=bf])
        using h result run Cons unfold by simp
    qed
  qed
  obtain qf wf zf a b where h: "held [] a b wf zf" and r: "cvi_unwind a b = cvi_run rs q xs acc st"
    and run: "derives n i_scan (i_live xs q archive ws zs) [] (i_live [] qf archive wf zf)"
    using all[OF inv] by blast
  show thesis by (rule that[OF h r run])
qed


theorem field_iteration:
  assumes step: "\<And>c xs acc st ws zs q. held (c#xs) acc st ws zs \<Longrightarrow>
    arrives i_step (i_live (c#xs) q archive ws zs) (cvi_step rs q (c#xs) acc st)"
  obtains w where "paints rs w (parse_inlines rs base)" "length w \<le> 6200 * length base"
    "derives n inline_field (i_live base None archive [] []) [] (i_at [] None archive [] [] (finished w))"
proof -
  have initial: "held base [] [] (ticks (length base)) []"
    unfolding held_def using clock_on.nil[where base=base and u="[]" and xs=base] empty_group by simp
  have cap: "length base \<le> n" using space by (simp add: distrib_left; linarith)
  have start: "derives n (use_ck ck_start) (i_live base None archive [] []) []
    (i_live base None archive (ticks (length base)) [])"
    by (rule i_clock_blank[OF ck_start_derives[OF cap]])
  obtain qf wf zf a b where inv: "held [] a b wf zf"
    and result: "cvi_unwind a b = cvi_run rs None base [] []"
    and scan: "derives n i_scan (i_live base None archive (ticks (length base)) []) []
      (i_live [] qf archive wf zf)"
    by (rule scan_iteration[OF step initial]) blast
  have group: "grouped rs a b zf" and bound: "length zf \<le> 3100 * length base"
    using inv unfolding held_def by auto
  have flat: "length (b_flatten zf) \<le> 6200 * length base"
    using b_flat_bound[of zf] bound by (simp add: distrib_left; linarith)
  have room: "length (b_flatten zf) \<le> n" using flat space by (simp add: distrib_left; linarith)
  obtain w where paint: "paints rs w (resolve_runs (rev (cvi_unwind a b)))"
    and size: "length w \<le> length (b_flatten zf)"
    and resolve: "derives n e_resolve (e_idle (b_flatten zf) []) [] (e_idle (finished w) [])"
    by (rule resolve_in_place[OF grouped_finish[OF group] room])
  have finish: "derives n i_finish (i_live [] qf archive wf zf) [] (i_at [] None archive [] [] (finished w))"
    unfolding i_finish_def
    by (rule derives_seq0[OF i_clean_derives derives_seq0[OF use_b_derives[OF b_finish_derives[OF held_sizes(4)[OF inv]]] use_e_derives[OF resolve]]])
  have all: "derives n inline_field (i_live base None archive [] []) [] (i_at [] None archive [] [] (finished w))"
    unfolding inline_field_def by (rule derives_seq0[OF start derives_seq0[OF scan finish]])
  have paint2: "paints rs w (parse_inlines rs base)"
    unfolding parse_inlines_def using paints_merges[OF paint] result by simp
  show thesis by (rule that[OF paint2 _ all]) (use size flat in linarith)
qed
end
end
