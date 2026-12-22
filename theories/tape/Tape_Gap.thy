theory Tape_Gap
  imports Tape_Packets
begin

lemma direct_output_runs:
  fixes s :: "('i channel, 'a symbol) store"
  assumes bound: "0 < n" and events: "s (Inl Events) = ev e # rest"
    and flag: "s (Inl Last) = fresh_flag marker f"
  shows "runs n (Toss (Inl Events) ;; emit_one (Inl Last) marker e) s
    (event_bytes f e) (s(Inl Events := rest, Inl Last := fresh_flag marker (event_fresh f e)))"
proof -
  have pop: "runs n (Toss (Inl Events)) s [] (s(Inl Events := rest))"
    using events by (rule runs.toss)
  have one: "runs n (emit_one (Inl Last) marker e) (s(Inl Events := rest))
    (event_bytes f e) (s(Inl Events := rest, Inl Last := fresh_flag marker (event_fresh f e)))"
    by (rule emit_one_runs[OF bound]) (simp add: flag)
  show ?thesis by (rule runs_seq0[OF pop one])
qed

lemma gap_loop_runs:
  fixes s :: "('i channel, 'a symbol) store"
  assumes bound: "0 < n" and events: "s (Inl Events) = map ev gap @ sym RefEnd # rest"
    and flag: "s (Inl Last) = fresh_flag marker f"
  shows "runs n (Loop (Consume (Inl Events)) (\<lambda>v. case v (Inl Events) of Some (Inl x) \<Rightarrow> True | _ \<Rightarrow> False)
    (Inspect (\<lambda>v. case v (Inl Events) of Some (Inl e) \<Rightarrow> Toss (Inl Events) ;; emit_one (Inl Last) marker e | _ \<Rightarrow> Skip)))
    s (walk f gap) (s(Inl Events := sym RefEnd # rest, Inl Last := fresh_flag marker (walk_end f gap)))"
  using events flag
proof (induction gap arbitrary: s f)
  case Nil
  have upd: "s(Inl Events := sym RefEnd # rest, Inl Last := fresh_flag marker f) = s"
    apply (rule ext) using Nil.prems by auto
  show ?case using Nil.prems upd
    by (simp only: walk.simps walk_end.simps) (rule runs.stop, simp add: peek_def)
next
  case (Cons e gap)
  let ?t = "s(Inl Events := map ev gap @ sym RefEnd # rest, Inl Last := fresh_flag marker (event_fresh f e))"
  have top: "peek s (Inl Events) = Some (ev e)" using Cons.prems by (simp add: peek_def)
  have direct: "runs n (Toss (Inl Events) ;; emit_one (Inl Last) marker e) s (event_bytes f e) ?t"
    by (rule direct_output_runs[OF bound]) (use Cons.prems in simp_all)
  have body: "runs n (Inspect (\<lambda>v. case v (Inl Events) of Some (Inl e) \<Rightarrow> Toss (Inl Events) ;; emit_one (Inl Last) marker e | _ \<Rightarrow> Skip)) s (event_bytes f e) ?t"
    apply (rule runs.inspect) using direct top by simp
  have tail: "runs n (Loop (Consume (Inl Events)) (\<lambda>v. case v (Inl Events) of Some (Inl x) \<Rightarrow> True | _ \<Rightarrow> False)
    (Inspect (\<lambda>v. case v (Inl Events) of Some (Inl e) \<Rightarrow> Toss (Inl Events) ;; emit_one (Inl Last) marker e | _ \<Rightarrow> Skip)))
    ?t (walk (event_fresh f e) gap)
    (?t(Inl Events := sym RefEnd # rest, Inl Last := fresh_flag marker (walk_end (event_fresh f e) gap)))"
    by (rule Cons.IH) simp_all
  have upd: "?t(Inl Events := sym RefEnd # rest, Inl Last := fresh_flag marker (walk_end (event_fresh f e) gap)) =
    s(Inl Events := sym RefEnd # rest, Inl Last := fresh_flag marker (walk_end (event_fresh f e) gap))"
    by (rule ext) auto
  have guard: "(case peek s (Inl Events) of Some (Inl x) \<Rightarrow> True | _ \<Rightarrow> False)"
    using top by simp
  have dec: "(\<lambda>v. case v (Inl Events) of Some (Inl x) \<Rightarrow> True | _ \<Rightarrow> False) (peek ?t) \<Longrightarrow>
      decreases (Consume (Inl Events)) s ?t"
    using Cons.prems by simp
  have step: "runs n (Loop (Consume (Inl Events)) (\<lambda>v. case v (Inl Events) of Some (Inl x) \<Rightarrow> True | _ \<Rightarrow> False)
    (Inspect (\<lambda>v. case v (Inl Events) of Some (Inl e) \<Rightarrow> Toss (Inl Events) ;; emit_one (Inl Last) marker e | _ \<Rightarrow> Skip)))
    s (event_bytes f e @ walk (event_fresh f e) gap)
    (?t(Inl Events := sym RefEnd # rest, Inl Last := fresh_flag marker (walk_end (event_fresh f e) gap)))"
    by (rule runs.more[OF guard body tail]) (use dec in simp)
  show ?case using step upd by (simp only: walk.simps walk_end.simps)
qed

lemma gap_output_runs:
  fixes s :: "('i channel, 'a symbol) store"
  assumes bound: "0 < n" and events: "s (Inl Events) = map ev gap @ sym RefEnd # rest"
    and flag: "s (Inl Last) = fresh_flag marker f"
  shows "runs n gap_output s (walk f gap)
    (s(Inl Events := rest, Inl Last := fresh_flag marker (walk_end f gap)))"
proof -
  let ?t = "s(Inl Events := sym RefEnd # rest, Inl Last := fresh_flag marker (walk_end f gap))"
  have loop: "runs n (Loop (Consume (Inl Events)) (\<lambda>v. case v (Inl Events) of Some (Inl x) \<Rightarrow> True | _ \<Rightarrow> False)
    (Inspect (\<lambda>v. case v (Inl Events) of Some (Inl e) \<Rightarrow> Toss (Inl Events) ;; emit_one (Inl Last) marker e | _ \<Rightarrow> Skip)))
    s (walk f gap) ?t"
    by (rule gap_loop_runs[OF bound events flag])
  have pop: "runs n (Toss (Inl Events)) ?t [] (?t(Inl Events := rest))"
    by (rule runs.toss) simp
  have upd: "?t(Inl Events := rest) = s(Inl Events := rest, Inl Last := fresh_flag marker (walk_end f gap))"
    by (rule ext) auto
  show ?thesis using runs_seq_end[OF loop pop] upd unfolding gap_output_def by simp
qed
end
