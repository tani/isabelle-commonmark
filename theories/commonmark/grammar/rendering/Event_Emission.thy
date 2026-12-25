theory Event_Emission
  imports Output_Events
begin

rtg_render fresh_flag :: "'a \<Rightarrow> bool \<Rightarrow> 'a list" where
  "fresh_flag b f" ::= "[]" when "f" | "[b]" otherwise
rtg_end

rtg_fragment emit_one :: "'i \<Rightarrow> 'a \<Rightarrow> event \<Rightarrow> ('i,'a,scalar) phrase" where
  "emit_one i b e" ::=
    inspect "v" (
      let_top "f" "v i = None" (
        let_top "g" "event_fresh f e" (
          \<open>say (event_bytes f e)\<close>
          (when_top "g" (
             when_top "f" (empty) otherwise_top (pop "i"))
           otherwise_top (
             when_top "f" (push "i" "b") otherwise_top (empty))))))
rtg_end

lemma emit_one_derives:
  assumes "0 < n" "s i = fresh_flag b f"
  shows "derives n (emit_one i b e) s (event_bytes f e)
    (s(i := fresh_flag b (event_fresh f e)))"
proof -
  have flag: "(peek s i = None) = f"
    using assms by (cases f) (simp_all add: fresh_flag_def peek_def)
  have action: "derives n (if event_fresh f e then (if f then Silent else Discard i)
       else (if f then Store i b else Silent)) s []
       (s(i := fresh_flag b (event_fresh f e)))"
    using assms
    apply (cases f; cases "event_fresh f e")
    apply (simp_all add: fresh_flag_def)
       apply (metis fun_upd_triv derives.skip)
      apply (metis list.size(3) derives.put)
     apply (metis derives.toss)
    by (metis fun_upd_triv derives.skip)
  show ?thesis
    unfolding emit_one_def
    apply (rule derives.inspect)
    using derives_seq_end[OF derives_say action] flag
    by (simp add: Let_def)

qed

rtg_fragment emit_prefix :: "'i \<Rightarrow> 'i \<Rightarrow> 'a \<Rightarrow> ('a \<Rightarrow> event) \<Rightarrow> (event \<Rightarrow> bool) \<Rightarrow> ('i,'a,scalar) phrase" where
  "emit_prefix i j b decode P" ::=
    while "\<lambda>v. case v i of None \<Rightarrow> False | Some a \<Rightarrow> P (decode a)" decreases "i" (
      inspect "v" (
        case_top "v i"
          on "None" (empty)
          on "Some a" (pop "i" \<open>emit_one j b (decode a)\<close>)))
rtg_end

definition emit_events :: "'i \<Rightarrow> 'i \<Rightarrow> 'a \<Rightarrow> ('a \<Rightarrow> event) \<Rightarrow> ('i,'a,scalar) phrase" where
  "emit_events i j b decode = emit_prefix i j b decode (\<lambda>_. True)"

lemma emit_prefix_derives:
  assumes distinct: "i \<noteq> j" and bound: "0 < n"
    and events: "s i = xs @ rest" and flag: "s j = fresh_flag b f"
    and accepted: "\<forall>a\<in>set xs. P (decode a)"
    and stopped: "rest = [] \<or> \<not> P (decode (hd rest))"
  shows "derives n (emit_prefix i j b decode P) s (walk f (map decode xs))
    (s(i := rest, j := fresh_flag b (walk_end f (map decode xs))))"
  using events flag accepted
proof (induction xs arbitrary: s f)
  case Nil
  then have stop: "\<not> (case peek s i of None \<Rightarrow> False | Some a \<Rightarrow> P (decode a))"
    using stopped by (cases rest) (auto simp: peek_def)
  have upd: "s(i := rest, j := fresh_flag b f) = s"
    apply (rule ext)
    using Nil.prems distinct by auto
  have "derives n (emit_prefix i j b decode P) s [] s"
    unfolding emit_prefix_def apply (rule derives.stop) using stop by simp
  then show ?case using upd by (simp only: list.map walk.simps walk_end.simps)
next
  case (Cons a xs)
  let ?t = "s(i := xs @ rest)"
  let ?u = "?t(j := fresh_flag b (event_fresh f (decode a)))"
  have top: "peek s i = Some a" using Cons.prems by (simp add: peek_def)
  have guard: "(case peek s i of None \<Rightarrow> False | Some a \<Rightarrow> P (decode a))"
    using top Cons.prems by simp
  have pop: "derives n (Discard i) s [] ?t"
    using Cons.prems derives.toss by simp
  have one: "derives n (emit_one j b (decode a)) ?t (event_bytes f (decode a)) ?u"
    apply (rule emit_one_derives[OF bound])
    using Cons.prems distinct by simp
  have body: "derives n (Predict (\<lambda>v. case v i of None \<Rightarrow> Silent
       | Some a \<Rightarrow> Discard i ;; emit_one j b (decode a))) s
       (event_bytes f (decode a)) ?u"
    using derives_seq0[OF pop one] top by (auto intro: derives.inspect)
  have tail: "derives n (emit_prefix i j b decode P) ?u
      (walk (event_fresh f (decode a)) (map decode xs))
      (?u(i := rest, j := fresh_flag b (walk_end (event_fresh f (decode a)) (map decode xs))))"
    apply (rule Cons.IH)
    using Cons.prems distinct by auto
  have dec: "(case peek ?u i of None \<Rightarrow> False | Some a \<Rightarrow> P (decode a)) \<Longrightarrow> decreases (Consume i) s ?u"
    using Cons.prems distinct by simp
  have step: "derives n (emit_prefix i j b decode P) s
      (event_bytes f (decode a) @ walk (event_fresh f (decode a)) (map decode xs))
      (?u(i := rest, j := fresh_flag b (walk_end (event_fresh f (decode a)) (map decode xs))))"
    unfolding emit_prefix_def
    apply (rule derives.more[where t="?u"])
    using guard body tail dec unfolding emit_prefix_def by auto
  have upd: "?u(i := rest, j := fresh_flag b (walk_end (event_fresh f (decode a)) (map decode xs))) =
      s(i := rest, j := fresh_flag b (walk_end (event_fresh f (decode a)) (map decode xs)))"
    apply (rule ext) using distinct by auto
  show ?case using step upd by (simp only: list.map walk.simps walk_end.simps)
qed

lemma emit_events_derives:
  assumes "i \<noteq> j" "0 < n" "s i = xs" "s j = fresh_flag b f"
  shows "derives n (emit_events i j b decode) s (walk f (map decode xs))
    (s(i := [], j := fresh_flag b (walk_end f (map decode xs))))"
  using emit_prefix_derives[of i j n s xs "[]" b f "\<lambda>_. True" decode] assms
  by (simp add: emit_events_def)

end
