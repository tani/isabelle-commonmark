theory Tree_Step
imports Tree_Store CommonMark.Word_Space
begin

section \<open>Representing a transition without its output history\<close>

abbreviation outL where "outL t \<equiv> listL (symbolL (output_cells t))"
definition decisionL where
 "decisionL t u = (case word_step t u of None \<Rightarrow> NilL | Some (w,v) \<Rightarrow> PairL (outL t w) (storeL t v))"

definition eventDomain where
 "eventDomain t u \<equiv> (\<exists>ds es. u=EventStore (encode_refs ds) (pack_events es) \<and> validCM t u)"

definition reachableL where
 "reachableL t u \<equiv> (\<exists>xs w. word_at t (word_start xs) w u)"

lemma reachableL_valid: "reachableL t u \<Longrightarrow> validCM t u"
 unfolding reachableL_def by (blast intro: word_live(1))

lemma reachableL_task:
 "reachableL t u \<Longrightarrow> \<exists>q. canonicalCM t q \<and> u = saveCM q"
proof -
 assume "reachableL t u"
 then obtain xs w where p: "word_at t (word_start xs) w u" unfolding reachableL_def by blast
 obtain q where q: "prefixCM t (startCM xs) w q" "u=saveCM q"
   using word_simulates_prefix[OF p document_linear_run[of t xs] word_start_def] by blast
 show ?thesis using q(2) document_prefix(1)[OF q(1)] by blast
qed

lemma reachableL_event:
 "reachableL t (EventStore d e) \<Longrightarrow> eventDomain t (EventStore d e)"
proof -
 assume r: "reachableL t (EventStore d e)"
 obtain q where q: "EventStore d e = saveCM q" using reachableL_task[OF r] by blast
 show ?thesis using q reachableL_valid[OF r] by (cases q) (auto simp: eventDomain_def)
qed
end
