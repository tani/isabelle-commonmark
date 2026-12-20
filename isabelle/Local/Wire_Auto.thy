theory Wire_Auto
imports Wire_Flat Wire_Split Wire_While Wire_Loop
begin

section \<open>Composing local implementations by the head symbol of an expression\<close>

lemma C_cond_list [wired]: "C A xs \<Longrightarrow> C A (\<lambda>s. [] = xs s)"
 by (drule C_null, simp only: eq_commute[of "[]"])
lemma C_nil_opt [wired]: "C A u \<Longrightarrow> C A (\<lambda>s. None = u s)"
 by (drule C_none, simp only: eq_commute[of None])
lemma C_retry [wired]: "C A x \<Longrightarrow> C A (\<lambda>s. f s ()) \<Longrightarrow> C A (\<lambda>s. retry (x s) (f s))"
 unfolding retry_def by (rule C_case_option, assumption, assumption, rule C_Some, rule C_the)
lemma C_guard [wired]: "C A b \<Longrightarrow> C A (\<lambda>s. guardP (b s))"
 unfolding guardP_def by (rule C_if, assumption, rule C_const, rule C_const)

method_setup wire = \<open>
  Attrib.thms >> (fn more => fn ctxt =>
    let val rs = more @ @{thms C_const C_id C_map} @ Named_Theorems.get ctxt @{named_theorems wired}
        val step = FIRST' [assume_tac ctxt, match_tac ctxt rs]
    in SIMPLE_METHOD' (REPEAT_ALL_NEW (DETERM o step)) end)
\<close>

lemma C_last [wired]: "C A xs \<Longrightarrow> C A (\<lambda>s. last (xs s))"
proof -
 assume h: "C A xs"
 show ?thesis by (rule builds_change[OF C_if[OF C_null[OF h] C_const[where a="last []"]
     C_hd[OF C_rev[OF h]]]]) (simp add: hd_rev)
qed

end
