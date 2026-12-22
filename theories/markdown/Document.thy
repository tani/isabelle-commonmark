theory Document
  imports Page_Plan Page_Field Page_Walk
begin

section \<open>Executable specializations of the two static codecs\<close>

code_reserved (SML) before

lemmas [code] = lx_runs_def[unfolded lx_delim.delim_run_def lx_delim.run_loop_def
    lx_delim.bump_def lx_delim.seal_def]
  page_plan_def[unfolded page_codec.make_plan_def page_codec.plan_step_def page_codec.shift_context_def]

section \<open>Interleaving fixed events with resolved inline fields\<close>

definition page_emit :: "event \<Rightarrow> page_phrase" where
  "page_emit e = (Discard PgPlan ;; Store PgOut (pg_put (ev e)))"

fun planned_event :: "page_cell option \<Rightarrow> event option" where
  "planned_event (Some (PgWord (PEvent e))) = Some e"
| "planned_event _ = None"

definition fixed_event :: page_phrase where
  "fixed_event = Predict (\<lambda>v. case planned_event (v PgPlan) of Some e \<Rightarrow> page_emit e | None \<Rightarrow> Silent)"

definition page_step :: page_phrase where
  "page_step = Predict (\<lambda>v. if planned_event (v PgPlan) \<noteq> None then fixed_event else page_field)"

definition page_pass :: page_phrase where
  "page_pass = Repeat (Consume PgPlan) (\<lambda>v. v PgPlan \<noteq> None) page_step"

definition write_document :: page_phrase where
  "write_document = (page_plan ;; page_pass ;; page_walk)"

lemma page_emit_derives:
  assumes cap: "length out < n"
  shows "derives n page_step (page_live (PEvent e # ps) ar out) [] (page_live ps ar (ev e # out))"
proof -
  let ?s = "page_live (PEvent e # ps) ar out"
  let ?t = "page_live ps ar out"
  have pop: "derives n (Discard PgPlan) ?s [] ?t"
  proof -
    have top: "?s PgPlan = PgWord (PEvent e) # map PgWord ps" by simp
    have eq: "?s(PgPlan := map PgWord ps) = ?t" by (rule ext; simp add: page_at_def)
    show ?thesis using derives.toss[where s="?s" and i=PgPlan and n=n, OF top] eq by simp
  qed
  have put: "derives n (Store PgOut (pg_put (ev e))) ?t [] (page_live ps ar (ev e # out))"
  proof -
    have eq: "?t(PgOut := pg_put (ev e) # map pg_put out) = page_live ps ar (ev e # out)" by (rule ext; simp add: page_at_def)
    show ?thesis using derives.put[where s="?t" and i=PgOut and n=n and a="pg_put (ev e)"] eq cap by simp
  qed
  show ?thesis unfolding page_step_def
    by (rule derives.inspect, simp add: peek_def fixed_event_def, rule derives.inspect)
      (use derives_seq0[OF pop put] in \<open>simp add: peek_def page_emit_def\<close>)
qed

lemma page_field_step:
  "derives n page_field (page_live (feed xs @ ps) ar out) [] u \<Longrightarrow>
    derives n page_step (page_live (feed xs @ ps) ar out) [] u"
  unfolding page_step_def by (rule derives.inspect) (simp add: peek_def)

lemma page_more:
  assumes "ps \<noteq> []" "derives n page_step (page_live ps ar out) [] s" "derives n page_pass s [] t"
    and prog: "length (s PgPlan) < length ps"
  shows "derives n page_pass (page_live ps ar out) [] t"
proof -
  have guard: "(\<lambda>v. v PgPlan \<noteq> None) (peek (page_live ps ar out))"
    using assms(1) by (cases ps; simp add: peek_def)
  show ?thesis unfolding page_pass_def
    by (rule derives_more0[OF guard assms(2) assms(3)[unfolded page_pass_def]]) (use prog in simp)
qed

end
