theory Table_Simulation imports Stack_Table_Encoding Budgeted_Stack_Machine Nested_Clocks begin

definition change :: "'q \<Rightarrow> ('q,'i,'a,'k,'o) command_phrase" where
  "change q = (Discard (Inl None) ;; Store (Inl None) (Inr q))"

fun instruction :: "('q,'i,'a,'o) action \<Rightarrow> ('q,'i,'a,'k,'o) command_phrase" where
  "instruction Finish = Silent"
| "instruction (Jump q) = change q"
| "instruction (Push q i a) = (change q ;; Store (Inl (Some i)) (Inl a))"
| "instruction (Pop q i) = (change q ;; Discard (Inl (Some i)))"
| "instruction (Emit q c) = (change q ;; Yield c)"

definition emulator :: "('q,'i,'a,'o) program \<Rightarrow> ('q,'i,'a,'k,'o) command_phrase" where
  "emulator p = Predict (\<lambda>v. instruction
      (p (projr (the (v (Inl None)))) (\<lambda>i. map_option projl (v (Inl (Some i))))))"

lemma emulator_depth: "phrase_nesting (emulator p) = 0"
proof -
  have h: "phrase_nesting (instruction a) = 0" for a
    by (cases a; simp add: change_def)
  show ?thesis unfolding emulator_def by (simp add: h)
qed

lemma read_heads:
  "(\<lambda>i. map_option projl (peek (attach (repr q s) C) (Inl (Some i)))) = peek s"
  by (auto simp: fun_eq_iff peek_def attach_def repr_def split: list.splits)

lemma emulate:
  "derives B (instruction (p q (peek s))) (attach (repr q s) C) w T \<Longrightarrow>
   derives B (emulator p) (attach (repr q s) C) w T"
proof -
  have q: "projr (the (peek (attach (repr q s) C) (Inl None))) = q"
    by (simp add: peek_def attach_def repr_def)
  show "derives B (instruction (p q (peek s))) (attach (repr q s) C) w T \<Longrightarrow>
   derives B (emulator p) (attach (repr q s) C) w T"
    by (unfold emulator_def, rule derives.inspect, simp only: read_heads q)
qed

lemma ctrl_change:
  assumes "0 < B"
  shows "derives B (change r) (attach (repr q s) C) [] (attach (repr r s) C)"
proof -
  let ?S = "attach (repr q s) C"
  let ?i = "Inl None"
  have pop: "derives B (Discard ?i) ?S [] (?S(?i:=[]))"
    by (rule derives.toss[where a="Inr q"]) (simp add: attach_def repr_def)
  have push: "derives B (Store ?i (Inr r)) (?S(?i:=[])) [] (?S(?i:=[Inr r]))"
    using derives.put[where s="?S(?i:=[])" and i="?i" and a="Inr r" and n=B] assms by simp
  have h: "?S(?i:=[Inr r]) = attach (repr r s) C"
    by (rule ext, case_tac x, auto simp: attach_def repr_def split: option.splits)
  show ?thesis unfolding change_def using derives_seq0[OF pop push] by (simp only: h)
qed

lemma update_work:
  "(attach (repr q s) C)(Inl (Some i):=map Inl xs) = attach (repr q (s(i:=xs))) C"
  by (rule ext, case_tac x, auto simp: attach_def repr_def split: option.splits)

lemma instr_push:
  assumes "length (s i) < B"
  shows "derives B (instruction (Push r i a)) (attach (repr q s) C) []
    (attach (repr r (s(i:=a#s i))) C)"
proof -
  let ?S = "attach (repr r s) C"
  let ?i = "Inl (Some i)"
  have rd: "?S ?i = map Inl (s i)" by (simp add: attach_def repr_def)
  have push: "derives B (Store ?i (Inl a)) ?S [] (?S(?i:=map Inl (a#s i)))"
    using derives.put[where s="?S" and i="?i" and a="Inl a" and n=B] assms by (simp add: rd)
  show ?thesis by (simp only: instruction.simps, rule derives_seq0[OF ctrl_change _], use assms in arith,
      rule push[unfolded update_work])
qed

lemma instr_pop:
  assumes "0<B" "s i=a#xs"
  shows "derives B (instruction (Pop r i)) (attach (repr q s) C) []
    (attach (repr r (s(i:=xs))) C)"
proof -
  let ?S = "attach (repr r s) C"
  let ?i = "Inl (Some i)"
  have pop: "derives B (Discard ?i) ?S [] (?S(?i:=map Inl xs))"
    by (rule derives.toss[where a="Inl a"]) (simp add: attach_def repr_def assms)
  show ?thesis by (simp only: instruction.simps, rule derives_seq0[OF ctrl_change[OF assms(1)] pop[unfolded update_work]])
qed

definition march :: "nat \<Rightarrow> nat \<Rightarrow> ('q,'i,'a,'k,'o) command_phrase \<Rightarrow> ('q,'i,'a) work_store \<Rightarrow> 'o list \<Rightarrow> bool" where
 "march B n p s ys \<longleftrightarrow> (\<exists>W Y. W 0=s \<and> Y 0=[] \<and> Y n=ys \<and>
   (\<forall>t<n. \<forall>C. \<exists>u. derives B p (attach (W t) C) u (attach (W (Suc t)) C) \<and> Y (Suc t)=Y t @ u))"

lemma march_prepend:
  assumes first: "\<And>C. derives B p (attach s C) u (attach r C)"
    and rest: "march B n p r ys"
  shows "march B (Suc n) p s (u@ys)"
proof -
  obtain W Y where h: "W 0=r" "Y 0=[]" "Y n=ys"
    "\<forall>t<n. \<forall>C. \<exists>u. derives B p (attach (W t) C) u (attach (W (Suc t)) C) \<and> Y (Suc t)=Y t @ u"
    using rest unfolding march_def by blast
  let ?W = "case_nat s W"
  let ?Y = "case_nat [] (\<lambda>t. u@Y t)"
  show ?thesis unfolding march_def
  proof (intro exI[of _ ?W] exI[of _ ?Y] conjI allI impI)
    fix t C assume t: "t<Suc n"
    show "\<exists>v. derives B p (attach (?W t) C) v (attach (?W (Suc t)) C) \<and> ?Y (Suc t)=?Y t @ v"
    proof (cases t)
      case 0 then show ?thesis by (simp add: h first)
    next
      case (Suc i)
      then show ?thesis using h(4)[rule_format, of i C] t by auto
    qed
  qed (simp_all add: h)
qed

lemma budget_march:
  fixes p :: "('q,'i,'a,'o) program"
  assumes "budget B n p q s ys" "0<B"
  shows "march B n (emulator p :: ('q,'i,'a,'k,'o) command_phrase) (repr q s) ys"
  using assms(1)
proof (induction rule: budget.induct)
  case (finish p q s n)
  have no: "derives B (emulator p) (attach (repr q s) C) [] (attach (repr q s) C)" for C
    by (rule emulate) (simp add: finish.hyps derives.skip)
  show ?case unfolding march_def
    by (intro exI[of _ "\<lambda>_. repr q s"] exI[of _ "\<lambda>_. []"]) (simp add: no)
next
  case jump show ?case by (rule march_prepend[where u="[]", OF _ jump.IH, unfolded append_Nil],
      rule emulate) (simp add: jump.hyps(1) ctrl_change[OF assms(2)])
next
  case push show ?case by (rule march_prepend[where u="[]", OF _ push.IH, unfolded append_Nil],
      rule emulate) (subst push.hyps(1), rule instr_push, rule push.hyps(2))
next
  case pop show ?case by (rule march_prepend[where u="[]", OF _ pop.IH, unfolded append_Nil],
      rule emulate) (subst pop.hyps(1), rule instr_pop, rule assms(2), rule pop.hyps(2))
next
  case (emit p q s r c n ys)
  show ?case by (rule march_prepend[where u="[c]", OF _ emit.IH, simplified],
      rule emulate) (simp add: emit.hyps(1) derives_seq0[OF ctrl_change[OF assms(2)] derives.send])
qed

theorem clocked_table:
  fixes p :: "('q,'i,'a,'o) program" and C :: "'k \<Rightarrow> nat"
  assumes timed: "budget B (N^length l*c) p q s ys"
    and room: "0<B" "N \<le> B" "fresh_pairs l" "ready N C l"
  shows "phrase_nesting (nest (Inl undefined) l (copies c (emulator p))) = length l"
    "\<exists>T. derives B (nest (Inl undefined) l (copies c (emulator p))) (attach (repr q s) C) ys (attach T C)"
proof -
  let ?M = "N^length l*c"
  let ?step = "emulator p"
  show "phrase_nesting (nest (Inl undefined) l (copies c (emulator p))) = length l"
    by (simp add: nest_depth copies_depth[OF emulator_depth])
  obtain W Y where h: "W 0=repr q s" "Y 0=[]" "Y ?M=ys"
    "\<forall>t < ?M. \<forall>D. \<exists>u. derives B (emulator p :: ('q,'i,'a,'k,'o) command_phrase)
       (attach (W t) D) u (attach (W (Suc t)) D) \<and> Y (Suc t)=Y t @ u"
    using budget_march[OF timed room(1), where 'k='k] unfolding march_def by blast
  interpret tr: clock_trace W Y "Inl undefined" B ?M .
  have run: "derives B (nest (Inl undefined) l (copies c (emulator p)))
       (attach (W 0) C) (Y ?M) (attach (W ?M) C)"
    unfolding attach_def
    by (rule tr.nested_clock(2)[OF _ emulator_depth room(2,3,4) HOL.refl h(2), unfolded tr.augment_def],
       unfold tr.performs_def tr.augment_def, insert h(4), simp add: attach_def)
  show "\<exists>T. derives B (nest (Inl undefined) l (copies c (emulator p))) (attach (repr q s) C) ys (attach T C)"
    by (rule exI[of _ "W ?M"]) (use run in \<open>simp add: h\<close>)
qed

end
