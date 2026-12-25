theory Counter_Grammar imports Counter_Programs begin

definition alarms where "alarms P q A n = A (fst (stateC P q (Suc n)))"
definition clocksC where
 "clocksC l N = inc (\<lambda>_.0) (remdups (map fst l)) N"
definition runC :: "('q,'i) counter \<Rightarrow> 'q \<Rightarrow> 'k \<Rightarrow> 'k \<Rightarrow> ('k \<times> 'k) list
      \<Rightarrow> ('q,'i,'k,'o) bodyC" where
 "runC P q a b l = (load_clocks (remdups (map fst ((a,b)#l))) None q ;;
       nest (Inl undefined) [(a,b)] (copies 1 (emulator (tableC P))))"
definition finalC where
 "finalC P q xs l = attach (workC P q xs (length xs + 1)) (clocksC l (length xs+1))"

lemma run_depth: "phrase_nesting (runC P q a b l)=1"
 by (unfold runC_def, simp only: phrase_nesting.simps load_depth nest_depth copies_depth[OF emulator_depth], simp)

lemma runC_correct:
 fixes P :: "('q,'i) counter" and a :: 'k
 assumes fr: "fresh_pairs ((a,b)#l)" and n: "length xs < B"
 shows "derives B (runC P q a b l) (raw (Inl (Some None)) (map Inl xs))
    ([]::'o list) (finalC P q xs ((a,b)#l))"
proof -
  let ?l = "(a,b)#l"
  let ?N = "length xs+1"
  let ?C = "clocksC ?l ?N"
  let ?W = "workC P q xs"
  let ?A = "remdups (map fst ?l)"
  have r: "ready ?N ?C ?l" unfolding clocksC_def by (rule clocks_ready[OF fr])
  have rr: "ready ?N ?C [(a,b)]" using r by (simp add: ready_def)
  have ff: "fresh_pairs [(a,b)]" using fr by simp
  have time: "?N=?N^length [(a,b)] * 1" by simp
  have room: "?N\<le>B" using n by simp
  have st: "?W 0 = repr q (raw None xs)" unfolding workC_def stateC.simps
    by (simp, rule arg_cong[where f="repr q"], rule ext, case_tac x, simp_all add: raw_def cellsC_def)
  interpret tr: clock_trace ?W "\<lambda>_. []::'o list" "Inl undefined" B ?N .
  have step: "tr.performs (emulator (tableC P)) t 1 D D" if t: "t<?N" for t and D :: "'k \<Rightarrow> nat"
    unfolding tr.performs_def tr.augment_def
    using work_run[where P=P and q=q and t=t and C=D and xs=xs and 'o='o, OF less_le_trans[OF t room]]
    by (auto simp: attach_def)
  have post: "derives B (nest (Inl undefined) [(a,b)] (copies 1 (emulator (tableC P))))
     (attach (?W 0) ?C) ([]::'o list) (attach (?W ?N) ?C)"
    unfolding attach_def by (rule tr.nested_clock(2)[OF step emulator_depth room ff rr time, unfolded tr.augment_def]; simp)
  show ?thesis unfolding runC_def finalC_def
    by (rule derives_seq0[OF _ post], unfold st clocksC_def, rule load_run[OF distinct_remdups n])
qed

definition compileC :: "('q,'i) counter \<Rightarrow> 'q \<Rightarrow> 'k \<Rightarrow> 'k \<Rightarrow> ('k \<times> 'k) list \<Rightarrow>
    ('q \<Rightarrow> bool) \<Rightarrow> ('q,'i,'k,'o) bodyC \<Rightarrow> ('q,'i,'k,'o) bodyC \<Rightarrow> ('q,'i,'k,'o) grammarC" where
 "compileC P q a b l A yes no = Grammar 3 (Inl (Some None)) Inl ()
     [((),inline_rhs (runC P q a b l ;; Predict (\<lambda>v. if A (projr (the (v (Inl None)))) then yes else no)))]"

lemma okC: "well_formed (compileC P q a b l A yes no)"
  by (simp add: compileC_def well_formed_def inj_def)
lemma startC: "start_phrase (compileC P q a b l A yes no) =
 (runC P q a b l ;; Predict (\<lambda>v. if A (projr (the (v (Inl None)))) then yes else no))"
  by (simp add: compileC_def Let_def)
lemma initC: "input_attributes (compileC P q a b l A yes no) xs = raw (Inl (Some None)) (map Inl xs)"
  by (auto simp: compileC_def input_attributes_def raw_def fun_eq_iff)
lemma readC:
 "projr (the (peek (finalC P q xs l) (Inl None))) = fst (stateC P q (Suc (length xs)))"
  by (simp add: finalC_def attach_def workC_def repr_def peek_def)
end
