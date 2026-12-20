theory Stack_Control
imports Stack_Program
begin

section \<open>Control states as program positions\<close>

text \<open>A control state records the next instruction and its statically
determined continuation. Entering a loop body puts the loop test back on
the continuation. Repeating the loop returns to exactly that same test.
The resulting set of positions is finite even for divergent programs.\<close>

fun controlS :: "progS list controller" where
 "controlS [] ts = None"
| "controlS (SkipS#ks) ts = Some (ks,NopS)"
| "controlS (DoS a#ks) ts = Some (ks,a)"
| "controlS (SeqS p q#ks) ts = Some (p#q#ks,NopS)"
| "controlS (IfS g p q#ks) ts = Some ((if g ts then p else q)#ks,NopS)"
| "controlS (WhileS g p#ks) ts =
     Some ((if g ts then p#WhileS g p#ks else ks),NopS)"

primrec positionsS :: "progS \<Rightarrow> progS list \<Rightarrow> progS list set" where
 "positionsS SkipS ks = {SkipS#ks}"
| "positionsS (DoS a) ks = {DoS a#ks}"
| "positionsS (SeqS p q) ks =
      insert (SeqS p q#ks) (positionsS p (q#ks) \<union> positionsS q ks)"
| "positionsS (IfS g p q) ks =
      insert (IfS g p q#ks) (positionsS p ks \<union> positionsS q ks)"
| "positionsS (WhileS g p) ks =
      insert (WhileS g p#ks) (positionsS p (WhileS g p#ks))"

lemma positionsS_entry [simp]: "p#ks \<in> positionsS p ks"
 by (cases p) simp_all

lemma positionsS_finite: "finite (positionsS p ks)"
 by (induction p arbitrary: ks) simp_all

lemma positionsS_closed:
 "u \<in> positionsS p ks \<Longrightarrow> controlS u ts = Some (v,a) \<Longrightarrow> v\<in>positionsS p ks \<or> v=ks"
 by (induction p arbitrary: ks) (auto split: if_splits, metis positionsS_entry)

definition statesS :: "progS \<Rightarrow> progS list set" where
 "statesS p = insert [] (positionsS p [])"

lemma statesS_start [simp]: "[p] \<in> statesS p"
 by (simp add: statesS_def)

lemma statesS_end [simp]: "[] \<in> statesS p"
 by (simp add: statesS_def)

theorem controlS_finite: "closedS (statesS p) controlS"
 by (auto simp: closedS_def statesS_def positionsS_finite dest: positionsS_closed)

section \<open>Simulation with an arbitrary continuation\<close>

lemma controlS_enter:
 assumes step: "controlS s (topsS m) = Some (p,NopS)"
     and tail: "runS controlS k p m w r n"
 shows "runS controlS k s m w r n"
proof -
 have m: "fitsS k m" using runS_fits[OF tail] by simp
 have tail_run: "runS controlS k p (actS NopS m) w r n" using tail by simp
 show ?thesis using runS.step[OF m step tail_run] by simp
qed

lemma controlS_continuation:
 assumes run: "execS k p m u n" and tail: "runS controlS k ks n v r l"
 shows "runS controlS k (p#ks) m (u@v) r l"
 using run tail
proof (induction arbitrary: ks v rule: execS.induct)
 case skip
 show ?case using controlS_enter[OF _ skip.prems, where s="SkipS#ks"] by simp
next
 case (act m a)
 show ?case by (rule runS.step[OF act.hyps(1) _ act.prems]) simp
next
 case (seq p m u n q w j)
 have rest: "runS controlS k (q#ks) n (w@v) r l" by (rule seq.IH(2)[OF seq.prems])
 show ?case using controlS_enter[OF controlS.simps(4) seq.IH(1)[OF rest]] by simp
next
 case (yes g m p u n q)
 show ?case by (rule controlS_enter[OF _ yes.IH[OF yes.prems]]) (simp add: yes.hyps)
next
 case (no g m q u n p)
 show ?case by (rule controlS_enter[OF _ no.IH[OF no.prems]]) (simp add: no.hyps)
next
 case (stop g m p)
 show ?case using controlS_enter[OF _ stop.prems, where s="WhileS g p#ks"]
   by (simp add: stop.hyps)
next
 case (loop g m p u n w j)
 have rest: "runS controlS k (WhileS g p#ks) n (w@v) r l" by (rule loop.IH(2)[OF loop.prems])
 show ?case using controlS_enter[OF _ loop.IH(1)[OF rest], where s="WhileS g p#ks"]
   by (simp add: loop.hyps)
qed

theorem controlS_correct:
 assumes h: "execS k p m w n"
 shows "runS controlS k [p] m w [] n"
 using controlS_continuation[OF h runS.refl[OF conjunct2[OF execS_fits[OF h]]], where ks="[]"]
 by simp

end
