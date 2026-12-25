theory Shift_Grammar imports Pulse_Grammar begin

text \<open>Copy the original unary input and optionally append one symbol for
each unit of the selected register. This costs two consecutive loops.\<close>

definition drain where
 "drain i = Repeat (Consume i) (\<lambda>v. v i \<noteq> None) (Discard i ;; Yield ())"
lemma drain_run:
 "s i = xs \<Longrightarrow> derives B (drain i) s (replicate (length xs) ()) (s(i:=[]))"
proof (induction xs arbitrary: s)
  case Nil
  have e: "s(i:=[])=s" by (rule ext; use Nil in auto)
  show ?case unfolding drain_def e by (simp only: list.size replicate.simps; rule derives.stop; simp add: peek_def Nil)
next
  case (Cons x xs)
  let ?t = "s(i:=xs)"
  have d: "derives B (Discard i ;; Yield ()) s [()] ?t"
    by (rule derives_seq0[OF derives.toss[where s=s and i=i, OF Cons.prems] derives.send])
  have tail: "derives B (drain i) ?t (replicate (length xs) ()) (s(i:=[]))"
    using Cons.IH[of ?t] by (simp only: fun_upd_same fun_upd_upd)
  have r: "derives B (drain i) s ([()] @ replicate (length xs) ()) (s(i:=[]))"
    unfolding drain_def by (rule derives.more[OF _ d tail[unfolded drain_def]])
       (simp_all add: peek_def Cons.prems)
  show ?case using r by (simp only: list.size append.simps replicate.simps add_Suc_right add_0_right)
qed

definition shiftG :: "('q,'i) counter \<Rightarrow> 'q \<Rightarrow> ('q \<Rightarrow> bool) \<Rightarrow> 'i \<Rightarrow> ('q,'i,bool,unit) grammarC" where
 "shiftG P q A i = compileC P q False True [] A
   (drain (Inl (Some None)) ;; drain (Inl (Some (Some i)))) (drain (Inl (Some None)))"

definition amount where
 "amount P q A i n = (if alarms P q A n then snd (stateC P q (Suc n)) i else 0)"
definition outlen where "outlen G n = length (the (execute G (replicate n ())))"

lemma shift_depth: "grammar_nesting (shiftG P q A i)=1"
 unfolding shiftG_def grammar_nesting_def startC drain_def
 by (simp only: phrase_nesting.simps run_depth branch_depth max.idem if_cancel; simp)

theorem shift_grammar_correct:
 "certified (shiftG P q A i)"
 "outlen (shiftG P q A i) = (\<lambda>n. n + amount P q A i n)"
proof -
  let ?u = "Inl (Some None)"
  let ?v = "Inl (Some (Some i))"
  let ?f = "\<lambda>xs. replicate (length xs + amount P q A i (length xs)) ()"
  have fr: "fresh_pairs [(False,True)]" by simp
  have fin: "\<exists>T. derives (spaceC xs) (if alarms P q A (length xs) then drain ?u ;; drain ?v else drain ?u)
    (finalC P q xs [(False,True)]) (?f xs) T" for xs
  proof -
    let ?s = "finalC P q xs [(False,True)]"
    let ?r = "snd (stateC P q (Suc (length xs))) i"
    have u: "derives (spaceC xs) (drain ?u) ?s (replicate (length xs) ()) (?s(?u:=[]))"
      using drain_run[where B="spaceC xs" and s="?s" and i="?u", OF HOL.refl]
      by (simp add: finalC_def workC_def attach_def repr_def cellsC_def)
    have v: "derives (spaceC xs) (drain ?v) (?s(?u:=[])) (replicate ?r ()) (?s(?u:=[],?v:=[]))"
      using drain_run[where B="spaceC xs" and s="?s(?u:=[])" and i="?v", OF HOL.refl]
      by (simp add: finalC_def workC_def attach_def repr_def cellsC_def)
    show ?thesis using u derives.seq[OF u v] by (cases "alarms P q A (length xs)"; auto simp: amount_def replicate_add)
  qed
  have cert: "certified (shiftG P q A i)" unfolding shiftG_def by (rule finishC(1)[OF fr fin])
  show "certified (shiftG P q A i)" by (rule cert)
  have eq: "execute (shiftG P q A i) xs = Some (?f xs)" for xs
    by (subst execute_correct[OF cert], unfold shiftG_def, rule finishC(2)[OF fr fin])
  show "outlen (shiftG P q A i) = (\<lambda>n. n + amount P q A i n)"
    by (rule ext; simp add: outlen_def eq)
qed

corollary shift_table_reflection_iff:
  assumes trace: "amount P q A i = offset e" and sp: "sparse_shifts (offset e)"
  shows "reflects_unary (outlen (shiftG P q A i)) \<longleftrightarrow> (\<forall>j. finite {n. e n = Some j})"
  unfolding shift_grammar_correct(2) trace by (rule factorial_reflection[OF sp])

corollary shift_table_builds_iff:
  assumes trace: "amount P q A i = offset (signal (F j) (machine F U))"
  shows "builds (machine F U) (outlen (shiftG P q A i)) \<longleftrightarrow> third (F j)"
  unfolding shift_grammar_correct(2) trace by (rule machine_builds_iff)
end
