theory Counter_Programs imports Search_Evaluator RTG_Stacks.Lanes begin

section \<open>Finite counter tables with a designated set of reporting states\<close>

datatype ('q,'i) opC = IncC 'i 'q | TestC 'i 'q 'q | GoC 'q
type_synonym ('q,'i) counter = "'q \<Rightarrow> ('q,'i) opC"
type_synonym ('q,'i) cfgC = "'q \<times> ('i \<Rightarrow> nat)"
type_synonym ('q,'i,'k,'o) bodyC = "('q,'i option,unit,'k,'o) command_phrase"
type_synonym ('q,'i,'k,'o) grammarC =
 "(unit, 'i option option + 'k, unit+'q, unit,'o) grammar"

fun tickC :: "('q,'i) opC \<Rightarrow> ('i \<Rightarrow> nat) \<Rightarrow> ('q,'i) cfgC" where
 "tickC (GoC q) r = (q,r)"
| "tickC (IncC i q) r = (q,r(i:=Suc (r i)))"
| "tickC (TestC i z q) r = (if r i=0 then (z,r) else (q,r(i:=r i-1)))"

primrec stateC :: "('q,'i) counter \<Rightarrow> 'q \<Rightarrow> nat \<Rightarrow> ('q,'i) cfgC" where
 "stateC P q 0 = (q,\<lambda>_. 0)"
| "stateC P q (Suc t) = tickC (P (fst (stateC P q t))) (snd (stateC P q t))"

lemma growthC: "snd (stateC P q t) i \<le> t"
proof (induction t)
  case 0 show ?case by simp
next
  case (Suc t)
  show ?case using Suc.IH by (cases "P (fst (stateC P q t))"; auto split: if_splits)
qed

definition cellsC where "cellsC xs r = case_option xs (\<lambda>i. replicate (r i) ())"
definition workC where
 "workC P q xs t = repr (fst (stateC P q t)) (cellsC xs (snd (stateC P q t)))"

fun lowerC :: "('q,'i) opC \<Rightarrow> ('i option,unit) tops \<Rightarrow> ('q,'i option,unit,'o) action" where
 "lowerC (IncC i q) v = Push q (Some i) ()"
| "lowerC (TestC i z q) v = (if v (Some i)=None then Jump z else Pop q (Some i))"
| "lowerC (GoC q) v = Jump q"

definition tableC where "tableC P q = lowerC (P q)"
lemma updC:
 "(cellsC xs r)(Some i:=replicate m ()) = cellsC xs (r(i:=m))"
  by (rule ext, case_tac x, auto simp: cellsC_def)

lemma tick_run:
 assumes room: "\<And>i. r i < B" and pos: "0<B"
 shows "derives B (instruction (lowerC a (peek (cellsC xs r))))
    (attach (repr q (cellsC xs r)) C) []
    (attach (repr (fst (tickC a r)) (cellsC xs (snd (tickC a r)))) C)"
proof (cases a)
  case (GoC y)
  then show ?thesis by (simp add: ctrl_change[OF pos])
next
  case (IncC i y)
  have b: "length (cellsC xs r (Some i)) < B" by (simp add: cellsC_def room)
  have eq: "(cellsC xs r)(Some i:=()#cellsC xs r (Some i)) = cellsC xs (r(i:=Suc (r i)))"
    using updC[of xs r i "Suc (r i)"] by (simp add: cellsC_def)
  show ?thesis unfolding IncC by (simp only: lowerC.simps tickC.simps fst_conv snd_conv)
    (use instr_push[where s="cellsC xs r" and i="Some i", OF b, where q=q and r=y and a="()" and C=C] in \<open>simp only: eq\<close>)
next
  case (TestC i z y)
  show ?thesis
  proof (cases "r i")
    case 0
    have e: "peek (cellsC xs r) (Some i)=None" by (simp add: peek_def cellsC_def 0)
    show ?thesis by (simp add: TestC e 0 ctrl_change[OF pos])
  next
    case (Suc n)
    have h: "cellsC xs r (Some i) = ()#replicate n ()" by (simp add: cellsC_def Suc)
    have e: "peek (cellsC xs r) (Some i)=Some ()" by (simp add: peek_def h)
    show ?thesis using instr_pop[where s="cellsC xs r" and i="Some i", OF pos h, where q=q and r=y and C=C]
      by (simp add: TestC e Suc updC)
  qed
qed

lemma work_run:
 assumes b: "t<B"
 shows "derives B (emulator (tableC P)) (attach (workC P q xs t) C) ([]::'o list)
         (attach (workC P q xs (Suc t)) C)"
  unfolding workC_def by (rule emulate, unfold tableC_def stateC.simps,
    rule tick_run, use growthC[of P q t] b in \<open>meson le_less_trans\<close>, use b in simp)

end
