theory Stack_To_Tape imports Tape_Stack_Representation begin

datatype ('q,'i,'a) stage = StartT 'i 'q | ReadyT 'q | SetT 'q 'i 'a

fun on_tape :: "('q,'i,'a,'o) program \<Rightarrow> (('q,'i,'a) stage,'i,'a option,'o) mt" where
 "on_tape p (StartT i q) h = MoveT (ReadyT q) i True None"
| "on_tape p (SetT q i a) h = WriteT (ReadyT q) i (Some a)"
| "on_tape p (ReadyT q) h = (case p q h of
    Finish \<Rightarrow> HaltT | Jump r \<Rightarrow> GoT (ReadyT r)
  | Emit r c \<Rightarrow> OutT (ReadyT r) c
  | Push r i a \<Rightarrow> MoveT (SetT r i a) i False (h i)
  | Pop r i \<Rightarrow> MoveT (ReadyT r) i True None)"

lemma head_after: "(peek s)(i:=Some a) = peek (s(i:=a#s i))"
  by (rule ext, simp add: peek_def)

lemma extra: "2*Suc m + j = Suc (2*m + Suc j)" by simp
lemma simulate:
 "budget B t p q s ys \<Longrightarrow> stores B s u \<Longrightarrow>
   tape_run (Suc B) (2*t+j) None (on_tape p) (ReadyT q) (peek s) u ys"
proof (induction arbitrary: u j rule: budget.induct)
  case finish show ?case by (rule tape_run.ht) (simp add: finish.hyps)
next
  case jump show ?case
    by (simp only: extra, rule tape_run.gt[OF _ jump.IH[OF jump.prems, where j="Suc j"]])
       (simp add: jump.hyps)
next
  case emit show ?case
    by (simp only: extra, rule tape_run.ot[OF _ emit.IH[OF emit.prems, where j="Suc j"]])
       (simp add: emit.hyps)
next
  case (push p q s r i a t ys)
  note st = left_step[OF push.prems push.hyps(2), of a]
  show ?case
    apply (simp only: mult_Suc_right add_2_eq_Suc add_Suc)
    apply (rule tape_run.mt[where i=i and d=False and r="SetT r i a" and a="peek s i"])
      apply (simp add: push.hyps)
     apply (rule has_room[OF st])
    apply (rule tape_run.wt[where r="ReadyT r" and a="Some a" and i=i])
     apply simp
    apply (simp only: fun_upd_upd head_after)
    by (rule push.IH[OF st])
next
  case (pop p q s r i a xs t ys)
  note st = right_step[OF pop.prems pop.hyps(2)]
  show ?case
    apply (simp only: extra)
    apply (rule tape_run.mt[where i=i and d=True and r="ReadyT r" and a=None])
      apply (simp add: pop.hyps)
     apply (rule has_room[OF st(1)])
    apply (simp only: st(2))
    by (rule pop.IH[OF st(1)])
qed
end
