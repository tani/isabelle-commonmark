theory Tape imports RTG_Stacks.Lanes begin

text \<open>The head tuple h holds the current symbols. Position (i,True) contains
the visited cells strictly to the right of head i in nearest-first order,
(i,False) those to the left. Outside the visited interval every cell is blank.
A local instruction overwrites and moves one head, writes in place, changes
control, or appends one output symbol. No bound is inspected by the table.\<close>

datatype ('q,'i,'a,'o) local_op =
  HaltT | GoT 'q | OutT 'q 'o | WriteT 'q 'i 'a | MoveT 'q 'i bool 'a

type_synonym ('q,'i,'a,'o) mt = "'q \<Rightarrow> ('i \<Rightarrow> 'a) \<Rightarrow> ('q,'i,'a,'o) local_op"

definition side where
 "side s i d a = s((i,\<not>d) := a # s (i,\<not>d), (i,d) := tl (s (i,d)))"
definition getcell where
 "getcell z xs = (case xs of [] \<Rightarrow> z | x#_ \<Rightarrow> x)"
definition room where
 "room B s i = (length (s (i,True)) + length (s (i,False)) \<le> B)"

inductive tape_run :: "nat \<Rightarrow> nat \<Rightarrow> 'a \<Rightarrow> ('q,'i,'a,'o) mt \<Rightarrow> 'q \<Rightarrow> ('i \<Rightarrow> 'a)
   \<Rightarrow> ('i \<times> bool,'a) store \<Rightarrow> 'o list \<Rightarrow> bool" for B
where
 ht: "p q h = HaltT \<Longrightarrow> tape_run B t z p q h s []"
| gt: "p q h = GoT r \<Longrightarrow> tape_run B t z p r h s ys \<Longrightarrow> tape_run B (Suc t) z p q h s ys"
| ot: "p q h = OutT r c \<Longrightarrow> tape_run B t z p r h s ys \<Longrightarrow> tape_run B (Suc t) z p q h s (c#ys)"
| wt: "p q h = WriteT r i a \<Longrightarrow> tape_run B t z p r (h(i:=a)) s ys \<Longrightarrow> tape_run B (Suc t) z p q h s ys"
| mt: "p q h = MoveT r i d a \<Longrightarrow> room B (side s i d a) i \<Longrightarrow>
      tape_run B t z p r (h(i:=getcell z (s (i,d)))) (side s i d a) ys \<Longrightarrow>
      tape_run B (Suc t) z p q h s ys"

definition micro :: "'a \<Rightarrow> ('q,'i,'a,'o) mt \<Rightarrow>
    (('q \<times> ('i \<Rightarrow> 'a)) \<times> ('i \<times> bool) option, 'i \<times> bool,'a,'o) program" where
 "micro z p = (\<lambda>((q,h),stage) v. case stage of
    Some (i,d) \<Rightarrow> (case v (i,d) of None \<Rightarrow> Jump ((q,h(i:=z)),None)
                       | Some x \<Rightarrow> Pop ((q,h(i:=x)),None) (i,d))
  | None \<Rightarrow> (case p q h of HaltT \<Rightarrow> Finish | GoT r \<Rightarrow> Jump ((r,h),None)
         | OutT r c \<Rightarrow> Emit ((r,h),None) c | WriteT r i a \<Rightarrow> Jump ((r,h(i:=a)),None)
         | MoveT r i d a \<Rightarrow> Push ((r,h),Some (i,d)) (i,\<not>d) a))"

lemma tape_to_stack:
 "tape_run B t z p q h s ys \<Longrightarrow> budget B (2*t) (micro z p) ((q,h),None) s ys"
proof (induction rule: tape_run.induct)
  case ht show ?case by (rule budget.finish) (simp add: micro_def ht.hyps)
next
  case gt show ?case by (simp only: mult_Suc_right add_2_eq_Suc, rule budget.jump[OF _ budget_ge[OF gt.IH]]) (simp_all add: micro_def gt.hyps)
next
  case ot show ?case by (simp only: mult_Suc_right add_2_eq_Suc, rule budget.emit[OF _ budget_ge[OF ot.IH]]) (simp_all add: micro_def ot.hyps)
next
  case wt show ?case by (simp only: mult_Suc_right add_2_eq_Suc, rule budget.jump[OF _ budget_ge[OF wt.IH]]) (simp_all add: micro_def wt.hyps fun_eq_iff)
next
  case (mt p q h r i d a s t z ys)
  let ?u = "s((i,\<not>d):= a # s (i,\<not>d))"
  have bound: "length (s (i,\<not>d)) < B" using mt.hyps(2) by (cases d; simp add: room_def side_def; arith)
  show ?case
    apply (simp only: mult_Suc_right add_2_eq_Suc)
    apply (rule budget.push[where r="((r,h),Some (i,d))" and a=a and i="(i,\<not>d)"])
      apply (simp add: micro_def mt.hyps)
     apply (rule bound)
  proof (cases "s (i,d)")
    case Nil
    have e: "side s i d a = ?u" by (rule ext; simp add: side_def Nil; auto)
    show "budget B (Suc (2*t)) (micro z p) ((r,h),Some (i,d)) ?u ys" by (rule budget.jump[where r="((r,h(i:=z)),None)"])
      (simp add: micro_def fun_eq_iff peek_def Nil, use mt.IH in \<open>simp add: e Nil getcell_def fun_upd_def\<close>)
  next
    case (Cons x xs)
    show "budget B (Suc (2*t)) (micro z p) ((r,h),Some (i,d)) ?u ys" by (rule budget.pop[where r="((r,h(i:=x)),None)" and i="(i,d)" and a=x and xs=xs])
      (simp add: micro_def fun_eq_iff peek_def Cons, simp add: Cons, use mt.IH in \<open>simp add: side_def Cons getcell_def fun_upd_def\<close>)
  qed
qed
end
