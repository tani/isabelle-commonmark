theory Tape_Script
  imports Tape_Compose
begin

section \<open>Structured finite control\<close>

text \<open>The control graph of a structured program consists of suffixes of
  its straight-line sequences and back edges for its loops. Inspection
  branches only on the finite first column. The syntax is a description
  of the table and is never stored on the work tape.\<close>

text \<open>Loop annotations are proof witnesses, not tests performed by the
  machine. On each taken back edge one track shrinks, one grows, or the
  combined length of two tracks shrinks. A last iteration may instead
  clear the guard (for example, when rewinding a failed scan).\<close>

datatype 'i loop_rank = Consume 'i | Accumulate 'i | Consume2 'i 'i

fun decreases :: "'i loop_rank \<Rightarrow> ('i,'a) store \<Rightarrow> ('i,'a) store \<Rightarrow> bool" where
  "decreases (Consume i) s t = (length (t i) < length (s i))"
| "decreases (Accumulate i) s t = (length (s i) < length (t i))"
| "decreases (Consume2 i j) s t = (length (t i) + length (t j) < length (s i) + length (s j))"

datatype ('i,'a) script =
    Skip | Put 'i 'a | Toss 'i | Send scalar
  | Seq "('i,'a) script" "('i,'a) script" (infixr \<open>;;\<close> 60)
  | Inspect "('i,'a) tops \<Rightarrow> ('i,'a) script"
  | Loop "'i loop_rank" "('i,'a) tops \<Rightarrow> bool" "('i,'a) script"

type_synonym ('i,'a) pc = "('i,'a) script list"

fun dispatch :: "(('i,'a) pc,'i,'a) program" where
  "dispatch [] v = Finish"
| "dispatch (Skip # r) v = Jump r"
| "dispatch (Put i a # r) v = Push r i a"
| "dispatch (Toss i # r) v = Pop r i"
| "dispatch (Send c # r) v = Emit r c"
| "dispatch ((a ;; b) # r) v = Jump (a # b # r)"
| "dispatch (Inspect f # r) v = Jump (f v # r)"
| "dispatch (Loop R g a # r) v = Jump (if g v then a # Loop R g a # r else r)"

inductive runs :: "nat \<Rightarrow> ('i,'a) script \<Rightarrow> ('i,'a) store \<Rightarrow> html \<Rightarrow> ('i,'a) store \<Rightarrow> bool"
  for n where
  skip: "runs n Skip s [] s"
| put: "length (s i) < n \<Longrightarrow> runs n (Put i a) s [] (s(i := a # s i))"
| toss: "s i = a # xs \<Longrightarrow> runs n (Toss i) s [] (s(i := xs))"
| send: "runs n (Send c) s [c] s"
| seq: "runs n a s u t \<Longrightarrow> runs n b t v w \<Longrightarrow> runs n (a ;; b) s (u @ v) w"
| inspect: "runs n (f (peek s)) s u t \<Longrightarrow> runs n (Inspect f) s u t"
| stop: "\<not> g (peek s) \<Longrightarrow> runs n (Loop R g a) s [] s"
| more: "g (peek s) \<Longrightarrow> runs n a s u t \<Longrightarrow> runs n (Loop R g a) t v w \<Longrightarrow>
      (g (peek t) \<Longrightarrow> decreases R s t) \<Longrightarrow> runs n (Loop R g a) s (u @ v) w"

lemma runs_seq0:
  "runs n a s [] t \<Longrightarrow> runs n b t ys w \<Longrightarrow> runs n (a ;; b) s ys w"
  using runs.seq[where u="[]"] by simp

lemma runs_seq_end:
  "runs n a s ys t \<Longrightarrow> runs n b t [] w \<Longrightarrow> runs n (a ;; b) s ys w"
  using runs.seq[where v="[]"] by simp

lemma runs_more0:
  "g (peek s) \<Longrightarrow> runs n a s [] t \<Longrightarrow> runs n (Loop R g a) t ys w \<Longrightarrow>
    (g (peek t) \<Longrightarrow> decreases R s t) \<Longrightarrow> runs n (Loop R g a) s ys w"
  by (rule runs.more[where u="[]", unfolded append_Nil])

lemma peek_update [simp]:
  "peek (s(i := xs)) i = (case xs of [] \<Rightarrow> None | x # _ \<Rightarrow> Some x)"
  by (simp add: peek_def)

lemma peek_other: "i \<noteq> j \<Longrightarrow> peek (s(i := xs)) j = peek s j"
  by (simp add: peek_def)

fun say :: "html \<Rightarrow> ('i,'a) script" where
  "say [] = Skip"
| "say (c # cs) = (Send c ;; say cs)"

lemma runs_say: "runs n (say ys) s ys s"
proof (induction ys)
  case Nil show ?case by (simp add: runs.skip)
next
  case (Cons c ys)
  show ?case using runs.seq[OF runs.send[where c=c] Cons.IH] by simp
qed

lemma runs_dispatch:
  assumes run: "runs n a s ys t" and rest: "effects n dispatch r t zs w"
  shows "effects n dispatch (a # r) s (ys @ zs) w"
  using run rest
proof (induction arbitrary: r zs rule: runs.induct)
  case (skip s)
  then show ?case by (simp only: append_Nil) (rule effects.jump[rotated], assumption, simp)
next
  case (put s i a)
  show ?case by (simp only: append_Nil) (rule effects.push[where i=i and a=a and q'=r, OF _ put.hyps put.prems], simp)
next
  case (toss s i a xs)
  show ?case by (simp only: append_Nil) (rule effects.pop[where i=i and a=a and xs=xs and q'=r, OF _ toss.hyps toss.prems], simp)
next
  case (send c s)
  then show ?case by (simp only: append_Cons append_Nil) (rule effects.emit[where q'=r], simp_all)
next
  case (seq a s u t b v w')
  show ?case by (simp only: append_assoc)
    (rule effects.jump[OF _ seq.IH(1)[OF seq.IH(2)[OF seq.prems]]], simp)
next
  case (inspect f s u t)
  show ?case by (rule effects.jump[OF _ inspect.IH[OF inspect.prems]]) simp
next
  case (stop g s R a)
  show ?case by (simp only: append_Nil) (rule effects.jump[OF _ stop.prems], simp add: stop.hyps)
next
  case (more g s a u t R v w')
  show ?case by (simp only: append_assoc)
    (rule effects.jump[OF _ more.IH(1)[OF more.IH(2)[OF more.prems]]], simp add: more.hyps(1))
qed

lemma script_effects: "runs n a s ys t \<Longrightarrow> effects n dispatch [a] s ys t"
  using runs_dispatch[where r="[]" and zs="[]" and w=t and t=t and a=a and n=n and s=s and ys=ys]
    effects.finish[where p=dispatch and q="[]" and s=t and n=n] by simp

end
