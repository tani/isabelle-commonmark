theory Linear_Tape
imports Scalars
begin

section \<open>Local, finite-alphabet bounded transducers\<close>

text \<open>A transition can inspect only its control state and the scanned cell.
It writes one symbol, moves at most one cell and appends at most one output
symbol. A blocked move has no successor. The tape never grows. The types need
not themselves be finite: the permitted alphabets and control set are finite,
and the local transition table is closed over those sets.\<close>

datatype motion = MoveLeft | Stay | MoveRight
datatype ('q,'a,'b) instruction = Write 'q 'a motion "'b option"
datatype ('q,'a,'b) configuration = Conf 'q "'a list" "'a list" "'b list"

type_synonym ('q,'a,'b) transition = "'q \<Rightarrow> 'a \<Rightarrow> ('q,'a,'b) instruction option"

fun tape_size :: "('q,'a,'b) configuration \<Rightarrow> nat" where
 "tape_size (Conf q l r out) = length l + length r"

fun control :: "('q,'a,'b) configuration \<Rightarrow> 'q" where
 "control (Conf q l r out) = q"
fun result :: "('q,'a,'b) configuration \<Rightarrow> 'b list" where
 "result (Conf q l r out) = rev out"
fun alphabet_ok :: "'q set \<Rightarrow> 'a set \<Rightarrow> 'b set \<Rightarrow> ('q,'a,'b) configuration \<Rightarrow> bool" where
 "alphabet_ok Q A B (Conf q l r out) =
   (q \<in> Q \<and> set l \<subseteq> A \<and> set r \<subseteq> A \<and> set out \<subseteq> B)"

definition finite_control :: "'q set \<Rightarrow> 'a set \<Rightarrow> 'b set \<Rightarrow> ('q,'a,'b) transition \<Rightarrow> bool" where
 "finite_control Q A B d =
    (finite Q \<and> finite A \<and> finite B \<and>
     (\<forall>q\<in>Q. \<forall>a\<in>A. \<forall>p b m outOpt.
       d q a = Some (Write p b m outOpt) \<longrightarrow>
       p\<in>Q \<and> b\<in>A \<and> (case outOpt of None \<Rightarrow> True | Some z \<Rightarrow> z\<in>B)))"

fun stepL :: "('q,'a,'b) transition \<Rightarrow> ('q,'a,'b) configuration \<Rightarrow> ('q,'a,'b) configuration option" where
 "stepL d (Conf q l [] out) = None"
| "stepL d (Conf q l (a#r) out) =
   (case d q a of None \<Rightarrow> None | Some (Write p b m outOpt) \<Rightarrow>
     let ys = (case outOpt of None \<Rightarrow> out | Some z \<Rightarrow> z#out) in
       case m of
         Stay \<Rightarrow> Some (Conf p l (b#r) ys)
       | MoveLeft \<Rightarrow> (case l of [] \<Rightarrow> None | c#cs \<Rightarrow> Some (Conf p cs (c#b#r) ys))
       | MoveRight \<Rightarrow> (if r=[] then None else Some (Conf p (b#l) r ys)))"

text \<open>The local table reaches the right configuration in zero or more steps.\<close>

inductive reachL ::
  "('q,'a,'b) transition \<Rightarrow> ('q,'a,'b) configuration \<Rightarrow> ('q,'a,'b) configuration \<Rightarrow> bool"
  ("_ \<turnstile>\<^sub>T _ \<longrightarrow>\<^sup>* _" [51, 51, 51] 50)
  for d where
  refl:
   "d \<turnstile>\<^sub>T s \<longrightarrow>\<^sup>* s"
| extend:
   "d \<turnstile>\<^sub>T s \<longrightarrow>\<^sup>* u \<Longrightarrow>
    stepL d u = Some v \<Longrightarrow>
    d \<turnstile>\<^sub>T s \<longrightarrow>\<^sup>* v"

lemma stepL_size:
 assumes "stepL d s = Some t"
 shows "tape_size t = tape_size s"
 using assms
proof (cases s)
 case (Conf q l r out)
 then show ?thesis
   using assms by (cases r) (auto simp: Let_def split: list.splits option.splits instruction.splits motion.splits if_splits)
qed

lemma stepL_alphabet:
 assumes h: "finite_control Q A B d" "alphabet_ok Q A B s" "stepL d s = Some t"
 shows "alphabet_ok Q A B t"
proof (cases s)
 case (Conf q l r out)
 then show ?thesis
 proof (cases r)
  case Nil
  with Conf h show ?thesis by simp
 next
  case (Cons a rs)
  obtain p b m outOpt where tr: "d q a = Some (Write p b m outOpt)"
    using h(3) Conf Cons by (cases "d q a") (auto split: instruction.splits)
  have pre: "q\<in>Q" "a\<in>A" "set l \<subseteq> A" "set rs \<subseteq> A" "set out \<subseteq> B"
    using h(2) Conf Cons by auto
  have post: "p\<in>Q \<and> b\<in>A \<and> (case outOpt of None \<Rightarrow> True | Some z \<Rightarrow> z\<in>B)"
    using h(1) pre tr unfolding finite_control_def by blast
  show ?thesis using pre post h(3) tr Conf Cons
    by (cases m; cases l; cases outOpt) (auto simp: Let_def split: if_splits)
 qed
qed

theorem tape_invariant:
 "d \<turnstile>\<^sub>T s \<longrightarrow>\<^sup>* t \<Longrightarrow> tape_size t = tape_size s"
 by (induction rule: reachL.induct) (auto dest: stepL_size)

theorem local_alphabet_invariant:
 "d \<turnstile>\<^sub>T s \<longrightarrow>\<^sup>* t \<Longrightarrow> finite_control Q A B d \<Longrightarrow> alphabet_ok Q A B s \<Longrightarrow> alphabet_ok Q A B t"
 by (induction rule: reachL.induct) (auto intro: stepL_alphabet)

definition finite_table where
 "finite_table Q A d = {(q,a,d q a) |q a. q\<in>Q \<and> a\<in>A}"
lemma local_table_finite:
 "finite_control Q A B d \<Longrightarrow> finite (finite_table Q A d)"
 unfolding finite_control_def finite_table_def
 by (subgoal_tac "{(q,a,d q a) |q a. q\<in>Q \<and> a\<in>A} = (\<lambda>(q,a). (q,a,d q a)) ` (Q \<times> A)") auto

text \<open>In a linear bounded transducer the initial tape has at most a
linear number of cells. This result constrains the work tape, excluding the
append-only output. Finite alphabets give a fixed number of bits per cell.\<close>
section \<open>The normalization production is a finite-state instance\<close>

datatype normState = Fresh | AfterCR | Finished
datatype normCell = ScalarCell nat | EndCell

fun normDelta :: "(normState,normCell,nat) transition" where
 "normDelta Finished a = None"
| "normDelta Fresh EndCell = Some (Write Finished EndCell Stay None)"
| "normDelta AfterCR EndCell = Some (Write Finished EndCell Stay None)"
| "normDelta Fresh (ScalarCell c) =
    Some (Write (if c=13 then AfterCR else Fresh) (ScalarCell c) MoveRight
       (Some (if c=13 then lf else scalar c)))"
| "normDelta AfterCR (ScalarCell c) =
    Some (Write (if c=13 then AfterCR else Fresh) (ScalarCell c) MoveRight
       (if c=lf then None else Some (if c=13 then lf else scalar c)))"

lemma scalar_range: "scalar c \<le> 1114111"
 by (auto simp: scalar_def)

lemma reachL_join:
 assumes h: "d \<turnstile>\<^sub>T s \<longrightarrow>\<^sup>* t" and k: "d \<turnstile>\<^sub>T t \<longrightarrow>\<^sup>* u"
 shows "d \<turnstile>\<^sub>T s \<longrightarrow>\<^sup>* u"
 using k h by (induction rule: reachL.induct) (auto intro: reachL.extend)

definition normStart where
 "normStart xs = Conf Fresh [] (map ScalarCell xs @ [EndCell]) []"

end
