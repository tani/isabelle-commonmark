theory Tape_Program
  imports CommonMark_Base.Vocabulary CommonMark_Base.Tape_Core
begin

section \<open>Bounded stack-track programs\<close>

text \<open>Each stack occupies one track of a common finite tape. Its first
  symbol is stored in the first interior column. A decision consults
  exactly that column; no length or hidden stack suffix is visible to
  the decision function. The capacity is a proof parameter only.\<close>

type_synonym ('i,'a) store = "'i \<Rightarrow> 'a list"
type_synonym ('i,'a) tops = "'i \<Rightarrow> 'a option"

definition peek :: "('i,'a) store \<Rightarrow> ('i,'a) tops" where
  "peek s i = (case s i of [] \<Rightarrow> None | x # _ \<Rightarrow> Some x)"

definition fits :: "nat \<Rightarrow> ('i,'a) store \<Rightarrow> bool" where
  "fits n s \<longleftrightarrow> (\<forall>i. length (s i) \<le> n)"

datatype ('q,'i,'a) action = Finish | Jump 'q | Push 'q 'i 'a | Pop 'q 'i | Emit 'q scalar

type_synonym ('q,'i,'a) program = "'q \<Rightarrow> ('i,'a) tops \<Rightarrow> ('q,'i,'a) action"

fun map_action :: "('q \<Rightarrow> 'r) \<Rightarrow> ('q,'i,'a) action \<Rightarrow> ('r,'i,'a) action" where
  "map_action f Finish = Finish"
| "map_action f (Jump q) = Jump (f q)"
| "map_action f (Push q i a) = Push (f q) i a"
| "map_action f (Pop q i) = Pop (f q) i"
| "map_action f (Emit q c) = Emit (f q) c"

inductive executes :: "nat \<Rightarrow> ('q,'i,'a) program \<Rightarrow> 'q \<Rightarrow> ('i,'a) store \<Rightarrow> html \<Rightarrow> bool"
  for n p where
  finish: "p q (peek s) = Finish \<Longrightarrow> executes n p q s []"
| jump: "p q (peek s) = Jump q' \<Longrightarrow> executes n p q' s ys \<Longrightarrow> executes n p q s ys"
| push: "p q (peek s) = Push q' i a \<Longrightarrow> length (s i) < n \<Longrightarrow>
         executes n p q' (s(i := a # s i)) ys \<Longrightarrow> executes n p q s ys"
| pop: "p q (peek s) = Pop q' i \<Longrightarrow> s i = a # xs \<Longrightarrow>
        executes n p q' (s(i := xs)) ys \<Longrightarrow> executes n p q s ys"
| emit: "p q (peek s) = Emit q' c \<Longrightarrow> executes n p q' s ys \<Longrightarrow> executes n p q s (c # ys)"

lemma fits_push:
  "fits n s \<Longrightarrow> length (s i) < n \<Longrightarrow> fits n (s(i := a # s i))"
  by (auto simp: fits_def)

lemma fits_pop:
  "fits n s \<Longrightarrow> s i = a # xs \<Longrightarrow> fits n (s(i := xs))"
proof -
  assume fit: "fits n s" and top: "s i = a # xs"
  have "length (s i) \<le> n" using fit unfolding fits_def by blast
  then have "length xs \<le> n" by (simp add: top)
  with fit show ?thesis by (auto simp: fits_def)
qed

end
