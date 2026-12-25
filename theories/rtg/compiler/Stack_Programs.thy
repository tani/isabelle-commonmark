theory Stack_Programs
  imports Stack_Attributes LBT.Transduction
begin

section \<open>Bounded stack-track programs\<close>

text \<open>Each stack occupies one track of a common finite tape. Its first
  symbol is stored in the first interior column. A decision consults
  exactly that column; no length or hidden stack suffix is visible to
  the decision function. The capacity is a proof parameter only.\<close>

datatype ('q,'i,'a,'out) action = Finish | Jump 'q | Push 'q 'i 'a | Pop 'q 'i | Emit 'q 'out

type_synonym ('q,'i,'a,'out) program = "'q \<Rightarrow> ('i,'a) tops \<Rightarrow> ('q,'i,'a,'out) action"

fun map_action :: "('q \<Rightarrow> 'r) \<Rightarrow> ('q,'i,'a,'out) action \<Rightarrow> ('r,'i,'a,'out) action" where
  "map_action f Finish = Finish"
| "map_action f (Jump q) = Jump (f q)"
| "map_action f (Push q i a) = Push (f q) i a"
| "map_action f (Pop q i) = Pop (f q) i"
| "map_action f (Emit q c) = Emit (f q) c"

inductive executes :: "nat \<Rightarrow> ('q,'i,'a,'out) program \<Rightarrow> 'q \<Rightarrow> ('i,'a) store \<Rightarrow> 'out list \<Rightarrow> bool"
  for n p where
  finish: "p q (peek s) = Finish \<Longrightarrow> executes n p q s []"
| jump: "p q (peek s) = Jump q' \<Longrightarrow> executes n p q' s ys \<Longrightarrow> executes n p q s ys"
| push: "p q (peek s) = Push q' i a \<Longrightarrow> length (s i) < n \<Longrightarrow>
         executes n p q' (s(i := a # s i)) ys \<Longrightarrow> executes n p q s ys"
| pop: "p q (peek s) = Pop q' i \<Longrightarrow> s i = a # xs \<Longrightarrow>
        executes n p q' (s(i := xs)) ys \<Longrightarrow> executes n p q s ys"
| emit: "p q (peek s) = Emit q' c \<Longrightarrow> executes n p q' s ys \<Longrightarrow> executes n p q s (c # ys)"

end
