theory Offline_Machine
  imports LBT.LBT_Machine RTG_Stacks.Grammar_Stack_Equivalence
begin

section \<open>A conventional off-line multitape transducer\<close>

text \<open>The input tape is read-only and carries the word between two endmarkers.
  Work tapes are two-way infinite and start blank. At most one output symbol
  is appended per step. One step reads the state, the scanned input cell and
  all work heads simultaneously, then writes every work cell, moves every
  head, moves the input head and changes state. Halting is \<open>None\<close>.\<close>

datatype 'x scanned = LeftEnd | Letter 'x | RightEnd

datatype ('q,'i,'a,'o) ostep =
  OStep 'q motion "('i \<Rightarrow> 'a * motion)" "'o option"

type_synonym ('q,'i,'a,'x,'o) offline =
  "'q \<Rightarrow> 'x scanned \<Rightarrow> ('i \<Rightarrow> 'a) \<Rightarrow> ('q,'i,'a,'o) ostep option"

definition odelta :: "motion \<Rightarrow> int" where
  "odelta m = (case m of MoveLeft \<Rightarrow> -1 | Stay \<Rightarrow> 0 | MoveRight \<Rightarrow> 1)"

record ('q,'i,'a,'o) oconfig =
  ost :: 'q
  oip :: nat
  ohd :: "'i \<Rightarrow> int"
  ocell :: "'i \<Rightarrow> int \<Rightarrow> 'a"
  oout :: "'o list"

definition ostart :: "'q \<Rightarrow> 'a \<Rightarrow> ('q,'i,'a,'o) oconfig" where
  "ostart q z = (| ost = q, oip = 0, ohd = (\<lambda>_. 0), ocell = (\<lambda>_ _. z), oout = [] |)"

definition scan :: "'x list \<Rightarrow> nat \<Rightarrow> 'x scanned" where
  "scan xs p = (if p = 0 then LeftEnd
                else if p = Suc (length xs) then RightEnd
                else Letter (xs ! (p - 1)))"

definition step_input :: "nat \<Rightarrow> motion \<Rightarrow> nat \<Rightarrow> nat" where
  "step_input n m p = (case m of
     MoveLeft \<Rightarrow> (if p = 0 then 0 else p - 1)
   | Stay \<Rightarrow> p
   | MoveRight \<Rightarrow> (if p = Suc n then p else p + 1))"

definition ostep :: "'x list \<Rightarrow> ('q,'i,'a,'x,'o) offline \<Rightarrow>
    ('q,'i,'a,'o) oconfig \<Rightarrow> ('q,'i,'a,'o) oconfig option" where
  "ostep xs M C = (case M (ost C) (scan xs (oip C)) (\<lambda>i. ocell C i (ohd C i)) of
     None \<Rightarrow> None
   | Some (OStep q' im wm out) \<Rightarrow>
       Some (| ost = q',
               oip = step_input (length xs) im (oip C),
               ohd = (\<lambda>i. ohd C i + odelta (snd (wm i))),
               ocell = (\<lambda>i k. if k = ohd C i then fst (wm i) else ocell C i k),
               oout = (case out of None \<Rightarrow> oout C | Some c \<Rightarrow> oout C @ [c]) |))"

fun orun :: "'x list \<Rightarrow> ('q,'i,'a,'x,'o) offline \<Rightarrow> nat \<Rightarrow>
    ('q,'i,'a,'o) oconfig \<Rightarrow> ('q,'i,'a,'o) oconfig option" where
  "orun xs M 0 C = Some C"
| "orun xs M (Suc k) C = (case ostep xs M C of None \<Rightarrow> None | Some C' \<Rightarrow> orun xs M k C')"

definition ovisited :: "'x list \<Rightarrow> ('q,'i,'a,'x,'o) offline \<Rightarrow> nat \<Rightarrow>
    ('q,'i,'a,'o) oconfig \<Rightarrow> 'i \<Rightarrow> int set" where
  "ovisited xs M k C i = {ohd Cj i | Cj j. j \<le> k \<and> orun xs M j C = Some Cj}"

definition offline_computes ::
  "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'a \<Rightarrow> ('q,'i,'a,'x,'o) offline \<Rightarrow> 'q \<Rightarrow> ('x list \<Rightarrow> 'o list) \<Rightarrow> bool" where
  "offline_computes S h c z M q0 f \<longleftrightarrow> (\<forall>xs. \<exists>k C.
     orun xs M k (ostart q0 z) = Some C \<and> ostep xs M C = None \<and> oout C = f xs \<and>
     k \<le> c * (length xs + 1) ^ h \<and>
     (\<forall>i. card (ovisited xs M k (ostart q0 z) i) \<le> S * (length xs + 1)))"

subsection \<open>Determinism of the output\<close>

lemma orun_add:
  "orun xs M (i + j) C = (case orun xs M i C of None \<Rightarrow> None | Some C' \<Rightarrow> orun xs M j C')"
proof (induction i arbitrary: C)
  case 0 show ?case by simp
next
  case (Suc i)
  show ?case by (cases "ostep xs M C") (simp_all add: Suc.IH)
qed

lemma orun_halt:
  assumes "ostep xs M C = None" and "0 < j"
  shows "orun xs M j C = None"
  using assms by (cases j) auto


theorem offline_unique:
  assumes r1: "orun xs M k C0 = Some C" and h1: "ostep xs M C = None"
    and r2: "orun xs M k' C0 = Some D" and h2: "ostep xs M D = None"
  shows "oout C = oout D"
proof (cases "k \<le> k'")
  case True
  have "orun xs M (k' - k) C = Some D"
    using r2 r1 True orun_add[of xs M k "k'-k" C0, simplified r1] by (simp add: add.commute)
  then show ?thesis
    by (cases "k' - k") (use h1 h2 in simp_all)
next
  case False
  have "orun xs M (k - k') D = Some C"
    using r1 r2 orun_add[of xs M k' "k-k'" C0, simplified r2] False by simp
  then show ?thesis
    by (cases "k - k'") (use h1 h2 in simp_all)
qed

end
