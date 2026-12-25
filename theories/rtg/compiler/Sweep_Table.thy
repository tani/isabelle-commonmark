theory Sweep_Table
  imports Stack_Programs
begin

section \<open>Local implementation of bounded tracks\<close>

datatype ('i,'a) tape_cell = LeftEnd | Column "('i,'a) tops" | RightEnd

datatype ('q,'i,'a) sweep_state = Start 'q | Ready 'q
  | Pushing 'q 'i "'a option" | Seeking 'q 'i | Pulling 'q 'i "'a option"
  | Reset 'q | Accept

definition row :: "('i,'a) store \<Rightarrow> nat \<Rightarrow> ('i,'a) tops" where
  "row s k i = (if k < length (s i) then Some (s i ! k) else None)"

definition cols :: "nat \<Rightarrow> ('i,'a) store \<Rightarrow> ('i,'a) tape_cell list" where
  "cols n s = map (\<lambda>k. Column (row s k)) [0..<n]"

lemma row_zero: "row s 0 = peek s"
proof (rule ext)
  fix i show "row s 0 i = peek s i" by (cases "s i") (simp_all add: row_def peek_def)
qed

lemma cols_length [simp]: "length (cols n s) = n"
  by (simp add: cols_def)

type_synonym ('q,'i,'a,'out) machine_config =
  "(('q,'i,'a) sweep_state, ('i,'a) tape_cell, 'out) configuration"

definition boot :: "nat \<Rightarrow> 'q \<Rightarrow> ('i,'a) store \<Rightarrow> ('q,'i,'a,'out) machine_config" where
  "boot n q s = Conf (Start q) [] (LeftEnd # cols n s @ [RightEnd]) []"

text \<open>Only the first column is consulted for a decision. Each push
  shifts one field right across the columns, checking for overflow at
  the end. Pop shifts the same field left on the return sweep. The
  write-only stream is touched only at an explicit emit instruction.\<close>

fun sweep :: "('q,'i,'a,'out) program \<Rightarrow>
    (('q,'i,'a) sweep_state, ('i,'a) tape_cell, 'out) transition" where
  "sweep p (Start q) LeftEnd = Some (Write (Ready q) LeftEnd MoveRight None)"
| "sweep p (Ready q) (Column v) = (case p q v of
     Finish \<Rightarrow> Some (Write Accept (Column v) Stay None)
   | Jump r \<Rightarrow> Some (Write (Ready r) (Column v) Stay None)
   | Emit r c \<Rightarrow> Some (Write (Ready r) (Column v) Stay (Some c))
   | Push r i x \<Rightarrow> Some (Write (Pushing r i (Some x)) (Column v) Stay None)
   | Pop r i \<Rightarrow> (case v i of None \<Rightarrow> None
       | Some _ \<Rightarrow> Some (Write (Seeking r i) (Column v) Stay None)))"
| "sweep p (Pushing q i a) (Column v) =
    Some (Write (Pushing q i (v i)) (Column (v(i := a))) MoveRight None)"
| "sweep p (Pushing q i None) RightEnd = Some (Write (Reset q) RightEnd MoveLeft None)"
| "sweep p (Reset q) (Column v) = Some (Write (Reset q) (Column v) MoveLeft None)"
| "sweep p (Reset q) LeftEnd = Some (Write (Ready q) LeftEnd MoveRight None)"
| "sweep p (Seeking q i) (Column v) = Some (Write (Seeking q i) (Column v) MoveRight None)"
| "sweep p (Seeking q i) RightEnd = Some (Write (Pulling q i None) RightEnd MoveLeft None)"
| "sweep p (Pulling q i a) (Column v) =
    Some (Write (Pulling q i (v i)) (Column (v(i := a))) MoveLeft None)"
| "sweep p (Pulling q i a) LeftEnd = Some (Write (Ready q) LeftEnd MoveRight None)"
| "sweep p _ _ = None"

end
