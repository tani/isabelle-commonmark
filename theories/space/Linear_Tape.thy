theory Linear_Tape
imports LBATG.Tape_Core Scalars
begin

section \<open>The normalization production is a finite-state instance\<close>

text \<open>Remember the state needed to normalize line endings across adjacent cells.\<close>
datatype normState = Fresh | AfterCR | Finished

text \<open>Represent the source and boundary symbols of the normalization tape.\<close>
datatype normCell = ScalarCell nat | EndCell

text \<open>Implement one normalization instruction on the scanned symbol.\<close>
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

text \<open>Keep a decoded scalar within the Unicode range used by the tape. Used in
  normStepL_alphabet.\<close>
lemma scalar_range: "scalar c \<le> 1114111"
 by (auto simp: scalar_def)

text \<open>Lay out the original characters for the normalization run.\<close>
definition normStart where
 "normStart xs = Conf Fresh [] (map ScalarCell xs @ [EndCell]) []"

end
