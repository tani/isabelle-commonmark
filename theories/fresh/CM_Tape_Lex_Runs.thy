theory CM_Tape_Lex_Runs
  imports CM_Tape_Lex_Bank CM_Tape_Inline_Events
begin

interpretation lx_delim: delim_codec LChar lchar LRes lres LDesc ldesc
  by standard simp_all

definition lx_run_finish :: "lx_letter \<Rightarrow> lx_script" where
  "lx_run_finish c = (Inspect (\<lambda>v. case v LB of None \<Rightarrow> Skip | Some d \<Rightarrow>
      Toss LB ;; Put LOut (LPiece (RunHead (ldesc d)))) ;;
    route LA LOut (\<lambda>_. [LPiece RunUnit]) ;;
    clear_stack LPrev ;; Put LPrev c)"

definition lx_runs :: lx_script where
  "lx_runs = Inspect (\<lambda>v. case v LSrc of None \<Rightarrow> Skip | Some c \<Rightarrow>
    lx_delim.delim_run LSrc LA LB LPrev ;; lx_run_finish c)"

fun lx_blank_ink :: "scalar \<Rightarrow> space_result \<Rightarrow> ink list" where
  "lx_blank_ink c Space_End = []"
| "lx_blank_ink c Space_Literal = [literal c]"
| "lx_blank_ink c Space_Soft = [Dual (Verbatim (scalar_of 10)) (Verbatim (scalar_of 32))]"
| "lx_blank_ink c Space_Hard = [Normal (Mark BreakTag), Dual (Verbatim (scalar_of 10)) (Verbatim (scalar_of 32))]"

definition lx_blanks :: lx_script where
  "lx_blanks = Inspect (\<lambda>v. case v LSrc of None \<Rightarrow> Skip | Some c \<Rightarrow>
    lex_space LSrc LA LB lchar LSpace ;;
    Inspect (\<lambda>v. case v LB of None \<Rightarrow> Skip | Some a \<Rightarrow>
      Toss LB ;; clear_stack LPrev ;;
      Put LPrev (LChar (lex_space_prev (lchar c) (lspace a))) ;;
      pushes LOut (map (LPiece \<circ> DoneCell) (lx_blank_ink (lchar c) (lspace a)))))"

end
