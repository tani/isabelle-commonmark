theory Lex_Runs
  imports Lex_Bank
begin

interpretation lx_delim: delim_codec LChar lchar LRes lres LDesc ldesc
  by standard simp_all

definition lx_run_finish :: "lx_letter \<Rightarrow> lx_phrase" where
  "lx_run_finish c = (Predict (\<lambda>v. case v LB of None \<Rightarrow> Silent | Some d \<Rightarrow>
      Discard LB ;; Store LOut (LPiece (RunHead (ldesc d)))) ;;
    route LA LOut (\<lambda>_. [LPiece RunUnit]) ;;
    clear_stack LPrev ;; Store LPrev c)"

definition lx_runs :: lx_phrase where
  "lx_runs = Predict (\<lambda>v. case v LSrc of None \<Rightarrow> Silent | Some c \<Rightarrow>
    lx_delim.delim_run LSrc LA LB LPrev ;; lx_run_finish c)"

fun lx_blank_ink :: "scalar \<Rightarrow> space_result \<Rightarrow> ink list" where
  "lx_blank_ink c Space_End = []"
| "lx_blank_ink c Space_Literal = [literal c]"
| "lx_blank_ink c Space_Soft = [Dual (Verbatim (scalar_of 10)) (Verbatim (scalar_of 32))]"
| "lx_blank_ink c Space_Hard = [Normal (Mark BreakTag), Dual (Verbatim (scalar_of 10)) (Verbatim (scalar_of 32))]"

definition lx_blanks :: lx_phrase where
  "lx_blanks = Predict (\<lambda>v. case v LSrc of None \<Rightarrow> Silent | Some c \<Rightarrow>
    lex_space LSrc LA LB lchar LSpace ;;
    Predict (\<lambda>v. case v LB of None \<Rightarrow> Silent | Some a \<Rightarrow>
      Discard LB ;; clear_stack LPrev ;;
      Store LPrev (LChar (lex_space_prev (lchar c) (lspace a))) ;;
      pushes LOut (map (LPiece \<circ> DoneCell) (lx_blank_ink (lchar c) (lspace a)))))"

end
