theory Lexeme_Runs
  imports RTG.RTG_Syntax Lexeme_Bank
begin

interpretation lx_delim: delim_codec LChar lchar LRes lres LDesc ldesc
  by standard simp_all

rtg_fragment lx_run_finish :: "lx_letter \<Rightarrow> lx_phrase" where
  "lx_run_finish c" ::=
    (inspect "v"
       (case_top "v LB"
          on "None" (empty)
          on "Some d" (pop "LB" push "LOut" "LPiece (RunHead (ldesc d))")))
    \<open>route LA LOut (\<lambda>_. [LPiece RunUnit])\<close>
    \<open>clear_stack LPrev\<close>
    push "LPrev" "c"
rtg_end

rtg_fragment lx_runs :: lx_phrase where
  "lx_runs" ::=
    inspect "v"
      (case_top "v LSrc"
         on "None" (empty)
         on "Some c"
           (\<open>lx_delim.delim_run LSrc LA LB LPrev\<close>
            \<open>lx_run_finish c\<close>))
rtg_end

fun lx_blank_ink :: "scalar \<Rightarrow> space_result \<Rightarrow> ink list" where
  "lx_blank_ink c Space_End = []"
| "lx_blank_ink c Space_Literal = [literal c]"
| "lx_blank_ink c Space_Soft = [Dual (Verbatim (scalar_of 10)) (Verbatim (scalar_of 32))]"
| "lx_blank_ink c Space_Hard = [Normal (Mark BreakTag), Dual (Verbatim (scalar_of 10)) (Verbatim (scalar_of 32))]"

rtg_fragment lx_blanks :: lx_phrase where
  "lx_blanks" ::=
    inspect "v"
      (case_top "v LSrc"
         on "None" (empty)
         on "Some c"
           (\<open>lex_space LSrc LA LB lchar LSpace\<close>
            inspect "v"
              (case_top "v LB"
                 on "None" (empty)
                 on "Some a"
                   (pop "LB"
                    \<open>clear_stack LPrev\<close>
                    push "LPrev" "LChar (lex_space_prev (lchar c) (lspace a))"
                    \<open>pushes LOut (map (LPiece \<circ> DoneCell) (lx_blank_ink (lchar c) (lspace a)))\<close>))))
rtg_end

end
