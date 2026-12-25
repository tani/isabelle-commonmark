theory Lexeme_Backticks
  imports RTG.RTG_Syntax Lexeme_Bank Code_Span
begin

fun lx_span_lane :: "span_lane \<Rightarrow> lx_lane" where
  "lx_span_lane SpIn = LSrc" | "lx_span_lane SpOut = LA"
| "lx_span_lane SpRun = LB" | "lx_span_lane SpSave = LC"
| "lx_span_lane SpMark = LD" | "lx_span_lane SpBody = LE"
| "lx_span_lane SpFlag = LF" | "lx_span_lane SpSpare = LG"

fun lx_span_pick :: "lx_lane \<Rightarrow> span_lane option" where
  "lx_span_pick LSrc = Some SpIn" | "lx_span_pick LA = Some SpOut"
| "lx_span_pick LB = Some SpRun" | "lx_span_pick LC = Some SpSave"
| "lx_span_pick LD = Some SpMark" | "lx_span_pick LE = Some SpBody"
| "lx_span_pick LF = Some SpFlag" | "lx_span_pick LG = Some SpSpare"
| "lx_span_pick _ = None"

definition lx_tick_ink :: "lx_letter \<Rightarrow> lx_letter list" where
  "lx_tick_ink x = [LPiece (DoneCell (literal (lchar x)))]"

rtg_fragment lx_ticks :: lx_phrase where
  "lx_ticks" ::=
    \<open>clear_stack LPrev\<close>
    \<open>relocate lx_span_lane LChar lchar (code_span span_tick)\<close>
    (if_top "\<lambda>v. v LF = None"
       (empty)
     else_top
       (push "LOut" "LPiece (DoneCell (Normal (Mark CodeOpen)))"))
    \<open>route LA LOut lx_tick_ink\<close>
    (if_top "\<lambda>v. v LF = None"
       (empty)
     else_top
       (push "LOut" "LPiece (DoneCell (Normal (Mark CodeClose)))"))
    \<open>clear_stack LF\<close>
    push "LPrev" "LChar span_tick"
rtg_end

end
