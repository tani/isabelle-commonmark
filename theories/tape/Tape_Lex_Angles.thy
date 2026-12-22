theory Tape_Lex_Angles
  imports Tape_Lex_Bank Tape_Autolink
begin

fun lx_email_lane :: "email_lane \<Rightarrow> lx_lane" where
  "lx_email_lane EmSrc = LSrc" | "lx_email_lane EmAux = LA"
| "lx_email_lane EmBody = LB" | "lx_email_lane EmDone = LC"
| "lx_email_lane EmFlag = LD"

definition lx_url_body :: lx_script where
  "lx_url_body = Loop (Consume LA) (\<lambda>v. v LA \<noteq> None)
    (Inspect (\<lambda>v. case v LA of None \<Rightarrow> Skip | Some x \<Rightarrow>
      Toss LA ;; Put LB x ;; Put LOut (LPiece (DoneCell (Normal (UrlChar (lchar x)))))))"

definition lx_autolink_finish :: "bool \<Rightarrow> lx_script" where
  "lx_autolink_finish uri = clear_stack LPrev ;; Put LPrev (LChar em_gt) ;;
    clear_stack LD ;; drain LB LA ;;
    Put LOut (LPiece (DoneCell (Normal (Mark LinkOpen)))) ;;
    (if uri then Skip else pushes LOut (map (\<lambda>c. LPiece (DoneCell (Normal (UrlChar c)))) (ascii ''mailto:''))) ;;
    lx_url_body ;;
    Put LOut (LPiece (DoneCell (Normal (Mark AttrClose)))) ;;
    Put LOut (LPiece (DoneCell (Normal (Mark TagEnd)))) ;;
    drain LB LA ;;
    route LA LOut (\<lambda>x. [LPiece (DoneCell (literal (lchar x)))]) ;;
    Put LOut (LPiece (DoneCell (Normal (Mark AnchorClose))))"

definition lx_angle_literal :: lx_script where
  "lx_angle_literal = clear_stack LPrev ;; Toss LSrc ;; Put LPrev (LChar al_lt) ;;
    Put LOut (LPiece (DoneCell (literal al_lt)))"

definition lx_html_finish :: lx_script where
  "lx_html_finish = Inspect (\<lambda>v. case v LA of None \<Rightarrow> lx_angle_literal | Some x \<Rightarrow>
    clear_stack LPrev ;; Put LPrev x ;; drain LA LB ;;
    route LB LOut (\<lambda>y. [LPiece (DoneCell (Dual (Verbatim (lchar y)) (Glyph (lchar y))))]))"

definition lx_angles :: lx_script where
  "lx_angles = relocate lx_email_lane LChar lchar al_scan ;;
    Inspect (\<lambda>v. case v LD of Some x \<Rightarrow> lx_autolink_finish (lchar x = em_yes)
      | None \<Rightarrow> html_token_script LSrc LA LB LTag ltag LSpec lspec lchar ;; lx_html_finish)"

end
