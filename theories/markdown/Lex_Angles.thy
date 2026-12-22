theory Lex_Angles
  imports Lex_Bank Autolink
begin

fun lx_email_lane :: "email_lane \<Rightarrow> lx_lane" where
  "lx_email_lane EmSrc = LSrc" | "lx_email_lane EmAux = LA"
| "lx_email_lane EmBody = LB" | "lx_email_lane EmDone = LC"
| "lx_email_lane EmFlag = LD"

definition lx_url_body :: lx_phrase where
  "lx_url_body = Repeat (Consume LA) (\<lambda>v. v LA \<noteq> None)
    (Predict (\<lambda>v. case v LA of None \<Rightarrow> Silent | Some x \<Rightarrow>
      Discard LA ;; Store LB x ;; Store LOut (LPiece (DoneCell (Normal (UrlChar (lchar x)))))))"

definition lx_autolink_finish :: "bool \<Rightarrow> lx_phrase" where
  "lx_autolink_finish uri = clear_stack LPrev ;; Store LPrev (LChar em_gt) ;;
    clear_stack LD ;; drain LB LA ;;
    Store LOut (LPiece (DoneCell (Normal (Mark LinkOpen)))) ;;
    (if uri then Silent else pushes LOut (map (\<lambda>c. LPiece (DoneCell (Normal (UrlChar c)))) (ascii ''mailto:''))) ;;
    lx_url_body ;;
    Store LOut (LPiece (DoneCell (Normal (Mark AttrClose)))) ;;
    Store LOut (LPiece (DoneCell (Normal (Mark TagEnd)))) ;;
    drain LB LA ;;
    route LA LOut (\<lambda>x. [LPiece (DoneCell (literal (lchar x)))]) ;;
    Store LOut (LPiece (DoneCell (Normal (Mark AnchorClose))))"

definition lx_angle_literal :: lx_phrase where
  "lx_angle_literal = clear_stack LPrev ;; Discard LSrc ;; Store LPrev (LChar al_lt) ;;
    Store LOut (LPiece (DoneCell (literal al_lt)))"

definition lx_html_finish :: lx_phrase where
  "lx_html_finish = Predict (\<lambda>v. case v LA of None \<Rightarrow> lx_angle_literal | Some x \<Rightarrow>
    clear_stack LPrev ;; Store LPrev x ;; drain LA LB ;;
    route LB LOut (\<lambda>y. [LPiece (DoneCell (Dual (Verbatim (lchar y)) (Glyph (lchar y))))]))"

definition lx_angles :: lx_phrase where
  "lx_angles = relocate lx_email_lane LChar lchar al_scan ;;
    Predict (\<lambda>v. case v LD of Some x \<Rightarrow> lx_autolink_finish (lchar x = em_yes)
      | None \<Rightarrow> html_token_phrase LSrc LA LB LTag ltag LSpec lspec lchar ;; lx_html_finish)"

end
