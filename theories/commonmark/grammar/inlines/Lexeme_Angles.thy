theory Lexeme_Angles
  imports RTG.RTG_Syntax Lexeme_Bank Autolink
begin

fun lx_email_lane :: "email_lane \<Rightarrow> lx_lane" where
  "lx_email_lane EmSrc = LSrc" | "lx_email_lane EmAux = LA"
| "lx_email_lane EmBody = LB" | "lx_email_lane EmDone = LC"
| "lx_email_lane EmFlag = LD"

rtg_fragment lx_url_body :: lx_phrase where
  "lx_url_body" ::=
    while "\<lambda>v. v LA \<noteq> None" decreases "LA"
      (inspect "v"
         (case_top "v LA"
            on "None" (empty)
            on "Some x"
              (pop "LA"
               push "LB" "x"
               push "LOut" "LPiece (DoneCell (Normal (UrlChar (lchar x))))")))
rtg_end

rtg_fragment lx_autolink_finish :: "bool \<Rightarrow> lx_phrase" where
  "lx_autolink_finish uri" ::=
    \<open>clear_stack LPrev\<close>
    push "LPrev" "LChar em_gt"
    \<open>clear_stack LD\<close>
    \<open>drain LB LA\<close>
    push "LOut" "LPiece (DoneCell (Normal (Mark LinkOpen)))"
    (when_top "uri"
       (empty)
     otherwise_top
       (\<open>pushes LOut (map (\<lambda>c. LPiece (DoneCell (Normal (UrlChar c)))) (ascii ''mailto:''))\<close>))
    lx_url_body
    push "LOut" "LPiece (DoneCell (Normal (Mark AttrClose)))"
    push "LOut" "LPiece (DoneCell (Normal (Mark TagEnd)))"
    \<open>drain LB LA\<close>
    \<open>route LA LOut (\<lambda>x. [LPiece (DoneCell (literal (lchar x)))])\<close>
    push "LOut" "LPiece (DoneCell (Normal (Mark AnchorClose)))"
rtg_end

rtg_fragment lx_angle_literal :: lx_phrase where
  "lx_angle_literal" ::=
    \<open>clear_stack LPrev\<close>
    pop "LSrc"
    push "LPrev" "LChar al_lt"
    push "LOut" "LPiece (DoneCell (literal al_lt))"
rtg_end

rtg_fragment lx_html_finish :: lx_phrase where
  "lx_html_finish" ::=
    inspect "v"
      (case_top "v LA"
         on "None" (lx_angle_literal)
         on "Some x"
           (\<open>clear_stack LPrev\<close>
            push "LPrev" "x"
            \<open>drain LA LB\<close>
            \<open>route LB LOut (\<lambda>y. [LPiece (DoneCell (Dual (Verbatim (lchar y)) (Glyph (lchar y))))])\<close>))
rtg_end

rtg_fragment lx_angles :: lx_phrase where
  "lx_angles" ::=
    \<open>relocate lx_email_lane LChar lchar al_scan\<close>
    inspect "v"
      (case_top "v LD"
         on "Some x" (\<open>lx_autolink_finish (lchar x = em_yes)\<close>)
         on "None"
           (\<open>html_token_phrase LSrc LA LB LTag ltag LSpec lspec lchar\<close>
            lx_html_finish))
rtg_end

end
