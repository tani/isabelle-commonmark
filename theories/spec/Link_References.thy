theory Link_References
  imports Character_References
begin

text \<open>Link reference definitions (CommonMark 0.31.2, 4.7) and the tails of links
  (6.3): inline, full, collapsed and shortcut reference links.\<close>

section \<open>Lexical scanners (CommonMark 6.3 and 4.7)\<close>

text \<open>Every scanner is a deterministic total function from the remaining text to the
  matched raw pieces and the exact remaining suffix, or @{const None} when the
  construct does not match.  They are lower-stratum lexical predicates: the
  relations below only consult them, so failed matches are never expressed by
  recursion through negation.  Pieces are raw (escapes and entities undecoded).\<close>

definition ref_pre :: "source \<Rightarrow> (source \<times> source) option \<Rightarrow> (source \<times> source) option" where
  "ref_pre p = map_option (apfst (\<lambda>x. p @ x))"

definition ref_lf :: "scalar \<Rightarrow> bool" where "ref_lf c = (point c = 10)"

text \<open>Spaces, tabs, and up to one line ending (4.7, 6.3).\<close>

definition ref_ws :: "source \<Rightarrow> source" where
  "ref_ws s = (case dropWhile horizontal s of
      c # t \<Rightarrow> if ref_lf c then dropWhile horizontal t else c # t
    | [] \<Rightarrow> [])"

text \<open>A title may not contain a blank line (4.7); a blank line is a line of only
  spaces and tabs.\<close>

fun ref_blankfree :: "source \<Rightarrow> bool" where
  "ref_blankfree [] = True"
| "ref_blankfree (c # cs) =
     (if ref_lf c then
        (case dropWhile horizontal cs of
           d # _ \<Rightarrow> \<not> ref_lf d \<and> ref_blankfree cs
         | [] \<Rightarrow> ref_blankfree cs)
      else ref_blankfree cs)"

text \<open>Link label (4.7 / 6.3): after the opening bracket, up to the first
  unescaped right bracket; unescaped left brackets are forbidden.\<close>

fun ref_label_body :: "source \<Rightarrow> (source \<times> source) option" where
  "ref_label_body [] = None"
| "ref_label_body (c # cs) =
     (if point c = 93 then Some ([], cs)
      else if point c = 91 then None
      else if point c = 92 then
        (case cs of
           d # ds \<Rightarrow> if ascii_punct d then ref_pre [c, d] (ref_label_body ds)
                     else ref_pre [c] (ref_label_body cs)
         | [] \<Rightarrow> None)
      else ref_pre [c] (ref_label_body cs))"

text \<open>At most 999 characters, at least one that is not space, tab or line ending.\<close>

definition ref_label_ok :: "source \<Rightarrow> bool" where
  "ref_label_ok l = (length l \<le> 999 \<and> (\<exists>c\<in>set l. \<not> horizontal c \<and> \<not> ref_lf c))"

definition ref_label_scan :: "source \<Rightarrow> (source \<times> source) option" where
  "ref_label_scan s = (case s of
      c # cs \<Rightarrow> if point c = 91 then
                   (case ref_label_body cs of
                      Some (l, r) \<Rightarrow> if ref_label_ok l then Some (l, r) else None
                    | None \<Rightarrow> None)
                 else None
    | [] \<Rightarrow> None)"

text \<open>Whether raw link text can itself serve as a link label (collapsed and
  shortcut references): no unescaped brackets and the length/blankness limits.\<close>

definition ref_raw_label_ok :: "source \<Rightarrow> bool" where
  "ref_raw_label_ok raw =
     (ref_label_ok raw \<and> ref_label_body (raw @ [scalar_of 93]) = Some (raw, []))"

text \<open>What follows the link text: an empty label @{text "[]"} or a valid label.\<close>

definition ref_follow :: "source \<Rightarrow> (source \<times> source) option" where
  "ref_follow s = (case s of
      c # d # r \<Rightarrow> if point c = 91 \<and> point d = 93 then Some ([], r) else ref_label_scan s
    | _ \<Rightarrow> ref_label_scan s)"

text \<open>Destination in pointy brackets: after the @{text "<"}; no line ending and no
  unescaped @{text "<"} or @{text ">"}; the result excludes the delimiters.\<close>

fun ref_angle :: "source \<Rightarrow> (source \<times> source) option" where
  "ref_angle [] = None"
| "ref_angle (c # cs) =
     (if point c = 62 then Some ([], cs)
      else if point c = 60 \<or> ref_lf c then None
      else if point c = 92 then
        (case cs of
           d # ds \<Rightarrow> if ascii_punct d then ref_pre [c, d] (ref_angle ds)
                     else ref_pre [c] (ref_angle cs)
         | [] \<Rightarrow> None)
      else ref_pre [c] (ref_angle cs))"

text \<open>Destination without pointy brackets: no space or ASCII control characters;
  parentheses only when escaped or in balanced unescaped pairs.  The parameter is
  the current nesting depth.  The scan stops at a space, control character or a
  right parenthesis that would close below depth 0 (that character is left); it
  fails if parentheses are unbalanced at that point.  Emptiness is judged by
  the caller.\<close>

fun ref_bare :: "nat \<Rightarrow> source \<Rightarrow> (source \<times> source) option" where
  "ref_bare n [] = (if n = 0 then Some ([], []) else None)"
| "ref_bare n (c # cs) =
     (if point c = 92 then
        (case cs of
           d # ds \<Rightarrow> if ascii_punct d then ref_pre [c, d] (ref_bare n ds)
                     else ref_pre [c] (ref_bare n cs)
         | [] \<Rightarrow> ref_pre [c] (ref_bare n []))
      else if point c = 40 then ref_pre [c] (ref_bare (Suc n) cs)
      else if point c = 41 then
        (case n of 0 \<Rightarrow> Some ([], c # cs) | Suc m \<Rightarrow> ref_pre [c] (ref_bare m cs))
      else if point c = 32 \<or> ascii_control c then
        (if n = 0 then Some ([], c # cs) else None)
      else ref_pre [c] (ref_bare n cs))"

text \<open>Title: delimited by double quotes, single quotes, or parentheses; the
  matching closer must be unescaped; parenthesized titles may not contain an
  unescaped @{text "("}.  The flag says whether @{text "("} is forbidden.\<close>

fun ref_title_body :: "bool \<Rightarrow> scalar \<Rightarrow> source \<Rightarrow> (source \<times> source) option" where
  "ref_title_body p q [] = None"
| "ref_title_body p q (c # cs) =
     (if point c = point q then Some ([], cs)
      else if p \<and> point c = 40 then None
      else if point c = 92 then
        (case cs of
           d # ds \<Rightarrow> if ascii_punct d then ref_pre [c, d] (ref_title_body p q ds)
                     else ref_pre [c] (ref_title_body p q cs)
         | [] \<Rightarrow> None)
      else ref_pre [c] (ref_title_body p q cs))"

definition ref_title :: "source \<Rightarrow> (source \<times> source) option" where
  "ref_title s = (case s of
      c # cs \<Rightarrow>
        (case (if point c = 34 \<or> point c = 39 then ref_title_body False c cs
               else if point c = 40 then ref_title_body True (scalar_of 41) cs
               else None) of
           Some (t, r) \<Rightarrow> if ref_blankfree t then Some (t, r) else None
         | None \<Rightarrow> None)
    | [] \<Rightarrow> None)"

section \<open>Inline link tail (CommonMark 6.3 inline links)\<close>

text \<open>Applied to the text after the link text's closing bracket.  Result: raw
  destination, raw optional title, text after the closing parenthesis.  The four
  parts may be separated by spaces, tabs and up to one line ending; a title
  needs such a separation from the destination.  The bare destination takes the
  longest admissible run, so a quoted string without separation is a
  destination, not a title.\<close>

definition ref_dest :: "source \<Rightarrow> (source \<times> source) option" where
  "ref_dest s = (case s of
      c # cs \<Rightarrow> if point c = 60 then ref_angle cs else ref_bare 0 s
    | [] \<Rightarrow> ref_bare 0 [])"

definition ref_inline_tail :: "source \<Rightarrow> (source \<times> source option \<times> source) option" where
  "ref_inline_tail s = (case s of
      c # r \<Rightarrow>
        if point c = 40 then
          (case ref_dest (ref_ws r) of
             None \<Rightarrow> None
           | Some (d, r2) \<Rightarrow>
               (let r3 = ref_ws r2 in
                case r3 of
                  e # r4 \<Rightarrow>
                    if point e = 41 then Some (d, None, r4)
                    else if r3 \<noteq> r2 then
                      (case ref_title r3 of
                         Some (t, r5) \<Rightarrow>
                           (case ref_ws r5 of
                              f # r6 \<Rightarrow> if point f = 41 then Some (d, Some t, r6) else None
                            | [] \<Rightarrow> None)
                       | None \<Rightarrow> None)
                    else None
                | [] \<Rightarrow> None))
        else None
    | [] \<Rightarrow> None)"

section \<open>Link reference definition (CommonMark 4.7)\<close>

text \<open>Scan one definition at the start of the (indentation-stripped) paragraph
  text.  Result: raw label, raw destination, raw optional title, remaining text
  starting at the next line.  A title is taken when present and valid and
  followed only by spaces/tabs up to the line end; otherwise the definition is
  the destination alone, and then nothing but spaces/tabs may follow it on its
  line.  The destination of an unpointed form is nonempty.\<close>

definition ref_eol :: "source \<Rightarrow> source option" where
  "ref_eol s = (case dropWhile horizontal s of
      c # r \<Rightarrow> if ref_lf c then Some r else None
    | [] \<Rightarrow> Some [])"

definition ref_def_scan ::
  "source \<Rightarrow> (source \<times> source \<times> source option \<times> source) option" where
  "ref_def_scan s = (case ref_label_scan s of
      None \<Rightarrow> None
    | Some (lab, r1) \<Rightarrow>
        (case r1 of
           c # r2 \<Rightarrow>
             if point c = 58 then
               (case (let r3 = ref_ws r2 in
                      case r3 of
                        e # r3' \<Rightarrow> if point e = 60 then ref_angle r3'
                                   else (case ref_bare 0 r3 of
                                           Some ([], _) \<Rightarrow> None
                                         | x \<Rightarrow> x)
                      | [] \<Rightarrow> None) of
                  None \<Rightarrow> None
                | Some (d, r4) \<Rightarrow>
                    (let r5 = ref_ws r4 in
                     case (if r5 \<noteq> r4 then ref_title r5 else None) of
                       Some (t, r6) \<Rightarrow>
                         (case ref_eol r6 of
                            Some r7 \<Rightarrow> Some (lab, d, Some t, r7)
                          | None \<Rightarrow>
                              (case ref_eol r4 of
                                 Some r7 \<Rightarrow> Some (lab, d, None, r7)
                               | None \<Rightarrow> None))
                     | None \<Rightarrow>
                         (case ref_eol r4 of
                            Some r7 \<Rightarrow> Some (lab, d, None, r7)
                          | None \<Rightarrow> None)))
             else None
         | [] \<Rightarrow> None))"

section \<open>Relations\<close>

definition ref_decode_opt :: "source option \<Rightarrow> source option \<Rightarrow> bool" where
  "ref_decode_opt t u = (case t of
      None \<Rightarrow> u = None
    | Some s \<Rightarrow> (\<exists>s'. u = Some s' \<and> spec_decode s s'))"

text \<open>Maximal leading sequence of definitions in the paragraph text (4.7).  The
  recursion stops exactly when no definition starts at the remaining text; the
  first definition scanned in document order is first in the list, and the
  remainder is the exact unconsumed text.  Keys are normalized labels.\<close>

inductive spec_definitions :: "source \<Rightarrow> references \<Rightarrow> source \<Rightarrow> bool" where
  def_stop: "ref_def_scan x = None \<Longrightarrow> spec_definitions x [] x"
| def_step: "ref_def_scan x = Some (lab, d, t, rest) \<Longrightarrow> spec_label lab key \<Longrightarrow>
     spec_decode d dd \<Longrightarrow> ref_decode_opt t tt \<Longrightarrow> spec_definitions rest refs rest' \<Longrightarrow>
     spec_definitions x ((key, Target dd tt) # refs) rest'"

text \<open>Link tail (6.3).  Precedence: an inline link wins whenever its tail
  matches.  Otherwise, if a valid label follows, it is a full reference (and a
  failure to find the label fails the whole attempt, with no fallback to
  shortcut); if @{text "[]"} follows it is collapsed, using the raw text as label;
  if no label follows, the raw text is a shortcut reference.  Collapsed and
  shortcut labels must themselves be valid labels.\<close>

inductive spec_link_tail ::
  "references \<Rightarrow> source \<Rightarrow> source \<Rightarrow> target \<Rightarrow> source \<Rightarrow> bool" where
  tail_inline: "ref_inline_tail after = Some (d, t, rest) \<Longrightarrow> spec_decode d dd \<Longrightarrow>
     ref_decode_opt t tt \<Longrightarrow> spec_link_tail refs raw after (Target dd tt) rest"
| tail_full: "ref_inline_tail after = None \<Longrightarrow> ref_label_scan after = Some (lab, rest) \<Longrightarrow>
     spec_label lab key \<Longrightarrow> spec_first refs key tgt \<Longrightarrow>
     spec_link_tail refs raw after tgt rest"
| tail_collapsed: "ref_inline_tail after = None \<Longrightarrow> ref_follow after = Some ([], rest) \<Longrightarrow>
     ref_raw_label_ok raw \<Longrightarrow> spec_label raw key \<Longrightarrow> spec_first refs key tgt \<Longrightarrow>
     spec_link_tail refs raw after tgt rest"
| tail_shortcut: "ref_inline_tail after = None \<Longrightarrow> ref_follow after = None \<Longrightarrow>
     ref_raw_label_ok raw \<Longrightarrow> spec_label raw key \<Longrightarrow> spec_first refs key tgt \<Longrightarrow>
     spec_link_tail refs raw after tgt after"

subsection \<open>Progress and source order\<close>

text \<open>A successful lexical match leaves an actual suffix. In particular,
  measuring a definition does not require a bound on decoded field lengths.\<close>

lemma ref_pre_some [simp]:
  "ref_pre p result = Some (xs, rest) \<longleftrightarrow>
   (\<exists>ys. result = Some (ys, rest) \<and> xs = p @ ys)"
  by (cases result) (auto simp: ref_pre_def)

lemma ref_label_extent:
  "ref_label_body s = Some (l, rest) \<Longrightarrow> s = l @ scalar_of 93 # rest"
proof (induction s arbitrary: l rest rule: ref_label_body.induct)
  case 1
  then show ?case by simp
next
  case (2 c cs)
  from "2.prems" show ?case
    unfolding ref_label_body.simps(2)[of c cs]
    using "2.IH"
    by (auto simp del: ref_label_body.simps simp: point_inject[symmetric] point_scalar_of scalar_valid_def
             split: if_splits list.splits)
qed

lemma ref_angle_extent:
  "ref_angle s = Some (d, rest) \<Longrightarrow> s = d @ scalar_of 62 # rest"
proof (induction s arbitrary: d rest rule: ref_angle.induct)
  case 1
  then show ?case by simp
next
  case (2 c cs)
  from "2.prems" show ?case
    unfolding ref_angle.simps(2)[of c cs]
    using "2.IH"
    by (auto simp del: ref_angle.simps simp: point_inject[symmetric] point_scalar_of scalar_valid_def
             split: if_splits list.splits)
qed

lemma ref_bare_extent:
  "ref_bare n s = Some (d, rest) \<Longrightarrow> s = d @ rest"
proof (induction n s arbitrary: d rest rule: ref_bare.induct)
  case 1
  then show ?case by (simp split: if_splits)
next
  case (2 n c cs)
  from "2.prems" show ?case
    unfolding ref_bare.simps(2)[of n c cs]
    using "2.IH" by (auto simp del: ref_bare.simps(2) split: if_splits nat.splits list.splits)
qed

lemma ref_title_extent:
  "ref_title_body p q s = Some (t, rest) \<Longrightarrow> s = t @ q # rest"
proof (induction p q s arbitrary: t rest rule: ref_title_body.induct)
  case 1
  then show ?case by simp
next
  case (2 p q c cs)
  from "2.prems" show ?case
    unfolding ref_title_body.simps(2)[of p q c cs]
    using "2.IH" by (auto simp del: ref_title_body.simps simp: point_inject[symmetric] split: if_splits list.splits)
qed

lemma ref_ws_length: "length (ref_ws s) \<le> length s"
proof -
  have "length (ref_ws s) \<le> length (dropWhile horizontal s)"
    by (auto simp: ref_ws_def split: list.splits if_splits intro: le_SucI length_dropWhile_le)
  then show ?thesis by (rule order_trans[OF _ length_dropWhile_le])
qed

lemma ref_eol_length:
  "ref_eol s = Some rest \<Longrightarrow> length rest \<le> length s"
  using length_dropWhile_le[of horizontal s]
  by (auto simp: ref_eol_def split: list.splits if_splits)

lemma ref_label_length:
  "ref_label_scan s = Some (lab, r) \<Longrightarrow> length r < length s"
  by (auto simp: ref_label_scan_def split: list.splits if_splits option.splits prod.splits
           dest: ref_label_extent)

lemma ref_title_length:
  "ref_title s = Some (t, r) \<Longrightarrow> length r < length s"
  by (auto simp: ref_title_def split: list.splits if_splits option.splits prod.splits
           dest: ref_title_extent)

lemma ref_bare_length:
  "ref_bare n s = Some (d,r) \<Longrightarrow> length r \<le> length s"
  by (drule ref_bare_extent) simp

lemma ref_angle_length:
  "ref_angle s = Some (d,r) \<Longrightarrow> length r < length s"
  by (drule ref_angle_extent) simp

lemma ref_dest_length:
  "ref_dest s = Some (d,r) \<Longrightarrow> length r \<le> length s"
  unfolding ref_dest_def
  by (cases s) (auto simp del: ref_bare.simps split: if_splits dest!: ref_angle_length ref_bare_length)

lemma ref_def_scan_length:
  assumes "ref_def_scan s = Some (lab, d, t, r)"
  shows "length r < length s"
proof -
  have ws: "ref_ws x = c # cs \<Longrightarrow> length cs < length x" for x c cs
    using ref_ws_length[of x] by auto
  have title: "ref_title (ref_ws x) = Some (a,b) \<Longrightarrow> length b < length x" for x a b
    by (drule ref_title_length) (rule less_le_trans[OF _ ref_ws_length])
  from assms show ?thesis
    unfolding ref_def_scan_def Let_def
    by (auto simp del: ref_bare.simps split: option.splits prod.splits list.splits if_splits
        dest!: ref_label_length ref_angle_length ref_bare_length title ref_eol_length ws; linarith)
qed

lemma spec_definitions_bound:
  "spec_definitions s defs r \<Longrightarrow> length defs + length r \<le> length s"
proof (induction rule: spec_definitions.induct)
  case def_stop
  then show ?case by simp
next
  case def_step
  with ref_def_scan_length[OF def_step.hyps(1)] show ?case by (simp only: length_Cons; linarith)
qed

lemma ref_inline_tail_length:
  assumes "ref_inline_tail s = Some (d,t,r)"
  shows "length r < length s"
proof -
  have ws: "ref_ws x = c # cs \<Longrightarrow> length cs < length x" for x c cs
    using ref_ws_length[of x] by auto
  have dest: "ref_dest (ref_ws x) = Some (u,v) \<Longrightarrow> length v \<le> length x" for x u v
    by (drule ref_dest_length) (rule order_trans[OF _ ref_ws_length])
  from assms show ?thesis unfolding ref_inline_tail_def Let_def
    by (auto split: option.splits prod.splits list.splits if_splits
        dest!: dest ref_title_length ws; linarith)
qed

lemma ref_follow_length:
  "ref_follow s = Some (lab, r) \<Longrightarrow> length r < length s"
  by (auto simp: ref_follow_def split: list.splits if_splits dest!: ref_label_length)

lemma spec_link_tail_length:
  "spec_link_tail defs raw after t rest \<Longrightarrow> length rest \<le> length after"
  by (cases rule: spec_link_tail.cases)
    (auto dest: ref_inline_tail_length ref_label_length ref_follow_length)

end
