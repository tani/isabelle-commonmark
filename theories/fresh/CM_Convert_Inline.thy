theory CM_Convert_Inline
  imports CM_Convert_Emphasis CM_Convert_Reference CM_Convert_HTML
begin

section \<open>Converter stage: inline content (CommonMark 6)\<close>

text \<open>A leaf (paragraph or heading text, lines joined by LF, no final LF) is scanned
  once from left to right. The scanner keeps

  \<^item> the pieces read so far in the current bracket group, most recent first;
  \<^item> an explicit stack of open brackets: each entry remembers whether it opens an
    image, whether it is still active, the source after the opening bracket (to
    recover the raw link label), and the pieces that preceded the bracket;
  \<^item> the previous source scalar, which delimiter runs consult for flanking.

  A closing bracket pairs with the innermost open bracket. If the opener is an
  image, or an active link opener, and a link tail follows, the group becomes a
  node; the pieces of a group are first handed to the delimiter stack of the
  emphasis stage. A formed link deactivates every link opener below it. In all
  other cases the bracket characters and the group contents stay in the
  enclosing group as literal text. All names are prefixed @{text "cvi_"}.\<close>

subsection \<open>Scalars\<close>

definition cvi_tick :: scalar where "cvi_tick = scalar_of 96"
definition cvi_bslash :: scalar where "cvi_bslash = scalar_of 92"
definition cvi_amp :: scalar where "cvi_amp = scalar_of 38"
definition cvi_semi :: scalar where "cvi_semi = scalar_of 59"
definition cvi_lt :: scalar where "cvi_lt = scalar_of 60"
definition cvi_gt :: scalar where "cvi_gt = scalar_of 62"
definition cvi_lbr :: scalar where "cvi_lbr = scalar_of 91"
definition cvi_rbr :: scalar where "cvi_rbr = scalar_of 93"
definition cvi_bang :: scalar where "cvi_bang = scalar_of 33"
definition cvi_lf :: scalar where "cvi_lf = scalar_of 10"
definition cvi_sp :: scalar where "cvi_sp = scalar_of 32"
definition cvi_star :: scalar where "cvi_star = scalar_of 42"
definition cvi_under :: scalar where "cvi_under = scalar_of 95"
definition cvi_colon :: scalar where "cvi_colon = scalar_of 58"
definition cvi_at :: scalar where "cvi_at = scalar_of 64"
definition cvi_dot :: scalar where "cvi_dot = scalar_of 46"
definition cvi_hyphen :: scalar where "cvi_hyphen = scalar_of 45"
definition cvi_plus :: scalar where "cvi_plus = scalar_of 43"

definition cvi_text :: "source \<Rightarrow> piece" where "cvi_text x = Node (Text x)"

definition cvi_head :: "source \<Rightarrow> scalar option" where
  "cvi_head s = (case s of [] \<Rightarrow> None | c # _ \<Rightarrow> Some c)"

subsection \<open>Code spans (6.1)\<close>

text \<open>@{text "cvi_close_run n acc xs"}: search @{text xs} for the first maximal
  backtick string of length @{text n}; the text before it, in reverse, is
  accumulated in @{text acc}. Other backtick strings are skipped whole.\<close>

function cvi_close_run :: "nat \<Rightarrow> source \<Rightarrow> source \<Rightarrow> (source \<times> source) option" where
  "cvi_close_run n acc [] = None"
| "cvi_close_run n acc (c # r) =
    (if c = cvi_tick
     then (let k = length (takeWhile (\<lambda>x. x = cvi_tick) (c # r));
               r' = dropWhile (\<lambda>x. x = cvi_tick) (c # r)
           in if k = n then Some (rev acc, r')
              else cvi_close_run n (replicate k cvi_tick @ acc) r')
     else cvi_close_run n (c # acc) r)"
  by pat_completeness auto

termination
  by (relation "measure (\<lambda>(n, acc, xs). length xs)")
     (auto simp: length_dropWhile_le less_Suc_eq_le
        intro: le_less_trans[OF length_dropWhile_le])

text \<open>Line endings become spaces; one space is stripped from both ends if both are
  spaces and the content is not all spaces.\<close>

definition cvi_code_text :: "source \<Rightarrow> source" where
  "cvi_code_text body =
    (let u = map (\<lambda>c. if c = cvi_lf then cvi_sp else c) body
     in case u of
          [] \<Rightarrow> u
        | c # _ \<Rightarrow>
            if c = cvi_sp \<and> last u = cvi_sp \<and> \<not> list_all (\<lambda>x. x = cvi_sp) u
            then butlast (tl u) else u)"

subsection \<open>Autolinks (6.5)\<close>

definition cvi_scheme_ch :: "scalar \<Rightarrow> bool" where
  "cvi_scheme_ch c = (ascii_alnum c \<or> c = cvi_plus \<or> c = cvi_dot \<or> c = cvi_hyphen)"

definition cvi_uri_ch :: "scalar \<Rightarrow> bool" where
  "cvi_uri_ch c = (\<not> ascii_control c \<and> c \<noteq> cvi_sp \<and> c \<noteq> cvi_lt \<and> c \<noteq> cvi_gt)"

definition cvi_is_uri :: "source \<Rightarrow> bool" where
  "cvi_is_uri body =
    (case body of
       [] \<Rightarrow> False
     | c # _ \<Rightarrow>
         ascii_alpha c \<and> 2 \<le> length (takeWhile cvi_scheme_ch body) \<and>
         length (takeWhile cvi_scheme_ch body) \<le> 32 \<and>
         (case dropWhile cvi_scheme_ch body of
            d # rest \<Rightarrow> d = cvi_colon \<and> list_all cvi_uri_ch rest
          | [] \<Rightarrow> False))"

definition cvi_local_ch :: "scalar \<Rightarrow> bool" where
  "cvi_local_ch c = (ascii_alnum c \<or> c \<in> set (ascii ''.!#$%&'*+/=?^_`{|}~-''))"

definition cvi_label :: "source \<Rightarrow> bool" where
  "cvi_label l =
    (case l of
       [] \<Rightarrow> False
     | c # _ \<Rightarrow> length l \<le> 63 \<and> ascii_alnum c \<and> ascii_alnum (last l) \<and>
                 list_all (\<lambda>x. ascii_alnum x \<or> x = cvi_hyphen) l)"

lemma cvi_dropWhile_cons_length:
  "dropWhile P d = x # r \<Longrightarrow> length r < length d"
proof -
  assume h: "dropWhile P d = x # r"
  have "length (dropWhile P d) \<le> length d" by (rule length_dropWhile_le)
  with h show ?thesis by simp
qed

function cvi_domain :: "source \<Rightarrow> bool" where
  "cvi_domain d =
    (cvi_label (takeWhile (\<lambda>x. x \<noteq> cvi_dot) d) \<and>
     (case dropWhile (\<lambda>x. x \<noteq> cvi_dot) d of
        [] \<Rightarrow> True
      | _ # r \<Rightarrow> cvi_domain r))"
  by pat_completeness auto

termination
  by (relation "measure length")
     (auto split: list.splits dest: cvi_dropWhile_cons_length)

definition cvi_is_email :: "source \<Rightarrow> bool" where
  "cvi_is_email body =
    (let loc = takeWhile (\<lambda>x. x \<noteq> cvi_at) body
     in loc \<noteq> [] \<and> list_all cvi_local_ch loc \<and>
        (case dropWhile (\<lambda>x. x \<noteq> cvi_at) body of
           [] \<Rightarrow> False
         | _ # dm \<Rightarrow> cvi_domain dm))"

text \<open>The input starts with @{text "<"}. Result: link destination, link text, rest.\<close>

definition cvi_autolink :: "source \<Rightarrow> (source \<times> source \<times> source) option" where
  "cvi_autolink s =
    (case s of
       [] \<Rightarrow> None
     | c # r \<Rightarrow>
         if c \<noteq> cvi_lt then None
         else
           (let body = takeWhile (\<lambda>x. x \<noteq> cvi_gt) r
            in case dropWhile (\<lambda>x. x \<noteq> cvi_gt) r of
                 [] \<Rightarrow> None
               | _ # rest \<Rightarrow>
                   if cvi_is_uri body then Some (body, body, rest)
                   else if cvi_is_email body then Some (ascii ''mailto:'' @ body, body, rest)
                   else None))"

subsection \<open>Lexemes that are not brackets\<close>

definition cvi_hard :: "source \<Rightarrow> bool" where
  "cvi_hard h = (case rev h of
      a # b # _ \<Rightarrow> a = cvi_sp \<and> b = cvi_sp
    | _ \<Rightarrow> False)"

text \<open>@{text "cvi_lex q s"} reads one lexeme at the head of the nonempty text
  @{text s}, where @{text q} stands for the character before it. Result: the pieces
  produced, the character before the rest (up to the class of that character: all
  that flanking looks at) and the rest. Bracket handling is left to the caller.\<close>

definition cvi_lex ::
  "scalar option \<Rightarrow> source \<Rightarrow> piece list \<times> scalar option \<times> source" where
  "cvi_lex q s =
    (case s of
       [] \<Rightarrow> ([], q, [])
     | c # r \<Rightarrow>
         if c = cvi_tick then
           (let n = length (takeWhile (\<lambda>x. x = cvi_tick) s);
                s1 = dropWhile (\<lambda>x. x = cvi_tick) s
            in case cvi_close_run n [] s1 of
                 Some (body, s2) \<Rightarrow> ([Node (CodeSpan (cvi_code_text body))], Some cvi_tick, s2)
               | None \<Rightarrow> ([cvi_text (replicate n cvi_tick)], Some cvi_tick, s1))
         else if c = cvi_bslash then
           (case r of
              d # r' \<Rightarrow>
                if ascii_punct d then ([cvi_text [d]], Some d, r')
                else if d = cvi_lf then ([Node HardBreak], Some cvi_lf, dropWhile horizontal r')
                else ([cvi_text [c]], Some c, r)
            | [] \<Rightarrow> ([cvi_text [c]], Some c, []))
         else if c = cvi_amp then
           (case entity_at s of
              Some (d, r') \<Rightarrow> ([cvi_text d], Some cvi_semi, r')
            | None \<Rightarrow> ([cvi_text [c]], Some c, r))
         else if c = cvi_lt then
           (case cvi_autolink s of
              Some (dest, body, r') \<Rightarrow>
                ([Node (Link (Target dest None) [Text body])], Some cvi_gt, r')
            | None \<Rightarrow>
                (case html_token s of
                   Some (l, r') \<Rightarrow> ([Node (RawInline l)], Some (last l), r')
                 | None \<Rightarrow> ([cvi_text [c]], Some c, r)))
         else if c = cvi_star \<or> c = cvi_under then
           (let n = length (takeWhile (\<lambda>x. x = c) s);
                s1 = dropWhile (\<lambda>x. x = c) s
            in ([make_delims q c n (cvi_head s1)], Some c, s1))
         else if horizontal c \<or> c = cvi_lf then
           (case dropWhile horizontal s of
              [] \<Rightarrow> ([], Some c, [])
            | d # r' \<Rightarrow>
                if d = cvi_lf
                then ([Node (if cvi_hard (takeWhile horizontal s) then HardBreak else SoftBreak)],
                      Some cvi_lf, dropWhile horizontal r')
                else ([cvi_text [c]], Some c, r))
         else ([cvi_text [c]], Some c, r))"

subsection \<open>The bracket stack\<close>

text \<open>@{text "Bracket image active src parent"}: an open bracket (or image opener).
  @{text src} is the source right after the opening bracket; @{text parent} holds the
  enclosing group's pieces (most recent first) from before the opener.\<close>

datatype cvi_bracket = Bracket bool bool source "piece list"

definition cvi_deact :: "cvi_bracket \<Rightarrow> cvi_bracket" where
  "cvi_deact b = (case b of Bracket img act src par \<Rightarrow> Bracket img (img \<and> act) src par)"

text \<open>The literal text of an opener, in document order.\<close>

definition cvi_opener :: "bool \<Rightarrow> piece list" where
  "cvi_opener img = (if img then [cvi_text [cvi_bang], cvi_text [cvi_lbr]]
                     else [cvi_text [cvi_lbr]])"

text \<open>@{text "cvi_close refs after b acc st"}: the next scalar is a closing bracket,
  @{text after} follows it, @{text b} is the innermost open bracket, @{text acc} the
  pieces of its group and @{text st} the brackets below.\<close>

definition cvi_close ::
  "references \<Rightarrow> source \<Rightarrow> cvi_bracket \<Rightarrow> piece list \<Rightarrow> cvi_bracket list \<Rightarrow>
   scalar option \<times> source \<times> piece list \<times> cvi_bracket list" where
  "cvi_close refs after b acc st =
    (case b of
       Bracket img act src par \<Rightarrow>
         (let fail = (Some cvi_rbr, after,
                      (cvi_text [cvi_rbr] # acc) @ rev (cvi_opener img) @ par, st)
          in if img \<or> act then
               (case read_tail refs (take (length src - length after - 1) src) after of
                  None \<Rightarrow> fail
                | Some (t, s') \<Rightarrow>
                    let content = resolve_runs (rev acc)
                    in if img then (Some cvi_rbr, s', Node (Image t content) # par, st)
                       else (Some cvi_rbr, s', Node (Link t content) # par, map cvi_deact st))
             else fail))"

definition cvi_step ::
  "references \<Rightarrow> scalar option \<Rightarrow> source \<Rightarrow> piece list \<Rightarrow> cvi_bracket list \<Rightarrow>
   scalar option \<times> source \<times> piece list \<times> cvi_bracket list" where
  "cvi_step refs q s acc st =
    (case s of
       [] \<Rightarrow> (q, [], acc, st)
     | c # r \<Rightarrow>
         if c = cvi_lbr then (Some cvi_lbr, r, [], Bracket False True r acc # st)
         else if c = cvi_bang \<and> cvi_head r = Some cvi_lbr then
           (Some cvi_lbr, tl r, [], Bracket True True (tl r) acc # st)
         else if c = cvi_rbr \<and> st \<noteq> [] then cvi_close refs r (hd st) acc (tl st)
         else (case cvi_lex q s of (ps, q', s1) \<Rightarrow> (q', s1, rev ps @ acc, st)))"

lemma scalar_of_eq_small [simp]:
  "n < 55296 \<Longrightarrow> m < 55296 \<Longrightarrow> (scalar_of n = scalar_of m) = (n = m)"
  by (simp add: point_inject[symmetric] point_scalar_of scalar_valid_def)

lemmas cvi_defs = cvi_tick_def cvi_bslash_def cvi_amp_def cvi_semi_def cvi_lt_def cvi_gt_def
  cvi_lbr_def cvi_rbr_def cvi_bang_def cvi_lf_def cvi_sp_def cvi_star_def cvi_under_def
  cvi_colon_def cvi_at_def cvi_dot_def cvi_hyphen_def cvi_plus_def

subsection \<open>Termination of one step\<close>

lemma cvi_close_run_length:
  "cvi_close_run n acc xs = Some (b, r) \<Longrightarrow> length r < length xs"
proof (induction n acc xs rule: cvi_close_run.induct)
  case (1 n acc)
  then show ?case by simp
next
  case (2 n acc c r0)
  show ?case
  proof (cases "c = cvi_tick")
    case ct: True
    let ?k = "length (takeWhile (\<lambda>x. x = cvi_tick) (c # r0))"
    let ?w = "dropWhile (\<lambda>x. x = cvi_tick) (c # r0)"
    have l1: "length ?w < length (c # r0)"
      using ct length_dropWhile_le[of "\<lambda>x. x = cvi_tick" r0] by simp
    have e: "cvi_close_run n acc (c # r0) =
        (if ?k = n then Some (rev acc, ?w) else cvi_close_run n (replicate ?k cvi_tick @ acc) ?w)"
      using cvi_close_run.simps(2)[of n acc c r0] by (simp only: if_P[OF ct] Let_def)
    show ?thesis
    proof (cases "?k = n")
      case kn: True
      with e "2.prems" l1 show ?thesis by simp
    next
      case kn: False
      with e "2.prems" have h: "cvi_close_run n (replicate ?k cvi_tick @ acc) ?w = Some (b, r)"
        by simp
      from "2.IH"(1)[OF ct refl refl kn h] l1 show ?thesis by simp
    qed
  next
    case nt: False
    from "2.prems" nt have "cvi_close_run n (c # acc) r0 = Some (b, r)" by simp
    from "2.IH"(2)[OF nt this] show ?thesis by simp
  qed
qed

lemma cvi_dw_strict: "P c \<Longrightarrow> length (dropWhile P (c # r)) < length (c # r)"
  using length_dropWhile_le[of P r] by simp

lemma cvi_autolink_length:
  "cvi_autolink s = Some (dest, body, rest) \<Longrightarrow> length rest < length s"
  by (cases s) (auto simp: cvi_autolink_def Let_def split: if_splits list.splits
       dest: cvi_dropWhile_cons_length)

lemma cvi_lex_length:
  assumes "s \<noteq> []"
  shows "length (snd (snd (cvi_lex q s))) < length s"
proof (cases s)
  case Nil
  with assms show ?thesis by simp
next
  case (Cons c r)
  have dwl: "length (dropWhile P x) \<le> length x" for P :: "scalar \<Rightarrow> bool" and x by (rule length_dropWhile_le)
  have lc: "length r < length (c # r)" by simp
  show ?thesis
  proof (cases "c = cvi_tick")
    case ct: True
    have strict: "length (dropWhile (\<lambda>x. x = cvi_tick) (c # r)) < length (c # r)"
      by (rule cvi_dw_strict) (simp add: ct)
    show ?thesis
      using Cons strict
      by (auto simp: cvi_lex_def ct Let_def split: option.splits
          dest: cvi_close_run_length)
  next
    case ct: False
    show ?thesis
    proof (cases "c = cvi_bslash")
      case bs: True
      show ?thesis
        using Cons bs
        by (auto simp: cvi_lex_def cvi_defs Let_def split: list.splits if_splits
            dest: cvi_dropWhile_cons_length intro: le_less_trans[OF dwl])
    next
      case bs: False
      show ?thesis
      proof (cases "c = cvi_amp")
        case am: True
        have ea: "entity_at s = None \<or> (\<exists>d r'. entity_at s = Some (d, r') \<and> length r' < length s)"
            by (cases "entity_at s") (auto dest: entity_at_len)
        show ?thesis
            using Cons am lc ea
            by (auto simp: cvi_lex_def cvi_defs Let_def simp del: entity_at.simps)
      next
        case am: False
        show ?thesis
        proof (cases "c = cvi_lt")
          case lt: True
          show ?thesis
            using Cons lt lc
            by (auto simp: cvi_lex_def cvi_defs Let_def split: option.splits
                simp del: entity_at.simps dest: cvi_autolink_length html_token_consumes)
        next
          case lt: False
          show ?thesis
          proof (cases "c = cvi_star \<or> c = cvi_under")
            case st: True
            have strict: "length (dropWhile (\<lambda>x. x = c) (c # r)) < length (c # r)"
              by (rule cvi_dw_strict) simp
            show ?thesis
              using Cons st strict
              by (auto simp: cvi_lex_def cvi_defs Let_def simp del: entity_at.simps)
          next
            case st: False
            show ?thesis
            proof (cases "horizontal c \<or> c = cvi_lf")
              case hz: True
              have unf: "cvi_lex q s = (case dropWhile horizontal s of
                  [] \<Rightarrow> ([], Some c, [])
                | d # r' \<Rightarrow> if d = cvi_lf
                    then ([Node (if cvi_hard (takeWhile horizontal s) then HardBreak else SoftBreak)],
                          Some cvi_lf, dropWhile horizontal r')
                    else ([cvi_text [c]], Some c, r))"
                using Cons hz ct bs am lt st
                by (simp add: cvi_lex_def Let_def del: entity_at.simps)
              have sc: "s = c # r" using Cons .
              show ?thesis
              proof (cases "dropWhile horizontal s")
                case Nil
                then show ?thesis using unf lc sc by simp
              next
                case (Cons d r')
                have "length r' < length s" using Cons by (rule cvi_dropWhile_cons_length)
                moreover have "length (dropWhile horizontal r') \<le> length r'" by (rule dwl)
                ultimately show ?thesis using unf Cons lc sc by simp
              qed
            next
              case hz: False
              show ?thesis
                using Cons hz ct bs am lt st lc
                by (auto simp: cvi_lex_def cvi_defs Let_def simp del: entity_at.simps)
            qed
          qed
        qed
      qed
    qed
  qed
qed

lemma cvi_close_length:
  "cvi_close refs after b acc st = (q', s', acc', st') \<Longrightarrow> length s' \<le> length after"
  by (cases b) (auto simp: cvi_close_def Let_def split: option.splits if_splits
      dest: read_tail_suffix)

lemma cvi_step_length:
  assumes "s \<noteq> []" "cvi_step refs q s acc st = (q', s', acc', st')"
  shows "length s' < length s"
proof (cases s)
  case Nil
  with assms show ?thesis by simp
next
  case (Cons c r)
  have l: "length r < length s" using Cons by simp
  show ?thesis
  proof (cases "c = cvi_lbr")
    case True
    with assms Cons l show ?thesis by (simp add: cvi_step_def)
  next
    case nl: False
    show ?thesis
    proof (cases "c = cvi_bang \<and> cvi_head r = Some cvi_lbr")
      case True
      then obtain r2 where "r = cvi_lbr # r2" by (cases r) (auto simp: cvi_head_def)
      with assms Cons True nl show ?thesis by (simp add: cvi_step_def cvi_defs)
    next
      case nb: False
      show ?thesis
      proof (cases "c = cvi_rbr \<and> st \<noteq> []")
        case True
        with assms Cons nl nb have "cvi_close refs r (hd st) acc (tl st) = (q', s', acc', st')"
          by (simp add: cvi_step_def cvi_defs)
        from cvi_close_length[OF this] l show ?thesis by simp
      next
        case nr: False
        with assms Cons nl nb have "length s' = length (snd (snd (cvi_lex q s)))"
          by (auto simp: cvi_step_def cvi_defs split: prod.splits)
        with cvi_lex_length[OF assms(1)] show ?thesis by simp
      qed
    qed
  qed
qed

subsection \<open>The scan loop\<close>

text \<open>The loop reads one step at a time. At the end of the text, still open brackets
  are literal: each contributes its opener text and gives back the pieces that
  preceded it. The tail of literal text is built once from the stack and appended to
  the current group, so the cost is linear in the number of pieces.\<close>

definition cvi_unwind :: "piece list \<Rightarrow> cvi_bracket list \<Rightarrow> piece list" where
  "cvi_unwind acc st =
    acc @ foldr (\<lambda>b t. (case b of Bracket img act src par \<Rightarrow> rev (cvi_opener img) @ par @ t)) st []"

function cvi_run ::
  "references \<Rightarrow> scalar option \<Rightarrow> source \<Rightarrow> piece list \<Rightarrow> cvi_bracket list \<Rightarrow> piece list" where
  "cvi_run refs q [] acc st = cvi_unwind acc st"
| "cvi_run refs q (c # r) acc st =
    (case cvi_step refs q (c # r) acc st of
       (q', s', acc', st') \<Rightarrow> cvi_run refs q' s' acc' st')"
  by pat_completeness auto

termination
proof (relation "measure (\<lambda>(refs, q, s, acc, st). length s)")
  show "wf (measure (\<lambda>(refs, q, s, acc, st). length s))" by simp
next
  fix refs q c r acc st x y xa ya xb yb
  assume "(x, y) = cvi_step refs q (c # r) acc st" "(xa, ya) = y" "(xb, yb) = ya"
  then have h: "cvi_step refs q (c # r) acc st = (x, xa, xb, yb)" by simp
  from cvi_step_length[of "c # r", OF _ h] have "length xa < length (c # r)" by simp
  then show "((refs, x, xa, xb, yb), refs, q, c # r, acc, st) \<in> measure (\<lambda>(refs, q, s, acc, st). length s)"
    by simp
qed

subsection \<open>Canonical form: adjacent text is merged\<close>

definition cvi_cons :: "inline \<Rightarrow> inline list \<Rightarrow> inline list" where
  "cvi_cons x r = (case x of
      Text a \<Rightarrow> (case r of Text b # r' \<Rightarrow> Text (a @ b) # r' | _ \<Rightarrow> x # r)
    | _ \<Rightarrow> x # r)"

primrec cvi_merge :: "inline \<Rightarrow> inline" and cvi_merges :: "inline list \<Rightarrow> inline list" where
  "cvi_merge (Text a) = Text a"
| "cvi_merge SoftBreak = SoftBreak"
| "cvi_merge HardBreak = HardBreak"
| "cvi_merge (CodeSpan a) = CodeSpan a"
| "cvi_merge (RawInline a) = RawInline a"
| "cvi_merge (Emphasis xs) = Emphasis (cvi_merges xs)"
| "cvi_merge (Strong xs) = Strong (cvi_merges xs)"
| "cvi_merge (Link t xs) = Link t (cvi_merges xs)"
| "cvi_merge (Image t xs) = Image t (cvi_merges xs)"
| "cvi_merges [] = []"
| "cvi_merges (x # xs) = cvi_cons (cvi_merge x) (cvi_merges xs)"

lemma cvi_merges_code [code]:
  "cvi_merges xs = foldr (\<lambda>x r. cvi_cons (cvi_merge x) r) xs []"
  by (induction xs) simp_all

subsection \<open>Entry point\<close>

text \<open>@{text "parse_inlines refs s"}: the inline content of the leaf text @{text s}
  (paragraph or heading text, lines joined by LF, no final LF) in the presence of
  the link reference definitions @{text refs} of the whole document.\<close>

definition parse_inlines :: "references \<Rightarrow> source \<Rightarrow> inline list" where
  "parse_inlines refs s = cvi_merges (resolve_runs (rev (cvi_run refs None s [] [])))"

end
