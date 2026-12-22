theory Inline_Attributes
  imports Delimiter_Attributes Reference_Attributes Tag_Attributes
begin

section \<open>Local postconditions: inline content (CommonMark 6)\<close>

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

rtg_terminals scalar where \<open>
  cvi_tick ::= scalar_of (ASCII ''`'')
| cvi_bslash ::= scalar_of 92
| cvi_amp ::= scalar_of (ASCII ''&'')
| cvi_semi ::= scalar_of (ASCII '';'')
| cvi_lt ::= scalar_of (ASCII ''<'')
| cvi_gt ::= scalar_of (ASCII ''>'')
| cvi_lbr ::= scalar_of (ASCII ''['')
| cvi_rbr ::= scalar_of (ASCII '']'')
| cvi_bang ::= scalar_of (ASCII ''!'')
| cvi_lf ::= scalar_of 10
| cvi_sp ::= scalar_of (ASCII '' '')
| cvi_star ::= scalar_of (ASCII ''*'')
| cvi_under ::= scalar_of (ASCII ''_'')
| cvi_colon ::= scalar_of (ASCII '':'')
| cvi_at ::= scalar_of (ASCII ''@'')
| cvi_dot ::= scalar_of (ASCII ''.'')
| cvi_hyphen ::= scalar_of (ASCII ''-'')
| cvi_plus ::= scalar_of (ASCII ''+'')
\<close>

rtg_attribute cvi_text :: "source \<Rightarrow> piece" where \<open>
  TextPiece(x) ::= Node (Text x)
\<close>

rtg_attribute cvi_head :: "source \<Rightarrow> scalar option" where \<open>
  HeadScalar(s) ::= match(s) {
      [] => None
    | c # _ => Some c }
\<close>

subsection \<open>Code spans (6.1)\<close>

text \<open>@{text "cvi_close_run n acc xs"}: search @{text xs} for the first maximal
  backtick string of length @{text n}; the text before it, in reverse, is
  accumulated in @{text acc}. Other backtick strings are skipped whole.\<close>

rtg_recursive cvi_close_run :: "nat \<Rightarrow> source \<Rightarrow> source \<Rightarrow> (source \<times> source) option" where \<open>
  cvi_close_run(n, acc, []) ::= None
| cvi_close_run(n, acc, c # r) ::=
    choose {
      c = cvi_tick =>
        span_run (c # r) of (\<lambda>x. x = cvi_tick) as (k, r') {
          choose {
            k = n => Some (rev acc, r')
          | _ => cvi_close_run n (replicate k cvi_tick @ acc) r'
          }
        }
    | _ => cvi_close_run n (c # acc) r
    }
\<close>
  by pat_completeness auto

termination
  by (relation "measure (\<lambda>(n, acc, xs). length xs)")
     (auto simp: length_dropWhile_le less_Suc_eq_le
        intro: le_less_trans[OF length_dropWhile_le])

text \<open>Line endings become spaces; one space is stripped from both ends if both are
  spaces and the content is not all spaces.\<close>

rtg_attribute cvi_code_text :: "source \<Rightarrow> source" where \<open>
  CodeSpanText(body) ::=
    let(u = map (\<lambda>c. if c = cvi_lf then cvi_sp else c) body) {
      match(u) {
          [] => u
        | c # _ => test (c = cvi_sp \<and> last u = cvi_sp \<and> \<not> list_all (\<lambda>x. x = cvi_sp) u) {
              butlast (tl u)
            } otherwise {
              u } } }
\<close>

subsection \<open>Autolinks (6.5)\<close>

rtg_attribute cvi_scheme_ch :: "scalar \<Rightarrow> bool" where \<open>
  SchemeChar(c) ::= ascii_alnum c \<or> c = cvi_plus \<or> c = cvi_dot \<or> c = cvi_hyphen
\<close>

rtg_attribute cvi_uri_ch :: "scalar \<Rightarrow> bool" where \<open>
  UriChar(c) ::= \<not> ascii_control c \<and> c \<noteq> cvi_sp \<and> c \<noteq> cvi_lt \<and> c \<noteq> cvi_gt
\<close>

rtg_attribute cvi_is_uri :: "source \<Rightarrow> bool" where \<open>
  AbsoluteUri(body) ::= match(body) {
      [] => False
    | c # _ => ascii_alpha c \<and> 2 \<le> length (takeWhile cvi_scheme_ch body) \<and>
        length (takeWhile cvi_scheme_ch body) \<le> 32 \<and>
        (case dropWhile cvi_scheme_ch body of
           d # rest \<Rightarrow> d = cvi_colon \<and> list_all cvi_uri_ch rest
         | [] \<Rightarrow> False) }
\<close>

rtg_attribute cvi_local_ch :: "scalar \<Rightarrow> bool" where \<open>
  LocalPartChar(c) ::= ascii_alnum c \<or> c \<in> set (ascii ''.!#$%&'*+/=?^_`{|}~-'')
\<close>

rtg_attribute cvi_label :: "source \<Rightarrow> bool" where \<open>
  DomainLabel(l) ::= match(l) {
      [] => False
    | c # _ => length l \<le> 63 \<and> ascii_alnum c \<and> ascii_alnum (last l) \<and>
        list_all (\<lambda>x. ascii_alnum x \<or> x = cvi_hyphen) l }
\<close>

lemma cvi_dropWhile_cons_length:
  "dropWhile P d = x # r \<Longrightarrow> length r < length d"
proof -
  assume h: "dropWhile P d = x # r"
  have "length (dropWhile P d) \<le> length d" by (rule length_dropWhile_le)
  with h show ?thesis by simp
qed

rtg_recursive cvi_domain :: "source \<Rightarrow> bool" where \<open>
  cvi_domain(d) ::=
    cvi_label (takeWhile (\<lambda>x. x \<noteq> cvi_dot) d) \<and>
      (case dropWhile (\<lambda>x. x \<noteq> cvi_dot) d of
         [] \<Rightarrow> True | _ # r \<Rightarrow> cvi_domain r)
\<close>
  by pat_completeness auto

termination
  by (relation "measure length")
     (auto split: list.splits dest: cvi_dropWhile_cons_length)

rtg_attribute cvi_is_email :: "source \<Rightarrow> bool" where \<open>
  EmailAddress(body) ::=
    let(loc = takeWhile (\<lambda>x. x \<noteq> cvi_at) body) {
      loc \<noteq> [] \<and> list_all cvi_local_ch loc \<and>
      (case dropWhile (\<lambda>x. x \<noteq> cvi_at) body of
         [] \<Rightarrow> False
       | _ # dm \<Rightarrow> cvi_domain dm) }
\<close>

text \<open>The input starts with @{text "<"}. Result: link destination, link text, rest.\<close>

rtg_attribute cvi_autolink ::
  "source \<Rightarrow> (source \<times> source \<times> source) option" where \<open>
  Autolink(s) ::= match(s) {
      [] => None
    | c # r => test (c \<noteq> cvi_lt) {
          None
        } otherwise {
          let(body = takeWhile (\<lambda>x. x \<noteq> cvi_gt) r) {
            match(dropWhile (\<lambda>x. x \<noteq> cvi_gt) r) {
                [] => None
              | _ # rest => choose {
                    Uri: cvi_is_uri body => Some (body, body, rest)
                  | Email: cvi_is_email body => Some (ascii ''mailto:'' @ body, body, rest)
                  | _ => None } } } } }
\<close>

subsection \<open>Lexemes that are not brackets\<close>

rtg_attribute cvi_hard :: "source \<Rightarrow> bool" where \<open>
  HardBreakSpaces(h) ::= match(rev h) {
      a # b # _ => a = cvi_sp \<and> b = cvi_sp
    | _ => False }
\<close>

text \<open>@{text "cvi_lex q s"} reads one lexeme at the head of the nonempty text
  @{text s}, where @{text q} stands for the character before it. Result: the pieces
  produced, the character before the rest (up to the class of that character: all
  that flanking looks at) and the rest. Bracket handling is left to the caller.\<close>

rtg_attribute cvi_lex ::
  "scalar option \<Rightarrow> source \<Rightarrow> piece list \<times> scalar option \<times> source" where \<open>
  Lexeme(q, s) ::= match(s) {
      [] => ([], q, [])
    | c # r => choose {
          CodeSpan: c = cvi_tick =>
            span_run (s) of (\<lambda>x. x = cvi_tick) as (n, s1) {
              match(cvi_close_run n [] s1) {
                  Some (body, s2) => ([Node (CodeSpan (cvi_code_text body))], Some cvi_tick, s2)
                | None => ([cvi_text (replicate n cvi_tick)], Some cvi_tick, s1) } }
        | Escape: c = cvi_bslash =>
            match(r) {
                d # r' => choose {
                    Punctuation: ascii_punct d => ([cvi_text [d]], Some d, r')
                  | LineBreak: d = cvi_lf => ([Node HardBreak], Some cvi_lf, dropWhile horizontal r')
                  | _ => ([cvi_text [c]], Some c, r) }
              | [] => ([cvi_text [c]], Some c, []) }
        | Entity: c = cvi_amp =>
            match(entity_at s) {
                Some (d, r') => ([cvi_text d], Some cvi_semi, r')
              | None => ([cvi_text [c]], Some c, r) }
        | Angle: c = cvi_lt =>
            match(cvi_autolink s) {
                Some (dest, body, r') =>
                  ([Node (Link (Target dest None) [Text body])], Some cvi_gt, r')
              | None => match(html_token s) {
                    Some (l, r') => ([Node (RawInline l)], Some (last l), r')
                  | None => ([cvi_text [c]], Some c, r) } }
        | DelimiterRun: c = cvi_star \<or> c = cvi_under =>
            span_run (s) of (\<lambda>x. x = c) as (n, s1) {
              ([make_delims q c n (cvi_head s1)], Some c, s1) }
        | Whitespace: horizontal c \<or> c = cvi_lf =>
            match(dropWhile horizontal s) {
                [] => ([], Some c, [])
              | d # r' => test (d = cvi_lf) {
                    ([Node (if cvi_hard (takeWhile horizontal s) then HardBreak else SoftBreak)],
                     Some cvi_lf, dropWhile horizontal r')
                  } otherwise {
                    ([cvi_text [c]], Some c, r) } }
        | Literal: _ => ([cvi_text [c]], Some c, r) } }
\<close>

subsection \<open>The bracket stack\<close>

text \<open>@{text "Bracket image active src parent"}: an open bracket (or image opener).
  @{text src} is the source right after the opening bracket; @{text parent} holds the
  enclosing group's pieces (most recent first) from before the opener.\<close>

datatype cvi_bracket = Bracket bool bool source "piece list"

rtg_attribute cvi_deact :: "cvi_bracket \<Rightarrow> cvi_bracket" where \<open>
  Deactivate(b) ::= from (b) as (Bracket img act src par) {
    Bracket img (img \<and> act) src par }
\<close>

text \<open>The literal text of an opener, in document order.\<close>

rtg_attribute cvi_opener :: "bool \<Rightarrow> piece list" where \<open>
  OpenerText(img) ::= test (img) {
    [cvi_text [cvi_bang], cvi_text [cvi_lbr]]
  } otherwise {
    [cvi_text [cvi_lbr]] }
\<close>

text \<open>@{text "cvi_close refs after b acc st"}: the next scalar is a closing bracket,
  @{text after} follows it, @{text b} is the innermost open bracket, @{text acc} the
  pieces of its group and @{text st} the brackets below.\<close>

rtg_attribute cvi_close ::
  "references \<Rightarrow> source \<Rightarrow> cvi_bracket \<Rightarrow> piece list \<Rightarrow> cvi_bracket list \<Rightarrow>
   scalar option \<times> source \<times> piece list \<times> cvi_bracket list" where \<open>
  CloseBracket(refs, after, b, acc, st) ::= from (b) as (Bracket img act src par) {
    let(fail = (Some cvi_rbr, after,
                (cvi_text [cvi_rbr] # acc) @ rev (cvi_opener img) @ par, st)) {
      test (img \<or> act) {
        try (read_tail refs (take (length src - length after - 1) src) after) as (t, s') {
          let(content = resolve_runs (rev acc)) {
            test (img) {
              (Some cvi_rbr, s', Node (Image t content) # par, st)
            } otherwise {
              (Some cvi_rbr, s', Node (Link t content) # par, map cvi_deact st) } }
        } otherwise {
          fail }
      } otherwise {
        fail } } }
\<close>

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

subsection \<open>Unwinding the pending brackets\<close>

text \<open>At the end of the text, still open brackets are literal: each contributes its
  opener text and gives back the pieces that preceded it. The tail of literal text is
  built once from the stack and appended to the current group, so the cost is linear
  in the number of pieces. The scan itself is described by the local step contract
  @{text cvi_move} and the relation @{text cvi_runs} of the inline proofs, which
  derive both from the dispatch of the grammar.\<close>

rtg_attribute cvi_unwind :: "piece list \<Rightarrow> cvi_bracket list \<Rightarrow> piece list" where \<open>
  UnwindBrackets(acc, st) ::=
    acc @ foldr (\<lambda>b t. (case b of Bracket img act src par \<Rightarrow> rev (cvi_opener img) @ par @ t)) st []
\<close>

subsection \<open>Canonical form: adjacent text is merged\<close>

rtg_attribute cvi_cons :: "inline \<Rightarrow> inline list \<Rightarrow> inline list" where \<open>
  ConsInline(x, r) ::= match(x) {
      Text a => match(r) {
          Text b # r' => Text (a @ b) # r'
        | _ => x # r }
    | _ => x # r }
\<close>

rtg_primitive cvi_merge :: "inline \<Rightarrow> inline" and cvi_merges :: "inline list \<Rightarrow> inline list" where \<open>
  cvi_merge(Text a) ::= Text a
| cvi_merge(SoftBreak) ::= SoftBreak
| cvi_merge(HardBreak) ::= HardBreak
| cvi_merge(CodeSpan a) ::= CodeSpan a
| cvi_merge(RawInline a) ::= RawInline a
| cvi_merge(Emphasis xs) ::= Emphasis (cvi_merges xs)
| cvi_merge(Strong xs) ::= Strong (cvi_merges xs)
| cvi_merge(Link t xs) ::= Link t (cvi_merges xs)
| cvi_merge(Image t xs) ::= Image t (cvi_merges xs)
| cvi_merges([]) ::= []
| cvi_merges(x # xs) ::= cvi_cons (cvi_merge x) (cvi_merges xs)
\<close>

end
