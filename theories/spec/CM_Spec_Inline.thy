theory CM_Spec_Inline
  imports CM_Spec_Reference CM_Spec_Emphasis CM_Spec_HTML
begin

section \<open>Inline recognition (CommonMark 0.31.2, section 6)\<close>

text \<open>@{text "spec_inlines refs s out"} states that the leaf text @{text s} (a paragraph or
  heading content, lines joined by LF, no final LF) parses to the inline list @{text out},
  given the link reference definitions @{text refs} of the whole document.

  Inline content is recognised left to right.  At each position exactly one lexeme
  applies; precedence among the alternatives is expressed by side conditions on
  non-recursive lexical predicates (6.1 code spans, 2.4 and 2.5 backslash/entities, 6.5
  autolinks, 6.6 raw HTML, 6.7--6.8 line breaks), so a code span, autolink or HTML tag that
  begins first swallows any bracket inside it (6.3: "Links... bind less tightly").
  Bracket pairing follows the look-for-link-or-image procedure of the appendix:
  a closing bracket pairs with the nearest preceding unmatched opener; if no link or
  image follows, the pair is literal text and the delimiters inside it stay in the
  enclosing delimiter list (6.2); a formed link deactivates the enclosing @{text "["}
  openers (but not @{text "!["}), implemented by the flag recording a link formed
  inside a group.  Emphasis (6.2) is resolved per link text and for the whole leaf by
  @{const spec_emphasis}.\<close>

subsection \<open>Scalars and small lexical helpers\<close>

definition inl_tick :: scalar where "inl_tick = scalar_of 96"
definition inl_bslash :: scalar where "inl_bslash = scalar_of 92"
definition inl_amp :: scalar where "inl_amp = scalar_of 38"
definition inl_lt :: scalar where "inl_lt = scalar_of 60"
definition inl_gt :: scalar where "inl_gt = scalar_of 62"
definition inl_lbr :: scalar where "inl_lbr = scalar_of 91"
definition inl_rbr :: scalar where "inl_rbr = scalar_of 93"
definition inl_bang :: scalar where "inl_bang = scalar_of 33"
definition inl_lf :: scalar where "inl_lf = scalar_of 10"
definition inl_sp :: scalar where "inl_sp = scalar_of 32"
definition inl_colon :: scalar where "inl_colon = scalar_of 58"
definition inl_at :: scalar where "inl_at = scalar_of 64"
definition inl_dot :: scalar where "inl_dot = scalar_of 46"
definition inl_hyphen :: scalar where "inl_hyphen = scalar_of 45"

definition inl_next :: "source \<Rightarrow> scalar option" where
  "inl_next s = (case s of [] \<Rightarrow> None | c # _ \<Rightarrow> Some c)"

text \<open>The character before the text that remains after consuming a prefix of @{text s}
  (delimiter flanking looks at source characters, not at lexemes).\<close>

definition inl_prev :: "scalar option \<Rightarrow> source \<Rightarrow> source \<Rightarrow> scalar option" where
  "inl_prev prev s s1 =
     (if length s \<le> length s1 then prev else Some (s ! (length s - length s1 - 1)))"

text \<open>A plain character starts no other lexeme.\<close>

definition inl_plain :: "scalar \<Rightarrow> bool" where
  "inl_plain c = (c \<notin> {inl_tick, inl_bslash, inl_amp, inl_lt, inl_lbr, inl_rbr,
      inl_bang, inl_lf, scalar_of 42, scalar_of 95} \<and> \<not> horizontal c)"

text \<open>A lexeme whose shortest valid prefix is chosen.\<close>

definition inl_shortest :: "(source \<Rightarrow> bool) \<Rightarrow> source \<Rightarrow> bool" where
  "inl_shortest P x = (P x \<and> (\<forall>p q. x = p @ q \<and> q \<noteq> [] \<longrightarrow> \<not> P p))"

subsection \<open>6.1 Code spans\<close>

text \<open>A maximal run of @{text n} backticks followed by the rest @{text s1}.\<close>

definition inl_tick_run :: "source \<Rightarrow> nat \<Rightarrow> source \<Rightarrow> bool" where
  "inl_tick_run s n s1 = (0 < n \<and> s = replicate n inl_tick @ s1 \<and>
      (s1 = [] \<or> hd s1 \<noteq> inl_tick))"

text \<open>No maximal backtick string of length exactly @{text n} occurs in @{text body}.\<close>

definition inl_no_run :: "nat \<Rightarrow> source \<Rightarrow> bool" where
  "inl_no_run n body = (\<forall>pre k post.
      body = pre @ replicate k inl_tick @ post \<and> 0 < k \<and>
      (pre = [] \<or> last pre \<noteq> inl_tick) \<and> (post = [] \<or> hd post \<noteq> inl_tick)
      \<longrightarrow> k \<noteq> n)"

text \<open>The opening run of @{text n} backticks is closed by the first later backtick
  string of the same length; @{text body} lies between them and @{text s2} follows.\<close>

definition inl_code_span :: "source \<Rightarrow> nat \<Rightarrow> source \<Rightarrow> source \<Rightarrow> bool" where
  "inl_code_span s n body s2 = (\<exists>s1. inl_tick_run s n s1 \<and>
      s1 = body @ replicate n inl_tick @ s2 \<and> (s2 = [] \<or> hd s2 \<noteq> inl_tick) \<and>
      (body = [] \<or> last body \<noteq> inl_tick) \<and> inl_no_run n body)"

text \<open>Line endings become spaces; then one space is removed from each end if both
  ends are spaces and the content is not entirely spaces.\<close>

definition inl_code_text :: "source \<Rightarrow> source" where
  "inl_code_text body =
     (let u = map (\<lambda>c. if c = inl_lf then inl_sp else c) body in
      if u \<noteq> [] \<and> hd u = inl_sp \<and> last u = inl_sp \<and> \<not> list_all (\<lambda>c. c = inl_sp) u
      then butlast (tl u) else u)"

subsection \<open>6.5 Autolinks\<close>

definition inl_uri_char :: "scalar \<Rightarrow> bool" where
  "inl_uri_char c = (\<not> ascii_control c \<and> c \<noteq> inl_sp \<and> c \<noteq> inl_lt \<and> c \<noteq> inl_gt)"

definition inl_scheme_char :: "scalar \<Rightarrow> bool" where
  "inl_scheme_char c = (ascii_alnum c \<or> c = scalar_of 43 \<or> c = inl_dot \<or> c = inl_hyphen)"

text \<open>Absolute URI: a scheme of 2 to 32 characters beginning with a letter, a colon,
  then any characters other than controls, space, @{text "<"} and @{text ">"}.\<close>

definition inl_uri :: "source \<Rightarrow> bool" where
  "inl_uri body = (\<exists>sch rest. body = sch @ inl_colon # rest \<and> sch \<noteq> [] \<and>
      ascii_alpha (hd sch) \<and> 2 \<le> length sch \<and> length sch \<le> 32 \<and>
      list_all inl_scheme_char sch \<and> list_all inl_uri_char rest)"

definition inl_local_char :: "scalar \<Rightarrow> bool" where
  "inl_local_char c = (ascii_alnum c \<or> c \<in> set (ascii ''.!#$%&'*+/=?^_`{|}~-''))"

definition inl_dom_label :: "source \<Rightarrow> bool" where
  "inl_dom_label l = (l \<noteq> [] \<and> length l \<le> 63 \<and> ascii_alnum (hd l) \<and>
      ascii_alnum (last l) \<and> list_all (\<lambda>c. ascii_alnum c \<or> c = inl_hyphen) l)"

inductive inl_domain :: "source \<Rightarrow> bool" where
  dom_one: "inl_dom_label l \<Longrightarrow> inl_domain l"
| dom_more: "inl_dom_label l \<Longrightarrow> inl_domain r \<Longrightarrow> inl_domain (l @ inl_dot # r)"

text \<open>Email address: local part, @{text "@"}, then labels separated by dots.\<close>

definition inl_email :: "source \<Rightarrow> bool" where
  "inl_email body = (\<exists>loc dom. body = loc @ inl_at # dom \<and> loc \<noteq> [] \<and>
      list_all inl_local_char loc \<and> inl_domain dom)"

text \<open>@{text "inl_autolink s dest body s'"}: @{text s} starts with @{text "<body>"} and
  @{text s'} follows; @{text dest} is the unescaped link destination.\<close>

definition inl_autolink :: "source \<Rightarrow> source \<Rightarrow> source \<Rightarrow> source \<Rightarrow> bool" where
  "inl_autolink s dest body s' = (s = inl_lt # body @ inl_gt # s' \<and>
      ((inl_uri body \<and> dest = body) \<or> (inl_email body \<and> dest = ascii ''mailto:'' @ body)))"

subsection \<open>6.6 Raw HTML, 2.5 entities, 6.7--6.8 line endings\<close>

text \<open>The shortest prefix accepted as raw HTML is the lexeme; an autolink that begins
  at the same position takes precedence.\<close>

definition inl_html :: "source \<Rightarrow> source \<Rightarrow> source \<Rightarrow> bool" where
  "inl_html s lxm s' = (s = lxm @ s' \<and> inl_shortest spec_html_inline lxm \<and>
      \<not> (\<exists>d b r. inl_autolink s d b r))"

definition inl_entity :: "source \<Rightarrow> source \<Rightarrow> source \<Rightarrow> source \<Rightarrow> bool" where
  "inl_entity s lxm dec s' =
     (s = lxm @ s' \<and> inl_shortest (\<lambda>x. \<exists>d. spec_entity x d) lxm \<and> spec_entity lxm dec)"

text \<open>Two or more spaces immediately before a line ending make a hard break.\<close>

definition inl_hard :: "source \<Rightarrow> bool" where
  "inl_hard h = (2 \<le> length h \<and> drop (length h - 2) h = [inl_sp, inl_sp])"

subsection \<open>The inline judgments\<close>

text \<open>@{text "inl_items nested prev s ps lk rest"}: the text @{text s}, preceded by
  source character @{text prev}, is a sequence of items giving the pieces @{text ps}
  for the delimiter-run algorithm; @{text lk} records whether a link was formed among
  the items; @{text rest} is what remains.  In nested mode (inside the brackets of a
  possible link or image) the sequence stops before the first closing bracket;
  otherwise it runs to the end of the text.  @{text "inl_item prev s ps lk s'"} is one
  item.\<close>

inductive
  inl_items :: "references \<Rightarrow> bool \<Rightarrow> scalar option \<Rightarrow> source \<Rightarrow> spec_piece list \<Rightarrow>
    bool \<Rightarrow> source \<Rightarrow> bool"
  and inl_item :: "references \<Rightarrow> scalar option \<Rightarrow> source \<Rightarrow> spec_piece list \<Rightarrow>
    bool \<Rightarrow> source \<Rightarrow> bool"
  for refs :: references
where
  items_end: "inl_items refs nested prev [] [] False []"
| items_stop: "inl_items refs True prev (inl_rbr # s) [] False (inl_rbr # s)"
| items_step: "s \<noteq> [] \<Longrightarrow> \<not> (nested \<and> hd s = inl_rbr) \<Longrightarrow>
     inl_item refs prev s p1 l1 s1 \<Longrightarrow>
     inl_items refs nested (inl_prev prev s s1) s1 p2 l2 rest \<Longrightarrow>
     inl_items refs nested prev s (p1 @ p2) (l1 \<or> l2) rest"
  (* 6.1 code spans: the closer, if any, is the first backtick string of equal length;
     otherwise the whole opening run is literal *)
| item_code: "inl_code_span s n body s2 \<Longrightarrow>
     inl_item refs prev s [Atom (CodeSpan (inl_code_text body))] False s2"
| item_ticks: "inl_tick_run s n s1 \<Longrightarrow> \<not> (\<exists>body s2. inl_code_span s n body s2) \<Longrightarrow>
     inl_item refs prev s [Atom (Text (replicate n inl_tick))] False s1"
  (* 2.4 backslash escapes; 6.7 backslash hard break *)
| item_escape: "ascii_punct p \<Longrightarrow>
     inl_item refs prev (inl_bslash # p # s1) [Atom (Text [p])] False s1"
| item_bs_break: "inl_item refs prev (inl_bslash # inl_lf # s1) [Atom HardBreak] False
     (dropWhile horizontal s1)"
| item_bs_literal: "s1 = [] \<or> (\<not> ascii_punct (hd s1) \<and> hd s1 \<noteq> inl_lf) \<Longrightarrow>
     inl_item refs prev (inl_bslash # s1) [Atom (Text [inl_bslash])] False s1"
  (* 2.5 entity references *)
| item_entity: "inl_entity s lxm dec s1 \<Longrightarrow>
     inl_item refs prev s [Atom (Text dec)] False s1"
| item_amp: "\<not> (\<exists>lxm dec r. inl_entity (inl_amp # s1) lxm dec r) \<Longrightarrow>
     inl_item refs prev (inl_amp # s1) [Atom (Text [inl_amp])] False s1"
  (* 6.5 autolinks, 6.6 raw HTML; both bind tighter than brackets *)
| item_autolink: "inl_autolink s dest body s1 \<Longrightarrow>
     inl_item refs prev s [Atom (Link (Target dest None) [Text body])] False s1"
| item_html: "inl_html s lxm s1 \<Longrightarrow>
     inl_item refs prev s [Atom (RawInline lxm)] False s1"
| item_lt: "\<not> (\<exists>d b r. inl_autolink (inl_lt # s1) d b r) \<Longrightarrow>
     \<not> (\<exists>lxm r. inl_html (inl_lt # s1) lxm r) \<Longrightarrow>
     inl_item refs prev (inl_lt # s1) [Atom (Text [inl_lt])] False s1"
  (* 6.2 delimiter runs: maximal runs of the same delimiter *)
| item_run: "emph_delim c \<Longrightarrow> 0 < n \<Longrightarrow> s = replicate n c @ s1 \<Longrightarrow>
     (s1 = [] \<or> hd s1 \<noteq> c) \<Longrightarrow> spec_flank prev c (inl_next s1) co cc \<Longrightarrow>
     inl_item refs prev s [Run c n co cc] False s1"
  (* ordinary characters and unmatched punctuation *)
| item_plain: "inl_plain c \<Longrightarrow> inl_item refs prev (c # s1) [Atom (Text [c])] False s1"
| item_bang: "s1 = [] \<or> hd s1 \<noteq> inl_lbr \<Longrightarrow>
     inl_item refs prev (inl_bang # s1) [Atom (Text [inl_bang])] False s1"
| item_rbr: "inl_item refs prev (inl_rbr # s1) [Atom (Text [inl_rbr])] False s1"
  (* 6.7--6.8 hard and soft line breaks: spaces before the line ending and at the start
     of the next line are dropped; other horizontal space is literal; horizontal
     space at the very end of the text is dropped *)
| item_eol: "takeWhile horizontal s = h \<Longrightarrow> dropWhile horizontal s = inl_lf # s1 \<Longrightarrow>
     inl_item refs prev s [Atom (if inl_hard h then HardBreak else SoftBreak)] False
       (dropWhile horizontal s1)"
| item_hspace: "horizontal c \<Longrightarrow> dropWhile horizontal (c # s1) \<noteq> [] \<Longrightarrow>
     hd (dropWhile horizontal (c # s1)) \<noteq> inl_lf \<Longrightarrow>
     inl_item refs prev (c # s1) [Atom (Text [c])] False s1"
| item_htail: "s \<noteq> [] \<Longrightarrow> dropWhile horizontal s = [] \<Longrightarrow> inl_item refs prev s [] False []"
  (* 6.3 links: the group between a bracket and the nearest closing bracket at its
     own level; its text must not contain a link, and a link tail (inline, full,
     collapsed or shortcut) must follow *)
| item_link: "inl_items refs True (Some inl_lbr) s1 pin lk (inl_rbr # after) \<Longrightarrow>
     s1 = raw @ inl_rbr # after \<Longrightarrow> \<not> lk \<Longrightarrow> spec_link_tail refs raw after t s' \<Longrightarrow>
     spec_emphasis pin content \<Longrightarrow>
     inl_item refs prev (inl_lbr # s1) [Atom (Link t content)] True s'"
  (* 6.4 images: not subject to deactivation; a link inside still deactivates earlier
     link openers *)
| item_image: "inl_items refs True (Some inl_lbr) s1 pin lk (inl_rbr # after) \<Longrightarrow>
     s1 = raw @ inl_rbr # after \<Longrightarrow> spec_link_tail refs raw after t s' \<Longrightarrow>
     spec_emphasis pin content \<Longrightarrow>
     inl_item refs prev (inl_bang # inl_lbr # s1) [Atom (Image t content)] lk s'"
  (* failed pairs are literal; their contents stay in the enclosing delimiter list *)
| item_link_fail: "inl_items refs True (Some inl_lbr) s1 pin lk (inl_rbr # after) \<Longrightarrow>
     s1 = raw @ inl_rbr # after \<Longrightarrow> lk \<or> \<not> (\<exists>t s'. spec_link_tail refs raw after t s') \<Longrightarrow>
     inl_item refs prev (inl_lbr # s1)
       ([Atom (Text [inl_lbr])] @ pin @ [Atom (Text [inl_rbr])]) lk after"
| item_image_fail: "inl_items refs True (Some inl_lbr) s1 pin lk (inl_rbr # after) \<Longrightarrow>
     s1 = raw @ inl_rbr # after \<Longrightarrow> \<not> (\<exists>t s'. spec_link_tail refs raw after t s') \<Longrightarrow>
     inl_item refs prev (inl_bang # inl_lbr # s1)
       ([Atom (Text [inl_bang]), Atom (Text [inl_lbr])] @ pin @ [Atom (Text [inl_rbr])]) lk after"
| item_link_open: "inl_items refs True (Some inl_lbr) s1 pin lk [] \<Longrightarrow>
     inl_item refs prev (inl_lbr # s1) (Atom (Text [inl_lbr]) # pin) lk []"
| item_image_open: "inl_items refs True (Some inl_lbr) s1 pin lk [] \<Longrightarrow>
     inl_item refs prev (inl_bang # inl_lbr # s1)
       (Atom (Text [inl_bang]) # Atom (Text [inl_lbr]) # pin) lk []"

subsection \<open>Canonical form and the entry point\<close>

text \<open>Adjacent text nodes are merged so that the parse tree is canonical.\<close>

definition inl_cons :: "inline \<Rightarrow> inline list \<Rightarrow> inline list" where
  "inl_cons x r = (case (x, r) of (Text a, Text b # r') \<Rightarrow> Text (a @ b) # r' | _ \<Rightarrow> x # r)"

primrec inl_norm :: "inline \<Rightarrow> inline" and inl_norms :: "inline list \<Rightarrow> inline list" where
  "inl_norm (Text a) = Text a"
| "inl_norm SoftBreak = SoftBreak"
| "inl_norm HardBreak = HardBreak"
| "inl_norm (CodeSpan a) = CodeSpan a"
| "inl_norm (RawInline a) = RawInline a"
| "inl_norm (Emphasis xs) = Emphasis (inl_norms xs)"
| "inl_norm (Strong xs) = Strong (inl_norms xs)"
| "inl_norm (Link t xs) = Link t (inl_norms xs)"
| "inl_norm (Image t xs) = Image t (inl_norms xs)"
| "inl_norms [] = []"
| "inl_norms (x # xs) = inl_cons (inl_norm x) (inl_norms xs)"

definition spec_inlines :: "references \<Rightarrow> source \<Rightarrow> inline list \<Rightarrow> bool" where
  "spec_inlines refs s out = (\<exists>ps lk out0. inl_items refs False None s ps lk [] \<and>
      spec_emphasis ps out0 \<and> out = inl_norms out0)"

subsection \<open>Consumption of source positions\<close>

text \<open>Even a failed bracket candidate or unmatched delimiter must make
  progress. Count an entire delimiter run as one piece, not as many pieces
  as its eventual contribution to the output.\<close>

lemma inl_html_nonempty: "spec_html_inline xs \<Longrightarrow> xs \<noteq> []"
  by (auto simp: spec_html_inline_def html_open_tag_def html_open_named_def html_closing_tag_def
      html_comment_def html_pi_def html_declaration_def html_cdata_def ascii_def)

lemma inl_entity_nonempty: "spec_entity xs ys \<Longrightarrow> xs \<noteq> []"
  by (cases rule: spec_entity.cases) (auto simp: ascii_def)

lemma inl_item_bounds:
  "inl_items refs nest prev s ps link rest \<Longrightarrow> length ps + length rest \<le> length s"
  "inl_item refs p u qs flag suffix \<Longrightarrow>
    length suffix < length u \<and> length qs + length suffix \<le> length u"
proof (induction rule: inl_items_inl_item.inducts)
  case (item_html s lxm s' prev)
  then have "lxm \<noteq> []" "s = lxm @ s'"
    by (auto simp: inl_html_def inl_shortest_def dest: inl_html_nonempty)
  then show ?case by (cases lxm) auto
next
  case (item_entity s lxm dec s' prev)
  then have "lxm \<noteq> []" "s = lxm @ s'"
    by (auto simp: inl_entity_def dest: inl_entity_nonempty)
  then show ?case by (cases lxm) auto
next
  case (item_eol s h s' prev)
  then have "length (inl_lf # s') \<le> length s" using length_dropWhile_le[of horizontal s] by simp
  with length_dropWhile_le[of horizontal s'] show ?case by (simp only: list.size; linarith)
next
  case (item_bs_break prev s')
  with length_dropWhile_le[of horizontal s'] show ?case by simp
next
  case (item_htail s prev)
  then show ?case by (cases s) auto
qed (auto simp: inl_code_span_def inl_tick_run_def inl_autolink_def
         dest!: spec_link_tail_length; linarith)+

end
