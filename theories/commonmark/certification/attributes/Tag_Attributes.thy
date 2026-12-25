theory Tag_Attributes
  imports CommonMark_Syntax.Character_Attributes
begin

section \<open>Attribute summaries: raw HTML scanners (CommonMark 4.6 and 6.6)\<close>

text \<open>Each successful HTML attribute identifies a prefix of its
  input deterministically and returns the unconsumed remainder. Inline
  tags are scanned in one pass: a tag name, a loop over attributes, optional
  whitespace, an optional slash and a closing bracket. Raw text terminated by
  a marker is scanned for the first marker occurrence. All helper names are
  prefixed @{text "hx_"}.\<close>

subsection \<open>Characters and small helpers\<close>

rtg_attribute hx_ch :: "char \<Rightarrow> scalar" where \<open>
  HxCh(c) ::= scalar_of (of_char c)
\<close>

rtg_terminals scalar where \<open>
  hx_lt ::= hx_ch (CHR ''<'')
| hx_gt ::= hx_ch (CHR ''>'')
| hx_slash ::= hx_ch (CHR ''/'')
| hx_bang ::= hx_ch (CHR ''!'')
| hx_quest ::= hx_ch (CHR ''?'')
| hx_eq ::= hx_ch (CHR ''='')
| hx_lf ::= hx_ch (CHR 0x0A)
| hx_sq ::= hx_ch (CHR 0x27)
| hx_dq ::= hx_ch (CHR 0x22)
\<close>

lemma hx_ch_point [simp]: "point (hx_ch c) = (of_char c :: nat)"
proof -
  have "(of_char c :: nat) < 256" using nat_of_char_less_256[of c] by simp
  then have "(of_char c :: nat) < 55296" by linarith
  then show ?thesis by (simp add: hx_ch_def point_scalar_of scalar_valid_def)
qed

lemma hx_ch_inj [simp]: "(hx_ch a = hx_ch b) = (a = b)"
  by (metis hx_ch_point inj_of_char injD)

lemma hx_lf_not_horizontal [simp]: "\<not> horizontal hx_lf"
  by (simp add: horizontal_def hx_lf_def hx_ch_def point_scalar_of scalar_valid_def)

lemma ascii_hx [simp]:
  "ascii ''<'' = [hx_lt]" "ascii ''>'' = [hx_gt]" "ascii ''/'' = [hx_slash]"
  "ascii ''='' = [hx_eq]" "ascii ''?'' = [hx_quest]" "ascii ''!'' = [hx_bang]"
  by (simp_all add: ascii_def hx_lt_def hx_gt_def hx_slash_def hx_eq_def hx_quest_def
      hx_bang_def hx_ch_def)

rtg_attribute hx_lower :: "scalar \<Rightarrow> scalar" where \<open>
  HxLower(c) ::=
    choose {
      65 \<le> point c \<and> point c \<le> 90 => scalar_of (point c + 32)
    | _ => c
    }
\<close>

rtg_attribute hx_prefix :: "source \<Rightarrow> source \<Rightarrow> bool" where \<open>
  Prefix(pat, xs) ::= take (length pat) xs = pat
\<close>

text \<open>First occurrence of a marker; returns the input following it.\<close>

rtg_cases hx_find :: "source \<Rightarrow> source \<Rightarrow> source option" where \<open>
  hx_find(pat, []) ::=
    choose {
      pat = [] => Some []
    | _ => None
    }
| hx_find(pat, x # ys) ::=
    choose {
      hx_prefix pat (x # ys) => Some (drop (length pat) (x # ys))
    | _ => hx_find pat ys
    }
\<close>

rtg_attribute hx_has :: "source \<Rightarrow> source \<Rightarrow> bool" where \<open>
  HxHas(pat, xs) ::=
    match(hx_find pat xs) {
      None => False
    | Some _ => True
    }
\<close>

subsection \<open>Whitespace, names and attribute values\<close>

text \<open>Optional whitespace: spaces and tabs, at most one line feed, then
  spaces and tabs. Returns the remainder after the longest such prefix.\<close>

rtg_attribute hx_ows :: "source \<Rightarrow> source" where \<open>
  OptionalWhitespace(xs) ::=
    match(dropWhile horizontal xs) {
      [] => []
    | c # r =>
        choose {
          c = hx_lf => dropWhile horizontal r
        | _ => c # r
        }
    }
\<close>

rtg_attribute hx_tagch :: "scalar \<Rightarrow> bool" where \<open>
  HxTagch(c) ::= ascii_alnum c \<or> c = hx_ch (CHR ''-'')
\<close>

rtg_attribute hx_attr0 :: "scalar \<Rightarrow> bool" where \<open>
  HxAttr0(c) ::= ascii_alpha c \<or> c = hx_ch (CHR ''_'') \<or> c = hx_ch (CHR '':'')
\<close>

rtg_attribute hx_attrch :: "scalar \<Rightarrow> bool" where \<open>
  HxAttrch(c) ::=
    ascii_alnum c \<or> c = hx_ch (CHR ''_'') \<or> c = hx_ch (CHR ''.'') \<or>
          c = hx_ch (CHR '':'') \<or> c = hx_ch (CHR ''-'')
\<close>

rtg_attribute hx_unq :: "scalar \<Rightarrow> bool" where \<open>
  HxUnq(c) ::=
    \<not> horizontal c \<and> c \<noteq> hx_lf \<and> c \<noteq> hx_dq \<and> c
      \<noteq> hx_sq \<and> c \<noteq> hx_eq \<and> c \<noteq> hx_lt \<and> c
      \<noteq> hx_gt \<and> c \<noteq> hx_ch (CHR 0x60)
\<close>

text \<open>An attribute value: quoted (up to the first matching quote) or a
  nonempty unquoted run.\<close>

rtg_attribute hx_value :: "source \<Rightarrow> source option" where \<open>
  AttributeValue(xs) ::=
    match(xs) {
      [] => None
    | c # r =>
        choose {
          c = hx_sq \<or> c = hx_dq =>
            match(dropWhile (\<lambda>d. d \<noteq> c) r) {
              [] => None
            | _ # r' => Some r'
            }
        | _ =>
            from (dropWhile hx_unq xs) as (r') {
              choose {
                length r' < length xs => Some r'
              | _ => None
              }
            }
        }
    }
\<close>

subsection \<open>Attribute loop\<close>

datatype hx_step = HxStop | HxFail | HxNext source

text \<open>After an attribute name: an optional @{text "= value"} part. The
  whitespace before the equals sign is not consumed unless the equals sign
  is there.\<close>

rtg_attribute hx_attr_val :: "source \<Rightarrow> hx_step" where \<open>
  OptionalValue(r3) ::=
    match(hx_ows r3) {
      [] => HxNext r3
    | d # r5 =>
        choose {
          d = hx_eq =>
            match(hx_value (hx_ows r5)) {
              None => HxFail
            | Some r6 => HxNext r6
            }
        | _ => HxNext r3
        }
    }
\<close>

text \<open>One attribute: mandatory whitespace, a name, then the optional value.\<close>

rtg_attribute hx_attr_step :: "source \<Rightarrow> hx_step" where \<open>
  Attribute(xs) ::=
    match(hx_ows xs) {
      [] => HxStop
    | c # r2 =>
        choose {
          length (c # r2) < length xs \<and> hx_attr0 c => hx_attr_val (dropWhile hx_attrch r2)
        | _ => HxStop
        }
    }
\<close>

lemma hx_ows_length: "length (hx_ows xs) \<le> length xs"
proof (cases "dropWhile horizontal xs")
  case Nil
  then show ?thesis by (simp add: hx_ows_def Nil)
next
  case (Cons c r)
  have a: "length (c # r) \<le> length xs"
    using length_dropWhile_le[of horizontal xs] Cons by simp
  have b: "length (dropWhile horizontal r) \<le> length r" by (rule length_dropWhile_le)
  from Cons a b show ?thesis by (auto simp: hx_ows_def split: if_splits)
qed

lemma hx_value_length: "hx_value xs = Some r \<Longrightarrow> length r < length xs"
proof (cases xs)
  case Nil
  then show "hx_value xs = Some r \<Longrightarrow> ?thesis" by (simp add: hx_value_def)
next
  case (Cons c rest)
  assume h: "hx_value xs = Some r"
  show ?thesis
  proof (cases "c = hx_sq \<or> c = hx_dq")
    case True
    then show ?thesis
    proof (cases "dropWhile (\<lambda>d. d \<noteq> c) rest")
      case Nil
      with True Cons h show ?thesis by (simp add: hx_value_def)
    next
      case (Cons y ys)
      have "length (dropWhile (\<lambda>d. d \<noteq> c) rest) \<le> length rest" by (rule length_dropWhile_le)
      with True \<open>xs = c # rest\<close> h Cons show ?thesis by (simp add: hx_value_def)
    qed
  next
    case False
    with h Cons show ?thesis by (simp add: hx_value_def split: if_splits)
  qed
qed

lemma hx_attr_step_length: "hx_attr_step xs = HxNext r \<Longrightarrow> length r < length xs"
proof -
  assume h: "hx_attr_step xs = HxNext r"
  show ?thesis
  proof (cases "hx_ows xs")
    case Nil
    with h show ?thesis by (simp add: hx_attr_step_def)
  next
    case (Cons c r2)
    note C = Cons
    from h C have a: "length (c # r2) < length xs" and b: "hx_attr0 c"
      and v: "hx_attr_val (dropWhile hx_attrch r2) = HxNext r"
      by (auto simp: hx_attr_step_def split: if_splits)
    have d: "length (dropWhile hx_attrch r2) \<le> length r2" by (rule length_dropWhile_le)
    show ?thesis
    proof (cases "hx_ows (dropWhile hx_attrch r2)")
      case Nil
      with v have "r = dropWhile hx_attrch r2" by (simp add: hx_attr_val_def)
      with a d show ?thesis by simp
    next
      case (Cons e r5)
      have o: "length (e # r5) \<le> length (dropWhile hx_attrch r2)"
        using hx_ows_length[of "dropWhile hx_attrch r2"] Cons by simp
      show ?thesis
      proof (cases "e = hx_eq")
        case True
        with v Cons obtain r6 where "hx_value (hx_ows r5) = Some r6" "r = r6"
          by (auto simp: hx_attr_val_def split: option.splits)
        moreover from this have "length r6 < length (hx_ows r5)" by (simp add: hx_value_length)
        moreover have "length (hx_ows r5) \<le> length r5" by (rule hx_ows_length)
        ultimately show ?thesis using a d o by simp
      next
        case False
        with v Cons have "r = dropWhile hx_attrch r2" by (simp add: hx_attr_val_def)
        with a d show ?thesis by simp
      qed
    qed
  qed
qed

rtg_recursive hx_attrs :: "source \<Rightarrow> source option" where \<open>
  hx_attrs(xs) ::=
    match(hx_attr_step xs) {
      HxStop => Some xs
    | HxFail => None
    | HxNext r => hx_attrs r
    }
\<close>
  by pat_completeness auto
termination
  by (relation "measure length") (auto simp: hx_attr_step_length)

declare hx_attrs.simps [simp del]

subsection \<open>Tag scanners\<close>

text \<open>After the attributes and optional whitespace: an optional slash and the
  closing bracket.\<close>

rtg_attribute hx_tail :: "source \<Rightarrow> source option" where \<open>
  TagEnd(r) ::=
    match(r) {
      [] => None
    | c # r' =>
        choose {
          c = hx_gt => Some r'
        | c = hx_slash =>
            match(r') {
              d # r'' =>
                choose {
                  d = hx_gt => Some r''
                | _ => None
                }
            | [] => None
            }
        | _ => None
        }
    }
\<close>

text \<open>Open tag. Input must start at the opening angle bracket.\<close>

rtg_attribute hx_open :: "source \<Rightarrow> source option" where \<open>
  OpenTag(xs) ::=
    match(xs) {
      c # d # r =>
        choose {
          c = hx_lt \<and> ascii_alpha d =>
            match(hx_attrs (dropWhile hx_tagch r)) {
              None => None
            | Some r1 => hx_tail (hx_ows r1)
            }
        | _ => None
        }
    | _ => None
    }
\<close>

text \<open>The tag name of the open tag at the start of the input.\<close>

rtg_attribute hx_open_name :: "source \<Rightarrow> source" where \<open>
  HxOpenName(xs) ::=
    match(xs) {
      _ # d # r => d # takeWhile hx_tagch r
    | _ => []
    }
\<close>

rtg_attribute hx_close :: "source \<Rightarrow> source option" where \<open>
  CloseTag(xs) ::=
    match(xs) {
      c # s # d # r =>
        choose {
          c = hx_lt \<and> s = hx_slash \<and> ascii_alpha d =>
            match(hx_ows (dropWhile hx_tagch r)) {
              e # r' =>
                choose {
                  e = hx_gt => Some r'
                | _ => None
                }
            | [] => None
            }
        | _ => None
        }
    | _ => None
    }
\<close>

rtg_attribute hx_comment :: "source \<Rightarrow> source option" where \<open>
  HTMLComment(xs) ::=
    choose {
      hx_prefix (ascii ''<!-->'') xs => Some (drop 5 xs)
    | hx_prefix (ascii ''<!--->'') xs => Some (drop 6 xs)
    | hx_prefix (ascii ''<!--'') xs => hx_find (ascii ''-->'') (drop 4 xs)
    | _ => None
    }
\<close>

rtg_attribute hx_pi :: "source \<Rightarrow> source option" where \<open>
  HTMLProcessingInstruction(xs) ::=
    choose {
      hx_prefix (ascii ''<?'') xs => hx_find (ascii ''?>'') (drop 2 xs)
    | _ => None
    }
\<close>

rtg_attribute hx_cdata :: "source \<Rightarrow> source option" where \<open>
  HTMLCData(xs) ::=
    choose {
      hx_prefix (ascii ''<![CDATA['') xs => hx_find (ascii '']]>'') (drop 9 xs)
    | _ => None
    }
\<close>

rtg_attribute hx_decl :: "source \<Rightarrow> source option" where \<open>
  HTMLDeclaration(xs) ::=
    match(xs) {
      c # b # d # r =>
        choose {
          c = hx_lt \<and> b = hx_bang \<and> ascii_alpha d =>
            match(dropWhile (\<lambda>e. e \<noteq> hx_gt) r) {
              [] => None
            | _ # r' => Some r'
            }
        | _ => None
        }
    | _ => None
    }
\<close>

subsection \<open>Inline lexeme\<close>

text \<open>The kind of lexeme is fixed by at most the first nine scalars.\<close>

rtg_attribute hx_lexeme_end :: "source \<Rightarrow> source option" where \<open>
  HTMLLexeme(xs) ::=
    match(xs) {
      c # d # _ =>
        choose {
          c \<noteq> hx_lt => None
        | ascii_alpha d => hx_open xs
        | d = hx_slash => hx_close xs
        | d = hx_quest => hx_pi xs
        | d = hx_bang =>
            choose {
              hx_prefix (ascii ''<![CDATA['') xs => hx_cdata xs
            | hx_prefix (ascii ''<!--'') xs => hx_comment xs
            | _ => hx_decl xs
            }
        | _ => None
        }
    | _ => None
    }
\<close>

text \<open>@{text "html_token xs"}: the shortest raw HTML lexeme at the start of
  the input together with the remainder, or @{text None}.\<close>

rtg_attribute html_token :: "source \<Rightarrow> (source \<times> source) option" where \<open>
  InlineHTML(xs) ::=
    match(hx_lexeme_end xs) {
      None => None
    | Some r => Some (take (length xs - length r) xs, drop (length xs - length r) xs)
    }
\<close>

subsection \<open>Block start and end conditions\<close>

rtg_attribute hx_block_names :: "string list" where \<open>
  BlockTagNames ::=
    [''address'', ''article'', ''aside'', ''base'', ''basefont'',
    ''blockquote'', ''body'', ''caption'', ''center'', ''col'', ''colgroup'', ''dd'',
    ''details'', ''dialog'', ''dir'', ''div'', ''dl'', ''dt'', ''fieldset'', ''figcaption'',
    ''figure'', ''footer'', ''form'', ''frame'', ''frameset'', ''h1'', ''h2'', ''h3'', ''h4'',
    ''h5'', ''h6'', ''head'', ''header'', ''hr'', ''html'', ''iframe'', ''legend'', ''li'',
    ''link'', ''main'', ''menu'', ''menuitem'', ''nav'', ''noframes'', ''ol'', ''optgroup'',
    ''option'', ''p'', ''param'', ''search'', ''section'', ''summary'', ''table'', ''tbody'',
    ''td'', ''tfoot'', ''th'', ''thead'', ''title'', ''tr'', ''track'', ''ul'']
\<close>

rtg_attribute hx_raw_names :: "string list" where \<open>
  RawTagNames ::=
    [''pre'', ''script'', ''style'', ''textarea'']
\<close>

text \<open>Some name from the table (compared without ASCII case) starts the
  input and the remainder satisfies the follow-up test.\<close>

rtg_attribute hx_name_then :: "string list \<Rightarrow> (source \<Rightarrow> bool) \<Rightarrow> source \<Rightarrow> bool" where \<open>
  NameFollowedBy(names, P, xs) ::=
    list_ex (\<lambda>s. map hx_lower (take (length s) xs) = ascii s \<and> P (drop
      (length s) xs)) names
\<close>

rtg_attribute hx_name_raw :: "source \<Rightarrow> bool" where \<open>
  HxNameRaw(nm) ::= list_ex (\<lambda>s. map hx_lower nm = ascii s) hx_raw_names
\<close>

rtg_attribute hx_follow1 :: "source \<Rightarrow> bool" where \<open>
  HxFollow1(r) ::=
    match(r) {
      [] => True
    | d # _ => horizontal d \<or> d = hx_gt
    }
\<close>

rtg_attribute hx_follow6 :: "source \<Rightarrow> bool" where \<open>
  HxFollow6(r) ::= hx_follow1 r \<or> hx_prefix (ascii ''/>'') r
\<close>

rtg_attribute hx_c1 :: "source \<Rightarrow> bool" where \<open>
  RawTag(l) ::=
    match(l) {
      c # r => c = hx_lt \<and> hx_name_then hx_raw_names hx_follow1 r
    | [] => False
    }
\<close>

rtg_attribute hx_c2 :: "source \<Rightarrow> bool" where \<open>
  Comment(l) ::= hx_prefix (ascii ''<!--'') l
\<close>

rtg_attribute hx_c3 :: "source \<Rightarrow> bool" where \<open>
  ProcessingInstruction(l) ::= hx_prefix (ascii ''<?'') l
\<close>

rtg_attribute hx_c4 :: "source \<Rightarrow> bool" where \<open>
  Declaration(l) ::=
    match(l) {
      c # b # d # _ => c = hx_lt \<and> b = hx_bang \<and> ascii_alpha d
    | _ => False
    }
\<close>

rtg_attribute hx_c5 :: "source \<Rightarrow> bool" where \<open>
  CData(l) ::= hx_prefix (ascii ''<![CDATA['') l
\<close>

rtg_attribute hx_c6 :: "source \<Rightarrow> bool" where \<open>
  BlockTag(l) ::=
    match(l) {
      [] => False
    | c # r =>
        c = hx_lt \<and> (hx_name_then hx_block_names hx_follow6 r \<or> (case r
          of s # r' \<Rightarrow> s = hx_slash \<and> hx_name_then hx_block_names
          hx_follow6 r' | [] \<Rightarrow> False))
    }
\<close>

rtg_attribute hx_c7 :: "source \<Rightarrow> bool" where \<open>
  CompleteTag(l) ::=
    (case hx_open l of Some r \<Rightarrow> list_all horizontal r
      \<and> \<not> hx_name_raw (hx_open_name l) | None \<Rightarrow>
      False) \<or> (case hx_close l of Some r \<Rightarrow> list_all
      horizontal r | None \<Rightarrow> False)
\<close>

text \<open>@{text "html_start l"}: the type 1 to 7 of the first matching start
  condition for a line whose initial indentation has been removed.\<close>

rtg_attribute html_start :: "source \<Rightarrow> nat option" where \<open>
  HTMLBlock(l) ::=
    choose {
      RawTag: hx_c1 l => Some 1
    | Comment: hx_c2 l => Some 2
    | ProcessingInstruction: hx_c3 l => Some 3
    | Declaration: hx_c4 l => Some 4
    | CData: hx_c5 l => Some 5
    | BlockTag: hx_c6 l => Some 6
    | CompleteTag: hx_c7 l => Some 7
    | _ => None
    }
\<close>

text \<open>A closing tag @{text "</raw>"} of a raw-text element occurs somewhere.\<close>

rtg_cases hx_end1 :: "source \<Rightarrow> bool" where \<open>
  hx_end1([]) ::= False
| hx_end1(x # ys) ::=
    (hx_prefix (ascii ''</'') (x # ys) \<and>
           list_ex (\<lambda>s. map hx_lower (take (length s) (drop 2 (x # ys))) = ascii s \<and>
                        hx_prefix (ascii ''>'') (drop (2 + length s) (x # ys))) hx_raw_names)
          \<or> hx_end1 ys
\<close>

text \<open>@{text "html_end n l"}: whether the line @{text l} ends an HTML block of
  type @{text n}.\<close>

rtg_attribute html_end :: "nat \<Rightarrow> source \<Rightarrow> bool" where \<open>
  HTMLBlockEnd(n, l) ::=
    choose {
      n = 1 => hx_end1 l
    | n = 2 => hx_has (ascii ''-->'') l
    | n = 3 => hx_has (ascii ''?>'') l
    | n = 4 => hx_has (ascii ''>'') l
    | n = 5 => hx_has (ascii '']]>'') l
    | n = 6 \<or> n = 7 => list_all horizontal l
    | _ => False
    }
\<close>

subsection \<open>Consumption for the inline caller\<close>

text \<open>A successful lexeme is a nonempty prefix, so the remainder is strictly
  shorter; the inline scanner may therefore continue on the remainder.\<close>

lemma hx_prefix_length: "hx_prefix pat xs \<Longrightarrow> length pat \<le> length xs"
proof -
  assume h: "hx_prefix pat xs"
  have "length (take (length pat) xs) = length pat" using h unfolding hx_prefix_def by simp
  then show ?thesis by simp
qed

lemma hx_find_length:
  "hx_find pat xs = Some r \<Longrightarrow> pat \<noteq> [] \<Longrightarrow> length r < length xs"
proof (induction xs)
  case Nil
  then show ?case by simp
next
  case (Cons x ys)
  show ?case
  proof (cases "hx_prefix pat (x # ys)")
    case True
    with Cons show ?thesis by auto
  next
    case False
    with Cons show ?thesis by simp
  qed
qed

lemma hx_attrs_length: "hx_attrs xs = Some r \<Longrightarrow> length r \<le> length xs"
proof (induction xs rule: hx_attrs.induct)
  case (1 xs)
  show ?case
  proof (cases "hx_attr_step xs")
    case HxStop
    with 1 show ?thesis by (simp add: hx_attrs.simps[of xs])
  next
    case HxFail
    with 1 show ?thesis by (simp add: hx_attrs.simps[of xs])
  next
    case (HxNext r')
    with 1 have "hx_attrs r' = Some r" by (simp add: hx_attrs.simps[of xs])
    with 1 HxNext have "length r \<le> length r'" by simp
    moreover from HxNext have "length r' < length xs" by (rule hx_attr_step_length)
    ultimately show ?thesis by simp
  qed
qed

lemma hx_tail_length: "hx_tail r = Some r' \<Longrightarrow> length r' < length r"
  by (auto simp: hx_tail_def split: list.splits if_splits)

lemma hx_open_length: "hx_open xs = Some r \<Longrightarrow> length r < length xs"
proof -
  assume h: "hx_open xs = Some r"
  then obtain c d rest where xs: "xs = c # d # rest"
    by (auto simp: hx_open_def split: list.splits)
  with h obtain r1 where r1: "hx_attrs (dropWhile hx_tagch rest) = Some r1"
    and t: "hx_tail (hx_ows r1) = Some r"
    by (auto simp: hx_open_def split: if_splits option.splits)
  have "length r < length (hx_ows r1)" using t by (rule hx_tail_length)
  also have "\<dots> \<le> length r1" by (rule hx_ows_length)
  also have "\<dots> \<le> length (dropWhile hx_tagch rest)" using r1 by (rule hx_attrs_length)
  also have "\<dots> \<le> length rest" by (rule length_dropWhile_le)
  finally show ?thesis using xs by simp
qed

lemma hx_close_length: "hx_close xs = Some r \<Longrightarrow> length r < length xs"
proof -
  assume h: "hx_close xs = Some r"
  then obtain c s d rest where xs: "xs = c # s # d # rest"
    by (auto simp: hx_close_def split: list.splits)
  with h obtain e where e: "hx_ows (dropWhile hx_tagch rest) = e # r"
    by (auto simp: hx_close_def split: if_splits list.splits)
  have "length (e # r) \<le> length (dropWhile hx_tagch rest)"
    using hx_ows_length[of "dropWhile hx_tagch rest"] e by simp
  also have "\<dots> \<le> length rest" by (rule length_dropWhile_le)
  finally show ?thesis using xs by simp
qed

lemma hx_comment_length: "hx_comment xs = Some r \<Longrightarrow> length r < length xs"
proof -
  assume h: "hx_comment xs = Some r"
  show ?thesis
  proof (cases "hx_prefix (ascii ''<!-->'') xs")
    case True
    then have "r = drop 5 xs" "5 \<le> length xs" using h hx_prefix_length[OF True]
      by (simp_all add: hx_comment_def ascii_def)
    then show ?thesis by simp
  next
    case F1: False
    show ?thesis
    proof (cases "hx_prefix (ascii ''<!--->'') xs")
      case True
      then have "r = drop 6 xs" "6 \<le> length xs" using h F1 hx_prefix_length[OF True]
        by (simp_all add: hx_comment_def ascii_def)
      then show ?thesis by simp
    next
      case F2: False
      show ?thesis
      proof (cases "hx_prefix (ascii ''<!--'') xs")
        case True
        with h F1 F2 have "hx_find (ascii ''-->'') (drop 4 xs) = Some r"
          by (simp add: hx_comment_def)
        from hx_find_length[OF this] show ?thesis by (simp add: ascii_def)
      next
        case False
        with h F1 F2 show ?thesis by (simp add: hx_comment_def)
      qed
    qed
  qed
qed

lemma hx_pi_length: "hx_pi xs = Some r \<Longrightarrow> length r < length xs"
  using hx_find_length[of "ascii ''?>''" "drop 2 xs" r]
  by (auto simp: hx_pi_def ascii_def split: if_splits)

lemma hx_cdata_length: "hx_cdata xs = Some r \<Longrightarrow> length r < length xs"
  using hx_find_length[of "ascii '']]>''" "drop 9 xs" r]
  by (auto simp: hx_cdata_def ascii_def split: if_splits)

lemma hx_decl_length: "hx_decl xs = Some r \<Longrightarrow> length r < length xs"
proof -
  assume h: "hx_decl xs = Some r"
  then obtain c b d rest y where xs: "xs = c # b # d # rest"
    and w: "dropWhile (\<lambda>e. e \<noteq> hx_gt) rest = y # r"
    by (auto simp: hx_decl_def split: list.splits if_splits)
  have "length (y # r) \<le> length rest"
    using length_dropWhile_le[of "\<lambda>e. e \<noteq> hx_gt" rest] w by simp
  with xs show ?thesis by simp
qed

lemma hx_lexeme_end_length:
  "hx_lexeme_end xs = Some r \<Longrightarrow> length r < length xs"
  by (auto simp: hx_lexeme_end_def split: list.splits if_splits
      dest: hx_open_length hx_close_length hx_pi_length hx_cdata_length hx_comment_length
        hx_decl_length)

text \<open>Consumption lemma for the inline caller: the lexeme is a nonempty prefix
  and the remainder is strictly shorter than the input.\<close>

lemma html_token_consumes:
  assumes "html_token xs = Some (lxm, r)"
  shows "xs = lxm @ r" "lxm \<noteq> []" "length r < length xs"
proof -
  from assms obtain r' where e: "hx_lexeme_end xs = Some r'"
    and l: "lxm = take (length xs - length r') xs" and r: "r = drop (length xs - length r') xs"
    by (auto simp: html_token_def split: option.splits)
  have lt: "length r' < length xs" using e by (rule hx_lexeme_end_length)
  from l r show "xs = lxm @ r" by simp
  have ne: "xs \<noteq> []" using lt by auto
  from l lt ne show "lxm \<noteq> []" by simp
  from r lt show "length r < length xs" by simp
qed

end
