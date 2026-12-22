theory Tag_Attributes
  imports CM_Syntax.Vocabulary
begin

section \<open>Attribute summaries: raw HTML scanners (CommonMark 4.6 and 6.6)\<close>

text \<open>Each successful HTML attribute identifies a prefix of its
  input deterministically and returns the unconsumed remainder. Inline
  tags are scanned in one pass: a tag name, a loop over attributes, optional
  whitespace, an optional slash and a closing bracket. Raw text terminated by
  a marker is scanned for the first marker occurrence. All helper names are
  prefixed @{text "hx_"}.\<close>

subsection \<open>Characters and small helpers\<close>

definition hx_ch :: "char \<Rightarrow> scalar" where
  "hx_ch c = scalar_of (of_char c)"

definition hx_lt :: scalar where "hx_lt = hx_ch (CHR ''<'')"
definition hx_gt :: scalar where "hx_gt = hx_ch (CHR ''>'')"
definition hx_slash :: scalar where "hx_slash = hx_ch (CHR ''/'')"
definition hx_bang :: scalar where "hx_bang = hx_ch (CHR ''!'')"
definition hx_quest :: scalar where "hx_quest = hx_ch (CHR ''?'')"
definition hx_eq :: scalar where "hx_eq = hx_ch (CHR ''='')"
definition hx_lf :: scalar where "hx_lf = hx_ch (CHR 0x0A)"
definition hx_sq :: scalar where "hx_sq = hx_ch (CHR 0x27)"
definition hx_dq :: scalar where "hx_dq = hx_ch (CHR 0x22)"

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

definition hx_lower :: "scalar \<Rightarrow> scalar" where
  "hx_lower c = (if 65 \<le> point c \<and> point c \<le> 90 then scalar_of (point c + 32) else c)"

definition hx_prefix :: "source \<Rightarrow> source \<Rightarrow> bool" where
  "hx_prefix pat xs = (take (length pat) xs = pat)"

text \<open>First occurrence of a marker; returns the input following it.\<close>

fun hx_find :: "source \<Rightarrow> source \<Rightarrow> source option" where
  "hx_find pat [] = (if pat = [] then Some [] else None)"
| "hx_find pat (x # ys) =
     (if hx_prefix pat (x # ys) then Some (drop (length pat) (x # ys)) else hx_find pat ys)"

definition hx_has :: "source \<Rightarrow> source \<Rightarrow> bool" where
  "hx_has pat xs = (case hx_find pat xs of None \<Rightarrow> False | Some _ \<Rightarrow> True)"

subsection \<open>Whitespace, names and attribute values\<close>

text \<open>Optional whitespace: spaces and tabs, at most one line feed, then
  spaces and tabs. Returns the remainder after the longest such prefix.\<close>

definition hx_ows :: "source \<Rightarrow> source" where
  "hx_ows xs = (case dropWhile horizontal xs of
      [] \<Rightarrow> []
    | c # r \<Rightarrow> if c = hx_lf then dropWhile horizontal r else c # r)"

definition hx_tagch :: "scalar \<Rightarrow> bool" where
  "hx_tagch c = (ascii_alnum c \<or> c = hx_ch (CHR ''-''))"

definition hx_attr0 :: "scalar \<Rightarrow> bool" where
  "hx_attr0 c = (ascii_alpha c \<or> c = hx_ch (CHR ''_'') \<or> c = hx_ch (CHR '':''))"

definition hx_attrch :: "scalar \<Rightarrow> bool" where
  "hx_attrch c = (ascii_alnum c \<or> c = hx_ch (CHR ''_'') \<or> c = hx_ch (CHR ''.'') \<or>
      c = hx_ch (CHR '':'') \<or> c = hx_ch (CHR ''-''))"

definition hx_unq :: "scalar \<Rightarrow> bool" where
  "hx_unq c = (\<not> horizontal c \<and> c \<noteq> hx_lf \<and> c \<noteq> hx_dq \<and> c \<noteq> hx_sq \<and> c \<noteq> hx_eq \<and>
      c \<noteq> hx_lt \<and> c \<noteq> hx_gt \<and> c \<noteq> hx_ch (CHR 0x60))"

text \<open>An attribute value: quoted (up to the first matching quote) or a
  nonempty unquoted run.\<close>

definition hx_value :: "source \<Rightarrow> source option" where
  "hx_value xs = (case xs of
      [] \<Rightarrow> None
    | c # r \<Rightarrow>
        if c = hx_sq \<or> c = hx_dq then
          (case dropWhile (\<lambda>d. d \<noteq> c) r of [] \<Rightarrow> None | _ # r' \<Rightarrow> Some r')
        else
          (case dropWhile hx_unq xs of
             r' \<Rightarrow> if length r' < length xs then Some r' else None))"

subsection \<open>Attribute loop\<close>

datatype hx_step = HxStop | HxFail | HxNext source

text \<open>After an attribute name: an optional @{text "= value"} part. The
  whitespace before the equals sign is not consumed unless the equals sign
  is there.\<close>

definition hx_attr_val :: "source \<Rightarrow> hx_step" where
  "hx_attr_val r3 = (case hx_ows r3 of
      [] \<Rightarrow> HxNext r3
    | d # r5 \<Rightarrow>
        if d = hx_eq then
          (case hx_value (hx_ows r5) of None \<Rightarrow> HxFail | Some r6 \<Rightarrow> HxNext r6)
        else HxNext r3)"

text \<open>One attribute: mandatory whitespace, a name, then the optional value.\<close>

definition hx_attr_step :: "source \<Rightarrow> hx_step" where
  "hx_attr_step xs = (case hx_ows xs of
      [] \<Rightarrow> HxStop
    | c # r2 \<Rightarrow>
        if length (c # r2) < length xs \<and> hx_attr0 c
        then hx_attr_val (dropWhile hx_attrch r2)
        else HxStop)"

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

function hx_attrs :: "source \<Rightarrow> source option" where
  "hx_attrs xs = (case hx_attr_step xs of
      HxStop \<Rightarrow> Some xs
    | HxFail \<Rightarrow> None
    | HxNext r \<Rightarrow> hx_attrs r)"
  by pat_completeness auto
termination
  by (relation "measure length") (auto simp: hx_attr_step_length)

declare hx_attrs.simps [simp del]

subsection \<open>Tag scanners\<close>

text \<open>After the attributes and optional whitespace: an optional slash and the
  closing bracket.\<close>

definition hx_tail :: "source \<Rightarrow> source option" where
  "hx_tail r = (case r of
      [] \<Rightarrow> None
    | c # r' \<Rightarrow>
        if c = hx_gt then Some r'
        else if c = hx_slash then (case r' of d # r'' \<Rightarrow> if d = hx_gt then Some r'' else None | [] \<Rightarrow> None)
        else None)"

text \<open>Open tag. Input must start at the opening angle bracket.\<close>

definition hx_open :: "source \<Rightarrow> source option" where
  "hx_open xs = (case xs of
      c # d # r \<Rightarrow>
        if c = hx_lt \<and> ascii_alpha d then
          (case hx_attrs (dropWhile hx_tagch r) of
             None \<Rightarrow> None
           | Some r1 \<Rightarrow> hx_tail (hx_ows r1))
        else None
    | _ \<Rightarrow> None)"

text \<open>The tag name of the open tag at the start of the input.\<close>

definition hx_open_name :: "source \<Rightarrow> source" where
  "hx_open_name xs = (case xs of _ # d # r \<Rightarrow> d # takeWhile hx_tagch r | _ \<Rightarrow> [])"

definition hx_close :: "source \<Rightarrow> source option" where
  "hx_close xs = (case xs of
      c # s # d # r \<Rightarrow>
        if c = hx_lt \<and> s = hx_slash \<and> ascii_alpha d then
          (case hx_ows (dropWhile hx_tagch r) of
             e # r' \<Rightarrow> if e = hx_gt then Some r' else None
           | [] \<Rightarrow> None)
        else None
    | _ \<Rightarrow> None)"

definition hx_comment :: "source \<Rightarrow> source option" where
  "hx_comment xs =
     (if hx_prefix (ascii ''<!-->'') xs then Some (drop 5 xs)
      else if hx_prefix (ascii ''<!--->'') xs then Some (drop 6 xs)
      else if hx_prefix (ascii ''<!--'') xs then hx_find (ascii ''-->'') (drop 4 xs)
      else None)"

definition hx_pi :: "source \<Rightarrow> source option" where
  "hx_pi xs = (if hx_prefix (ascii ''<?'') xs then hx_find (ascii ''?>'') (drop 2 xs) else None)"

definition hx_cdata :: "source \<Rightarrow> source option" where
  "hx_cdata xs =
     (if hx_prefix (ascii ''<![CDATA['') xs then hx_find (ascii '']]>'') (drop 9 xs) else None)"

definition hx_decl :: "source \<Rightarrow> source option" where
  "hx_decl xs = (case xs of
      c # b # d # r \<Rightarrow>
        if c = hx_lt \<and> b = hx_bang \<and> ascii_alpha d then
          (case dropWhile (\<lambda>e. e \<noteq> hx_gt) r of
             [] \<Rightarrow> None
           | _ # r' \<Rightarrow> Some r')
        else None
    | _ \<Rightarrow> None)"

subsection \<open>Inline lexeme\<close>

text \<open>The kind of lexeme is fixed by at most the first nine scalars.\<close>

definition hx_lexeme_end :: "source \<Rightarrow> source option" where
  "hx_lexeme_end xs = (case xs of
      c # d # _ \<Rightarrow>
        if c \<noteq> hx_lt then None
        else if ascii_alpha d then hx_open xs
        else if d = hx_slash then hx_close xs
        else if d = hx_quest then hx_pi xs
        else if d = hx_bang then
          (if hx_prefix (ascii ''<![CDATA['') xs then hx_cdata xs
           else if hx_prefix (ascii ''<!--'') xs then hx_comment xs
           else hx_decl xs)
        else None
    | _ \<Rightarrow> None)"

text \<open>@{text "html_token xs"}: the shortest raw HTML lexeme at the start of
  the input together with the remainder, or @{text None}.\<close>

definition html_token :: "source \<Rightarrow> (source \<times> source) option" where
  "html_token xs = (case hx_lexeme_end xs of
      None \<Rightarrow> None
    | Some r \<Rightarrow> Some (take (length xs - length r) xs, drop (length xs - length r) xs))"

subsection \<open>Block start and end conditions\<close>

definition hx_block_names :: "string list" where
  "hx_block_names = [''address'', ''article'', ''aside'', ''base'', ''basefont'',
    ''blockquote'', ''body'', ''caption'', ''center'', ''col'', ''colgroup'', ''dd'',
    ''details'', ''dialog'', ''dir'', ''div'', ''dl'', ''dt'', ''fieldset'', ''figcaption'',
    ''figure'', ''footer'', ''form'', ''frame'', ''frameset'', ''h1'', ''h2'', ''h3'', ''h4'',
    ''h5'', ''h6'', ''head'', ''header'', ''hr'', ''html'', ''iframe'', ''legend'', ''li'',
    ''link'', ''main'', ''menu'', ''menuitem'', ''nav'', ''noframes'', ''ol'', ''optgroup'',
    ''option'', ''p'', ''param'', ''search'', ''section'', ''summary'', ''table'', ''tbody'',
    ''td'', ''tfoot'', ''th'', ''thead'', ''title'', ''tr'', ''track'', ''ul'']"

definition hx_raw_names :: "string list" where
  "hx_raw_names = [''pre'', ''script'', ''style'', ''textarea'']"

text \<open>Some name from the table (compared without ASCII case) starts the
  input and the remainder satisfies the follow-up test.\<close>

definition hx_name_then :: "string list \<Rightarrow> (source \<Rightarrow> bool) \<Rightarrow> source \<Rightarrow> bool" where
  "hx_name_then names P xs =
     list_ex (\<lambda>s. map hx_lower (take (length s) xs) = ascii s \<and> P (drop (length s) xs)) names"

definition hx_name_raw :: "source \<Rightarrow> bool" where
  "hx_name_raw nm = list_ex (\<lambda>s. map hx_lower nm = ascii s) hx_raw_names"

definition hx_follow1 :: "source \<Rightarrow> bool" where
  "hx_follow1 r = (case r of [] \<Rightarrow> True | d # _ \<Rightarrow> horizontal d \<or> d = hx_gt)"

definition hx_follow6 :: "source \<Rightarrow> bool" where
  "hx_follow6 r = (hx_follow1 r \<or> hx_prefix (ascii ''/>'') r)"

definition hx_c1 :: "source \<Rightarrow> bool" where
  "hx_c1 l = (case l of c # r \<Rightarrow> c = hx_lt \<and> hx_name_then hx_raw_names hx_follow1 r | [] \<Rightarrow> False)"

definition hx_c2 :: "source \<Rightarrow> bool" where
  "hx_c2 l = hx_prefix (ascii ''<!--'') l"

definition hx_c3 :: "source \<Rightarrow> bool" where
  "hx_c3 l = hx_prefix (ascii ''<?'') l"

definition hx_c4 :: "source \<Rightarrow> bool" where
  "hx_c4 l = (case l of c # b # d # _ \<Rightarrow> c = hx_lt \<and> b = hx_bang \<and> ascii_alpha d | _ \<Rightarrow> False)"

definition hx_c5 :: "source \<Rightarrow> bool" where
  "hx_c5 l = hx_prefix (ascii ''<![CDATA['') l"

definition hx_c6 :: "source \<Rightarrow> bool" where
  "hx_c6 l = (case l of
      [] \<Rightarrow> False
    | c # r \<Rightarrow> c = hx_lt \<and>
        (hx_name_then hx_block_names hx_follow6 r \<or>
         (case r of s # r' \<Rightarrow> s = hx_slash \<and> hx_name_then hx_block_names hx_follow6 r' | [] \<Rightarrow> False)))"

definition hx_c7 :: "source \<Rightarrow> bool" where
  "hx_c7 l = ((case hx_open l of
                 Some r \<Rightarrow> list_all horizontal r \<and> \<not> hx_name_raw (hx_open_name l)
               | None \<Rightarrow> False) \<or>
              (case hx_close l of Some r \<Rightarrow> list_all horizontal r | None \<Rightarrow> False))"

text \<open>@{text "html_start l"}: the type 1 to 7 of the first matching start
  condition for a line whose initial indentation has been removed.\<close>

definition html_start :: "source \<Rightarrow> nat option" where
  "html_start l =
     (if hx_c1 l then Some 1 else if hx_c2 l then Some 2 else if hx_c3 l then Some 3
      else if hx_c4 l then Some 4 else if hx_c5 l then Some 5 else if hx_c6 l then Some 6
      else if hx_c7 l then Some 7 else None)"

text \<open>A closing tag @{text "</raw>"} of a raw-text element occurs somewhere.\<close>

fun hx_end1 :: "source \<Rightarrow> bool" where
  "hx_end1 [] = False"
| "hx_end1 (x # ys) =
     ((hx_prefix (ascii ''</'') (x # ys) \<and>
       list_ex (\<lambda>s. map hx_lower (take (length s) (drop 2 (x # ys))) = ascii s \<and>
                    hx_prefix (ascii ''>'') (drop (2 + length s) (x # ys))) hx_raw_names)
      \<or> hx_end1 ys)"

text \<open>@{text "html_end n l"}: whether the line @{text l} ends an HTML block of
  type @{text n}.\<close>

definition html_end :: "nat \<Rightarrow> source \<Rightarrow> bool" where
  "html_end n l =
     (if n = 1 then hx_end1 l
      else if n = 2 then hx_has (ascii ''-->'') l
      else if n = 3 then hx_has (ascii ''?>'') l
      else if n = 4 then hx_has (ascii ''>'') l
      else if n = 5 then hx_has (ascii '']]>'') l
      else if n = 6 \<or> n = 7 then list_all horizontal l
      else False)"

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
