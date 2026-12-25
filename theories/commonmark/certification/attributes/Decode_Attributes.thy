theory Decode_Attributes
  imports CommonMark_Syntax.Character_Attributes
begin

section \<open>Local postconditions: escapes, entities, label keys, first definition\<close>

text \<open>Scalar constants used by the lexer.\<close>

rtg_terminals scalar where \<open>
  dc_amp ::= scalar_of (ASCII ''&'')
| dc_hash ::= scalar_of (ASCII ''#'')
| dc_semi ::= scalar_of (ASCII '';'')
| dc_bslash ::= scalar_of 92
| dc_space ::= scalar_of (ASCII '' '')
\<close>

subsection \<open>Numeric references\<close>

text \<open>Digit predicate and value for base 10 or 16. The value function is total; it is
  only applied to scalars accepted by the predicate.\<close>

rtg_attribute dc_digit_p :: "nat \<Rightarrow> scalar \<Rightarrow> bool" where \<open>
  IsDigit(b, c) ::= let(n = point c) {
    (ASCII ''0'' \<le> n \<and> n \<le> ASCII ''9'') \<or>
    (b = 16 \<and> ((ASCII ''a'' \<le> n \<and> n \<le> ASCII ''f'') \<or> (ASCII ''A'' \<le> n \<and> n \<le> ASCII ''F''))) }
\<close>

rtg_attribute dc_digit_val :: "nat \<Rightarrow> scalar \<Rightarrow> nat" where \<open>
  DigitValue(b, c) ::= let(n = point c) {
    choose {
        Decimal: n \<le> ASCII ''9'' => n - ASCII ''0''
      | Lowercase: n \<ge> ASCII ''a'' => n - 87
      | _ => n - 55 } }
\<close>

rtg_attribute dc_value :: "nat \<Rightarrow> source \<Rightarrow> nat" where \<open>
  DcValue(b, ds) ::= foldl (\<lambda>a c. a * b + dc_digit_val b c) 0 ds
\<close>

rtg_attribute dc_codepoint :: "nat \<Rightarrow> scalar" where \<open>
  DcCodepoint(n) ::= scalar_of (if n = 0 then 65533 else n)
\<close>

text \<open>@{text "dc_numeric b r"}: @{text r} follows @{text "&#"} (decimal) or
  @{text "&#x"} (hexadecimal). One to seven (six) digits, then a semicolon.\<close>

rtg_attribute dc_numeric :: "nat \<Rightarrow> source \<Rightarrow> (source \<times> source) option" where \<open>
  Numeric(b, r) ::=
    let(ds = takeWhile (dc_digit_p b) r; k = length ds) {
      match(drop k r) {
          d # r' =>
            test (d = dc_semi \<and> 1 \<le> k \<and> k \<le> (if b = 10 then 7 else 6)) {
              Some ([dc_codepoint (dc_value b ds)], r')
            } otherwise { None }
        | [] => None } }
\<close>

subsection \<open>Named references\<close>

rtg_attribute dc_named :: "source \<Rightarrow> (source \<times> source) option" where \<open>
  Named(r) ::=
    let(nm = takeWhile ascii_alnum r) {
      match(drop (length nm) r) {
          d # r' =>
            test (d = dc_semi \<and> nm \<noteq> []) {
              try (entity_name nm) as (v) { Some (v, r') } otherwise { None }
            } otherwise { None }
        | [] => None } }
\<close>

rtg_cases dc_after_amp :: "source \<Rightarrow> (source \<times> source) option" where \<open>
  dc_after_amp([]) ::= None
| dc_after_amp(h # r) ::=
    choose {
      h = dc_hash =>
        match(r) {
          x # r' =>
            choose {
              x = scalar_of 120 \<or> x = scalar_of 88 => dc_numeric 16 r'
            | _ => dc_numeric 10 r
            }
        | [] => None
        }
    | _ => dc_named (h # r)
    }
\<close>

text \<open>Input starts with an ampersand: the decoded scalars of the reference and the
  remaining source.\<close>

rtg_cases entity_at :: "source \<Rightarrow> (source \<times> source) option" where \<open>
  entity_at([]) ::= None
| entity_at(c # r) ::=
    choose {
      c = dc_amp => dc_after_amp r
    | _ => None
    }
\<close>

lemma dc_drop_len: "drop k r = x # r' \<Longrightarrow> length r' < length r"
proof -
  assume h: "drop k r = x # r'"
  then have "length (drop k r) = Suc (length r')" by simp
  then show ?thesis by (simp only: length_drop)
qed

lemma dc_numeric_len: "dc_numeric b r = Some (d, r') \<Longrightarrow> length r' < length r"
  by (auto simp: dc_numeric_def Let_def dc_drop_len split: list.splits if_splits)

lemma dc_named_len: "dc_named r = Some (d, r') \<Longrightarrow> length r' < length r"
  by (auto simp: dc_named_def Let_def dc_drop_len split: list.splits if_splits option.splits)

lemma dc_after_amp_len: "dc_after_amp r = Some (d, r') \<Longrightarrow> length r' < Suc (length r)"
  by (cases r; auto split: if_splits list.splits dest: dc_numeric_len dc_named_len)

lemma entity_at_len: "entity_at xs = Some (d, r) \<Longrightarrow> length r < length xs"
  by (cases xs) (auto split: if_splits dest: dc_after_amp_len)

subsection \<open>Decoding\<close>

text \<open>Left to right with an accumulator holding the decoded prefix in reverse.\<close>

rtg_recursive dc_go :: "source \<Rightarrow> source \<Rightarrow> source" where \<open>
  dc_go(acc, []) ::= rev acc
| dc_go(acc, c # xs) ::=
    choose {
      c = dc_bslash =>
        match(xs) {
          d # r =>
            choose {
              ascii_punct d => dc_go (d # acc) r
            | _ => dc_go (c # acc) xs
            }
        | [] => dc_go (c # acc) []
        }
    | c = dc_amp =>
        match(entity_at (c # xs)) {
          Some (d, r) => dc_go (rev d @ acc) r
        | None => dc_go (c # acc) xs
        }
    | _ => dc_go (c # acc) xs
    }
\<close>
  by pat_completeness auto

termination
  by (relation "measure (\<lambda>(acc, xs). length xs)")
     (auto dest: entity_at_len dc_after_amp_len)

rtg_attribute decode_markup :: "source \<Rightarrow> source" where \<open>
  DecodeMarkup(xs) ::= dc_go [] xs
\<close>

subsection \<open>Labels\<close>

rtg_attribute lk_blank :: "scalar \<Rightarrow> bool" where \<open>
  LkBlank(c) ::= c = scalar_of 32 \<or> c = scalar_of 9 \<or> c = scalar_of 10
\<close>

text \<open>Maximal blank-free words of a text, in order.\<close>

rtg_recursive lk_words :: "source \<Rightarrow> source list" where \<open>
  lk_words([]) ::= []
| lk_words(c # xs) ::=
    choose {
      lk_blank c => lk_words xs
    | _ =>
        (c # takeWhile (\<lambda>d. \<not> lk_blank d) xs) # lk_words (dropWhile
          (\<lambda>d. \<not> lk_blank d) xs)
    }
\<close>
  by pat_completeness auto

termination
  by (relation "measure length")
     (auto simp: less_Suc_eq_le length_dropWhile_le)

rtg_attribute lk_join :: "source list \<Rightarrow> source" where \<open>
  JoinWords(ws) ::= match(ws) {
      [] => []
    | w # vs => w @ concat (map (Cons (scalar_of 32)) vs) }
\<close>

text \<open>@{text "label_key raw"}: case fold every scalar (complete expansions), then
  trim and collapse runs of space, tab and line feed.\<close>

rtg_attribute label_key :: "source \<Rightarrow> source" where \<open>
  LabelKey(raw) ::= lk_join (lk_words (concat (map full_fold raw)))
\<close>

subsection \<open>Earliest definition\<close>

text \<open>@{text "find_target refs k"}: @{text k} is a normalized key; the first matching
  entry in document order.\<close>

rtg_cases find_target :: "references \<Rightarrow> source \<Rightarrow> target option" where \<open>
  find_target([], k) ::= None
| find_target((k', t) # rs, k) ::=
    choose {
      k' = k => Some t
    | _ => find_target rs k
    }
\<close>


subsection \<open>Local summaries of the lexical scanners\<close>

text \<open>Facts about the scanners above that later stages quote: the pinned
  constants, the shape of a successful entity match, and the decoder unfolded
  one scalar at a time.\<close>

lemma scalar_of_eq_iff [simp]:
  "n < 55296 \<Longrightarrow> m < 55296 \<Longrightarrow> (scalar_of n = scalar_of m) = (n = m)"
  by (simp add: point_inject[symmetric] point_scalar_of scalar_valid_def)

lemma point_scalar_of_small [simp]: "n < 55296 \<Longrightarrow> point (scalar_of n) = n"
  by (simp add: point_scalar_of scalar_valid_def)

lemma dc_pt_amp [simp]: "point dc_amp = 38" by (simp add: dc_amp_def)
lemma dc_pt_hash [simp]: "point dc_hash = 35" by (simp add: dc_hash_def)
lemma dc_pt_semi [simp]: "point dc_semi = 59" by (simp add: dc_semi_def)
lemma dc_pt_bslash [simp]: "point dc_bslash = 92" by (simp add: dc_bslash_def)

lemma dc_ascii_amp: "ascii ''&'' = [dc_amp]"
  by (simp add: ascii_def dc_amp_def)
lemma dc_ascii_hash_amp: "ascii ''&#'' = [dc_amp, dc_hash]"
  by (simp add: ascii_def dc_amp_def dc_hash_def)
lemma dc_ascii_semi: "ascii '';'' = [dc_semi]"
  by (simp add: ascii_def dc_semi_def)

lemma dc_semi_not_digit: "\<not> dc_digit_p b dc_semi"
  by (simp add: dc_digit_p_def)
lemma dc_semi_not_alnum: "\<not> ascii_alnum dc_semi"
  by (simp add: ascii_alnum_def ascii_alpha_def ascii_digit_def)
lemma dc_hash_not_alnum: "\<not> ascii_alnum dc_hash"
  by (simp add: ascii_alnum_def ascii_alpha_def ascii_digit_def)

lemma dc_tw_all: "list_all P (takeWhile P r)"
  by (induction r) auto

lemma dc_drop_takeWhile: "drop (length (takeWhile P r)) r = dropWhile P r"
  by (induction r) auto

lemma dc_numeric_sound:
  assumes "dc_numeric b r = Some (d, r')"
  shows "\<exists>ds. r = ds @ dc_semi # r' \<and> ds \<noteq> [] \<and> list_all (dc_digit_p b) ds \<and>
          length ds \<le> (if b = 10 then 7 else 6) \<and> d = [dc_codepoint (dc_value b ds)]"
proof (cases "dropWhile (dc_digit_p b) r")
  case Nil
  with assms show ?thesis by (simp add: dc_numeric_def Let_def dc_drop_takeWhile)
next
  case (Cons x r1)
  let ?ds = "takeWhile (dc_digit_p b) r"
  from assms Cons have
    "(if x = dc_semi \<and> 1 \<le> length ?ds \<and> length ?ds \<le> (if b = 10 then 7 else 6)
      then Some ([dc_codepoint (dc_value b ?ds)], r1) else None) = Some (d, r')"
    by (simp add: dc_numeric_def Let_def dc_drop_takeWhile)
  then have cond: "x = dc_semi" "1 \<le> length ?ds" "length ?ds \<le> (if b = 10 then 7 else 6)"
    "r1 = r'" "d = [dc_codepoint (dc_value b ?ds)]"
    by (auto split: if_splits)
  have "r = ?ds @ dc_semi # r'"
    using Cons cond(1,4) takeWhile_dropWhile_id[of "dc_digit_p b" r] by simp
  with dc_tw_all[of "dc_digit_p b" r] cond show ?thesis
    by (intro exI[of _ ?ds]) auto
qed

lemma dc_numeric_complete:
  assumes "ds \<noteq> []" "list_all (dc_digit_p b) ds" "length ds \<le> (if b = 10 then 7 else 6)"
  shows "dc_numeric b (ds @ dc_semi # r) = Some ([dc_codepoint (dc_value b ds)], r)"
proof -
  have tw: "takeWhile (dc_digit_p b) (ds @ dc_semi # r) = ds"
    using assms(2) dc_semi_not_digit[of b] by (induction ds) auto
  have l: "1 \<le> length ds" using assms(1) by (cases ds) auto
  show ?thesis using assms l tw by (auto simp: dc_numeric_def Let_def)
qed

lemma dc_named_sound:
  assumes "dc_named r = Some (v, r')"
  shows "\<exists>nm. r = nm @ dc_semi # r' \<and> nm \<noteq> [] \<and> list_all ascii_alnum nm \<and> entity_name nm = Some v"
proof (cases "dropWhile ascii_alnum r")
  case Nil
  with assms show ?thesis by (simp add: dc_named_def Let_def dc_drop_takeWhile)
next
  case (Cons x r1)
  let ?nm = "takeWhile ascii_alnum r"
  from assms Cons have
    "(if x = dc_semi \<and> ?nm \<noteq> []
      then (case entity_name ?nm of Some v \<Rightarrow> Some (v, r1) | None \<Rightarrow> None) else None) = Some (v, r')"
    by (simp add: dc_named_def Let_def dc_drop_takeWhile)
  then have cond: "x = dc_semi" "?nm \<noteq> []" "entity_name ?nm = Some v" "r1 = r'"
    by (auto split: if_splits option.splits)
  have "r = ?nm @ dc_semi # r'"
    using Cons cond(1,4) takeWhile_dropWhile_id[of ascii_alnum r] by simp
  with dc_tw_all[of ascii_alnum r] cond show ?thesis
    by (intro exI[of _ ?nm]) auto
qed

lemma dc_named_complete:
  assumes "nm \<noteq> []" "list_all ascii_alnum nm" "entity_name nm = Some v"
  shows "dc_named (nm @ dc_semi # r) = Some (v, r)"
proof -
  have tw: "takeWhile ascii_alnum (nm @ dc_semi # r) = nm"
    using assms(2) dc_semi_not_alnum by (induction nm) auto
  show ?thesis using assms tw by (auto simp: dc_named_def Let_def)
qed

lemma entity_at_cases:
  assumes "entity_at xs = Some (d, r)"
  obtains
    nm where "xs = dc_amp # nm @ dc_semi # r" "nm \<noteq> []" "list_all ascii_alnum nm"
      "entity_name nm = Some d"
  | ds where "xs = dc_amp # dc_hash # ds @ dc_semi # r" "ds \<noteq> []"
      "list_all (dc_digit_p 10) ds" "length ds \<le> 7" "d = [dc_codepoint (dc_value 10 ds)]"
  | x ds where "xs = dc_amp # dc_hash # x # ds @ dc_semi # r" "x = scalar_of 120 \<or> x = scalar_of 88"
      "ds \<noteq> []" "list_all (dc_digit_p 16) ds" "length ds \<le> 6"
      "d = [dc_codepoint (dc_value 16 ds)]"
proof -
  obtain c y where xs: "xs = c # y" using assms by (cases xs) auto
  with assms have c: "c = dc_amp" and a: "dc_after_amp y = Some (d, r)"
    by (auto split: if_splits)
  obtain h r1 where y: "y = h # r1" using a by (cases y) auto
  show thesis
  proof (cases "h = dc_hash")
    case True
    with a y have a2: "(case r1 of x # r' \<Rightarrow>
        if x = scalar_of 120 \<or> x = scalar_of 88 then dc_numeric 16 r' else dc_numeric 10 r1
        | [] \<Rightarrow> None) = Some (d, r)" by simp
    obtain x r2 where r1: "r1 = x # r2" using a2 by (cases r1) auto
    show thesis
    proof (cases "x = scalar_of 120 \<or> x = scalar_of 88")
      case True
      with a2 r1 have n: "dc_numeric 16 r2 = Some (d, r)" by simp
      from dc_numeric_sound[OF n] obtain ds where ds: "r2 = ds @ dc_semi # r" "ds \<noteq> []"
        "list_all (dc_digit_p 16) ds" "length ds \<le> 6" "d = [dc_codepoint (dc_value 16 ds)]" by auto
      show thesis by (rule that(3)[of x ds]) (use xs c y \<open>h = dc_hash\<close> r1 ds True in auto)
    next
      case False
      with a2 r1 have n: "dc_numeric 10 r1 = Some (d, r)" by simp
      from dc_numeric_sound[OF n] obtain ds where ds: "r1 = ds @ dc_semi # r" "ds \<noteq> []"
        "list_all (dc_digit_p 10) ds" "length ds \<le> 7" "d = [dc_codepoint (dc_value 10 ds)]" by auto
      show thesis by (rule that(2)[of ds]) (use xs c y \<open>h = dc_hash\<close> ds in auto)
    qed
  next
    case False
    with a y have n: "dc_named (h # r1) = Some (d, r)" by simp
    from dc_named_sound[OF n] obtain nm where nm: "h # r1 = nm @ dc_semi # r" "nm \<noteq> []"
      "list_all ascii_alnum nm" "entity_name nm = Some d" by auto
    show thesis by (rule that(1)[of nm]) (use xs c y nm in auto)
  qed
qed

lemma entity_at_named:
  assumes "nm \<noteq> []" "list_all ascii_alnum nm" "entity_name nm = Some v"
  shows "entity_at (dc_amp # nm @ dc_semi # r) = Some (v, r)"
proof -
  obtain h nm' where nm: "nm = h # nm'" using assms(1) by (cases nm) auto
  have "ascii_alnum h" using assms(2) nm by simp
  then have "h \<noteq> dc_hash" using dc_hash_not_alnum by auto
  then show ?thesis using nm dc_named_complete[OF assms, of r] by simp
qed

lemma entity_at_decimal:
  assumes "ds \<noteq> []" "list_all (dc_digit_p 10) ds" "length ds \<le> 7"
  shows "entity_at (dc_amp # dc_hash # ds @ dc_semi # r) = Some ([dc_codepoint (dc_value 10 ds)], r)"
proof -
  obtain h ds' where ds: "ds = h # ds'" using assms(1) by (cases ds) auto
  have "dc_digit_p 10 h" using assms(2) ds by simp
  then have hx: "h \<noteq> scalar_of 120" "h \<noteq> scalar_of 88"
    by (auto simp: dc_digit_p_def Let_def point_inject[symmetric])
  show ?thesis using ds hx dc_numeric_complete[of ds 10 r] assms by simp
qed

lemma entity_at_hex:
  assumes "x = scalar_of 120 \<or> x = scalar_of 88" "ds \<noteq> []" "list_all (dc_digit_p 16) ds" "length ds \<le> 6"
  shows "entity_at (dc_amp # dc_hash # x # ds @ dc_semi # r) = Some ([dc_codepoint (dc_value 16 ds)], r)"
  using assms dc_numeric_complete[of ds 16 r] by simp

lemma entity_at_extent: "entity_at xs = Some (d, r) \<Longrightarrow> \<exists>u. xs = u @ r"
  by (erule entity_at_cases) auto

lemma entity_at_head: "entity_at zs = Some (d, r) \<Longrightarrow> \<exists>r0. zs = dc_amp # r0"
  by (cases zs) (auto split: if_splits)

subsection \<open>Decoding one scalar at a time\<close>

lemma dc_amp_ne_bslash [simp]: "dc_amp \<noteq> dc_bslash"
  by (auto dest: arg_cong[of _ _ point])
lemma dc_hash_ne_semi [simp]: "dc_hash \<noteq> dc_semi"
  by (auto dest: arg_cong[of _ _ point])
lemma dc_semi_ne_hash [simp]: "dc_semi \<noteq> dc_hash"
  by (auto dest: arg_cong[of _ _ point])
lemma dc_semi_ne_amp [simp]: "dc_semi \<noteq> dc_amp"
  by (auto dest: arg_cong[of _ _ point])
lemma dc_hash_ne_amp [simp]: "dc_hash \<noteq> dc_amp"
  by (auto dest: arg_cong[of _ _ point])
lemma dc_amp_ne_hash [simp]: "dc_amp \<noteq> dc_hash"
  by (auto dest: arg_cong[of _ _ point])
lemma dc_amp_ne_semi [simp]: "dc_amp \<noteq> dc_semi"
  by (auto dest: arg_cong[of _ _ point])

lemma dc_go_acc: "dc_go acc xs = rev acc @ dc_go [] xs"
proof (induction xs arbitrary: acc rule: length_induct)
  case (1 xs)
  have IH: "\<And>ys acc. length ys < length xs \<Longrightarrow> dc_go acc ys = rev acc @ dc_go [] ys"
    using 1 by blast
  show ?case
  proof (cases xs)
    case Nil then show ?thesis by simp
  next
    case (Cons c r)
    have lt: "length r < length xs" using Cons by simp
    show ?thesis
    proof (cases "c = dc_bslash")
      case True
      show ?thesis
      proof (cases r)
        case Nil with Cons True show ?thesis by simp
      next
        case (Cons d r')
        have lt': "length r' < length xs" using Cons \<open>xs = c # r\<close> by simp
        show ?thesis
        proof (cases "ascii_punct d")
          case True
          then show ?thesis
            using Cons \<open>xs = c # r\<close> \<open>c = dc_bslash\<close> IH[OF lt', of "d # acc"] IH[OF lt', of "[d]"] by simp
        next
          case False
          then show ?thesis
            using Cons \<open>xs = c # r\<close> \<open>c = dc_bslash\<close> IH[OF lt, of "c # acc"] IH[OF lt, of "[c]"] by simp
        qed
      qed
    next
      case ns: False
      show ?thesis
      proof (cases "c = dc_amp")
        case True
        show ?thesis
        proof (cases "entity_at xs")
          case None
          then show ?thesis using Cons True IH[OF lt, of "c # acc"] IH[OF lt, of "[c]"] by simp
        next
          case (Some p)
          obtain d r' where p: "p = (d, r')" by (cases p)
          have lt': "length r' < length xs" using entity_at_len[of xs d r'] Some p by simp
          show ?thesis
            using Cons True Some p IH[OF lt', of "rev d @ acc"] IH[OF lt', of "rev d"] by simp
        qed
      next
        case False
        then show ?thesis using Cons ns IH[OF lt, of "c # acc"] IH[OF lt, of "[c]"] by simp
      qed
    qed
  qed
qed

lemma decode_markup_Nil [simp]: "decode_markup [] = []"
  by (simp add: decode_markup_def)

lemma dc_go_decode: "dc_go acc ys = rev acc @ decode_markup ys"
  using dc_go_acc[of acc ys] by (simp add: decode_markup_def)

lemma decode_markup_cons:
  "decode_markup (c # xs) =
    (if c = dc_bslash then
       (case xs of
          d # r \<Rightarrow> if ascii_punct d then d # decode_markup r else c # decode_markup xs
        | [] \<Rightarrow> [c])
     else if c = dc_amp then
       (case entity_at (c # xs) of
          Some (d, r) \<Rightarrow> d @ decode_markup r
        | None \<Rightarrow> c # decode_markup xs)
     else c # decode_markup xs)"
proof -
  have h: "decode_markup (c # xs) = dc_go [] (c # xs)" by (simp add: decode_markup_def)
  have eq: "dc_go [] (c # xs) =
    (if c = dc_bslash then
       (case xs of
          d # r \<Rightarrow> if ascii_punct d then dc_go [d] r else dc_go [c] xs
        | [] \<Rightarrow> dc_go [c] [])
     else if c = dc_amp then
       (case entity_at (c # xs) of
          Some (d, r) \<Rightarrow> dc_go (rev d @ []) r
        | None \<Rightarrow> dc_go [c] xs)
     else dc_go [c] xs)" by (rule dc_go.simps(2))
  show ?thesis
    by (subst h, subst eq)
       (cases xs; cases "entity_at (c # xs)"; simp add: dc_go_decode split: if_splits list.splits prod.splits)
qed

lemma decode_markup_escape:
  "ascii_punct d \<Longrightarrow> decode_markup (dc_bslash # d # r) = d # decode_markup r"
  by (simp add: decode_markup_cons)

lemma decode_markup_entity:
  "entity_at (c # xs) = Some (d, r) \<Longrightarrow> decode_markup (c # xs) = d @ decode_markup r"
  by (auto simp: decode_markup_cons simp del: entity_at.simps dest: entity_at_head)

lemma decode_markup_plain:
  assumes "\<not> (c = dc_bslash \<and> (\<exists>d r. xs = d # r \<and> ascii_punct d))" "entity_at (c # xs) = None"
  shows "decode_markup (c # xs) = c # decode_markup xs"
proof (cases "c = dc_bslash")
  case True
  then show ?thesis using assms by (cases xs) (auto simp: decode_markup_cons simp del: entity_at.simps)
next
  case nb: False
  show ?thesis
  proof (cases "c = dc_amp")
    case True
    have e: "entity_at (dc_amp # xs) = None" using assms(2) True by simp
    show ?thesis using nb by (simp add: decode_markup_cons True e del: entity_at.simps)
  next
    case False then show ?thesis using nb by (simp add: decode_markup_cons del: entity_at.simps)
  qed
qed

end
