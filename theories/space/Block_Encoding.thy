theory Block_Encoding
imports Space_Analysis
begin

section \<open>Two measures of a physical line\<close>

text \<open>Removing indentation can expand a partially consumed tab into
spaces. Charging four cells for each tab pays for these spaces and for
every column already consumed. A different measure counts nonhorizontal
characters. It pays for each new container, including several on one line,
and is bounded by the original character count.\<close>

definition ink :: "glyphs \<Rightarrow> nat" where
 "ink xs = length (filter (\<lambda>c. \<not>horizontal c) xs)"
primrec colmass :: "glyphs \<Rightarrow> nat" where
 "colmass [] = 0"
| "colmass (c#cs) = (if c=tab then 4 else 1) + colmass cs"

lemma length_colmass: "length xs \<le> colmass xs" by (induction xs) (auto split: if_splits)
lemma colmass_length: "colmass xs \<le> 4 * length xs" by (induction xs) (auto split: if_splits)
lemma ink_length: "ink xs \<le> length xs" by (simp add: ink_def)

lemma ink_blank: "ink xs = 0 \<longleftrightarrow> list_all horizontal xs" by (induction xs) (auto simp: ink_def)

lemma ink_drop: "ink (drop k xs) \<le> ink xs"
proof -
 have h: "ink (take k xs @ drop k xs) = ink xs" by simp
 show ?thesis using h unfolding ink_def by (simp only: filter_append length_append; arith)
qed
lemma colmass_append: "colmass (xs@ys) = colmass xs + colmass ys"
 by (induction xs) (simp_all add: add.assoc)
lemma colmass_drop: "colmass (drop k xs) \<le> colmass xs"
proof -
 have h: "colmass (take k xs @ drop k xs) = colmass xs" by simp
 show ?thesis using h by (simp only: colmass_append; arith)
qed

lemma colmass_spaces: "colmass (replicate k sp @ xs) = k + colmass xs" by (induction k) simp_all

lemma ink_spaces: "ink (replicate k sp @ xs) = ink xs" by (induction k) (simp_all add: ink_def)

lemma ink_strip_cols: "ink (content (stripCols xs i n)) = ink xs"
proof (induction xs arbitrary: i n)
 case Nil
 then show ?case by simp
next
 case (Cons c cs)
 have h: "horizontal c \<Longrightarrow> ink (c#cs) = ink cs" by (simp add: ink_def)
 show ?case using Cons.IH by (auto simp: h Let_def ink_spaces split: if_splits)
qed

lemma strip_cols_bound:
 "column (stripCols xs i n) + colmass (content (stripCols xs i n)) \<le> i + colmass xs \<and>
   i \<le> column (stripCols xs i n) \<and> column (stripCols xs i n) \<le> i+n"
proof (induction xs arbitrary: i n)
 case Nil
 then show ?case by simp
next
 case (Cons c cs)
 define w where "w = (if c=tab then 4-i mod 4 else 1)"
 define v :: nat where "v = (if c=tab then 4 else 1)"
 have small: "w \<le> v" unfolding w_def v_def by simp
 have cc: "colmass (c#cs) = v + colmass cs" by (simp add: v_def)
 show ?case
 proof (cases "n=0 \<or> \<not>horizontal c")
  case True
  then show ?thesis by simp
 next
  case False
  show ?thesis
  proof (cases "w>n")
   case True
   have eq: "stripCols (c#cs) i n = Line (i+n) (replicate (w-n) sp @ cs)"
     using True False by (simp add: w_def)
   show ?thesis unfolding eq cc using small True by (simp add: colmass_spaces; arith)
  next
   case smallw: False
   have eq: "stripCols (c#cs) i n = stripCols cs (i+w) (n-w)"
     using smallw False by (simp add: w_def)
   show ?thesis unfolding eq cc using Cons.IH[of "i+w" "n-w"] small smallw by arith
  qed
 qed
qed

lemma strip_mass: "colmass (content (strip n l)) \<le> colmass (content l)"
 unfolding strip_def using strip_cols_bound[of "content l" "column l" n] by arith
lemma strip_columns: "column (strip n l) + colmass (content (strip n l)) \<le> column l + colmass (content l)"
 unfolding strip_def using strip_cols_bound[of "content l" "column l" n] by blast

lemma strip_ink: "ink (content (strip n l)) = ink (content l)"
 by (simp add: strip_def ink_strip_cols)
lemma strip_column: "column (strip n l) \<le> column l + n"
 unfolding strip_def using strip_cols_bound[of "content l" "column l" n] by blast

lemma ink_drop_marker:
 assumes "\<not> horizontal (at0 (drop k xs))" "at0 (drop k xs) \<noteq> 0"
 shows "ink (drop (Suc k) xs) < ink xs"
proof -
 have h: "ink (tl (drop k xs)) < ink (drop k xs)"
   using assms by (cases "drop k xs") (auto simp: ink_def)
 have "ink (tl (drop k xs)) < ink xs" by (rule less_le_trans[OF h ink_drop])
 then show ?thesis by (simp add: drop_Suc tl_drop)
qed

lemma quote_peel_mass:
 assumes "peel QuoteFrame l = Some q"
 shows "colmass (content q) \<le> colmass (content l) \<and> ink (content q) < ink (content l)"
proof -
 let ?p = "strip 3 l"
 have h: "at0 (content ?p) = 62" "q = strip 1 (skipCols 1 ?p)"
   using assms by (auto simp: Let_def split: if_splits)
 have m: "colmass (content q) \<le> colmass (content l)"
   unfolding h(2) by (rule order_trans[OF strip_mass], unfold skipCols_def, simp only: line.sel, rule order_trans[OF colmass_drop strip_mass])
 have a: "ink (drop (Suc 0) (content ?p)) < ink (content ?p)"
   by (rule ink_drop_marker) (simp_all add: h(1))
 then show ?thesis using m by (simp add: h(2) strip_ink skipCols_def)
qed

lemma peel_mass:
 assumes "peel f l = Some q"
 shows "colmass (content q) \<le> colmass (content l) \<and> ink (content q) \<le> ink (content l)"
proof (cases f)
 case QuoteFrame
 then show ?thesis using assms quote_peel_mass[of l q] by auto
next
 case (ItemFrame w)
 then show ?thesis using assms by (auto simp: Let_def strip_mass strip_ink split: if_splits)
qed

lemma view_mass_general:
 assumes "view path l = (q,present)"
 shows "colmass (content q) \<le> colmass (content l) \<and> ink (content q) \<le> ink (content l)"
 using assms
proof (induction path arbitrary: l)
 case Nil
 then show ?case by simp
next
 case (Cons a path)
 show ?case
 proof (cases "peel a l")
  case None
  with Cons.prems show ?thesis by simp
 next
  case (Some r)
  with Cons.prems have "view path r = (q,present)" by simp
  then show ?thesis using Cons.IH[of r] peel_mass[OF Some] by auto
 qed
qed

lemma view_mass:
 "view path (Line 0 x) = (l,present) \<Longrightarrow>
   colmass (content l) \<le> colmass x \<and> ink (content l) \<le> ink x" by (drule view_mass_general) simp

section \<open>Finite controls for the item marker\<close>

lemma decimal_scan_bound:
 assumes h: "\<And>c. c \<in> set ds \<Longrightarrow> digit c"
 shows "foldl (\<lambda>n d. 10*n + hexDigit d) v ds < (v + 1) * 10 ^ length ds"
 using h
proof (induction ds arbitrary: v)
 case Nil
 then show ?case by simp
next
 case (Cons c cs)
 have "digit c" by (rule Cons.prems) simp
 then have small: "hexDigit c < 10" by (simp add: hexDigit_def digit_def; arith)
 have dig: "\<And>d. d \<in> set cs \<Longrightarrow> digit d" by (rule Cons.prems) simp
 have step: "(10*v + hexDigit c + 1) * 10 ^ length cs \<le> ((v+1)*10) * 10 ^ length cs"
   by (rule mult_le_mono1) (use small in arith)
 note h = less_le_trans[OF Cons.IH[OF dig, of "10*v + hexDigit c"] step]
 then show ?case by (simp only: power_Suc mult.assoc length_Cons foldl_Cons)
qed

lemma decimal_number:
 assumes "length (takeWhile digit xs) \<le> 9"
 shows "number 10 (takeWhile digit xs) < 10^9"
proof -
 let ?ds = "takeWhile digit xs"
 have d: "\<And>c. c \<in> set ?ds \<Longrightarrow> digit c" by (drule set_takeWhileD) simp
 have "number 10 ?ds < 10 ^ length ?ds"
   using decimal_scan_bound[where v=0, OF d] by (simp add: number_def)
 also have "... \<le> (10 ::nat)^9" by (rule power_increasing[OF assms]) simp
 finally show ?thesis .
qed

lemma item_body:
 assumes mark: "\<not>horizontal (at0 (drop k (content p)))" "at0 (drop k (content p)) \<noteq> 0"
     and eq: "p = strip 3 l"
 shows "colmass (content (strip pad (skipCols (Suc k) p))) \<le> colmass (content l) \<and>
   ink (content (strip pad (skipCols (Suc k) p))) < ink (content l)"
proof -
 have a: "colmass (content (strip pad (skipCols (Suc k) p))) \<le> colmass (content l)"
   unfolding eq by (rule order_trans[OF strip_mass], unfold skipCols_def, simp only: line.sel, rule order_trans[OF colmass_drop strip_mass])
 have b: "ink (drop (Suc k) (content p)) < ink (content p)" by (rule ink_drop_marker[OF mark])
 show ?thesis using a b by (simp add: eq strip_ink skipCols_def)
qed

lemma skip_column_le:
 assumes "at0 (drop k (content p)) \<noteq> 0"
 shows "column (skipCols (Suc k) p) + colmass (content (skipCols (Suc k) p))
    \<le> column p + colmass (content p)"
proof -
 let ?xs = "content p"
 have h: "k < length ?xs"
 proof (rule ccontr)
  assume "\<not> k < length ?xs"
  then have "drop k ?xs = []" by simp
  then show False using assms by simp
 qed
 have a: "Suc k \<le> colmass (take (Suc k) ?xs)" using length_colmass[of "take (Suc k) ?xs"] h by simp
 have b: "colmass (take (Suc k) ?xs) + colmass (drop (Suc k) ?xs) = colmass ?xs"
   by (simp only: colmass_append[symmetric] append_take_drop_id)
 show ?thesis using a b by (simp only: skipCols_def line.sel; arith)
qed

lemma peel_columns:
 assumes h: "peel f l = Some q"
 shows "column q + colmass (content q) \<le> column l + colmass (content l)"
proof (cases f)
 case QuoteFrame
 let ?p = "strip 3 l"
 have a: "at0 (content ?p) = 62" "q = strip 1 (skipCols (Suc 0) ?p)"
   using h QuoteFrame by (auto simp: Let_def split: if_splits)
 have z: "at0 (drop 0 (content ?p)) \<noteq> 0" by (simp add: a(1))
 show ?thesis unfolding a(2)
   by (rule order_trans[OF strip_columns],rule order_trans[OF skip_column_le[OF z] strip_columns])
next
 case (ItemFrame w)
 then have "q = strip w l" using h by (auto simp: Let_def split: if_splits)
 then show ?thesis using strip_columns[of w l] by simp
qed

lemma view_columns_general:
 assumes "view path l = (q,present)"
 shows "column q + colmass (content q) \<le> column l + colmass (content l)"
 using assms
proof (induction path arbitrary: l)
 case Nil
 then show ?case by simp
next
 case (Cons a path)
 show ?case
 proof (cases "peel a l")
  case None
  with Cons.prems show ?thesis by simp
 next
  case (Some r)
  with Cons.prems have "view path r = (q,present)" by simp
  then show ?thesis by (rule order_trans[OF Cons.IH peel_columns[OF Some]])
 qed
qed

lemma view_columns: "view path (Line 0 x)=(l,present) \<Longrightarrow> column l + colmass (content l) \<le> colmass x"
 by (drule view_columns_general) simp

fun opening_bound :: "tables \<Rightarrow> line \<Rightarrow> opener \<Rightarrow> bool" where
 "opening_bound t l (Quoted q) = (colmass (content q) \<le> colmass (content l) \<and>
    ink (content q) < ink (content l) \<and> column q + colmass (content q) \<le> column l + colmass (content l))"
| "opening_bound t l (Item d st w q) = (colmass (content q) \<le> colmass (content l) \<and>
    ink (content q) < ink (content l) \<and> column q + colmass (content q) \<le> column l + colmass (content l) \<and>
    d \<le> 127 \<and> w \<le> 17 \<and> (\<forall>n. st=Some n \<longrightarrow> n < 10^9))"
| "opening_bound t l (Literal Indented) =
   (column l + 4 \<le> column (strip 4 l) \<and> \<not>blank (strip 4 l))"
| "opening_bound t l (Literal (HtmlBlock e)) = (\<not>blank l)"
| "opening_bound t l (Literal (Fenced c k i info)) =
   (\<exists>s. info = unescape t s \<and> length s \<le> length (content (strip 4 l)))"
| "opening_bound t l (Heading k txt) =
   (k \<le> 6 \<and> length txt \<le> length (content (strip 4 l)))"
| "opening_bound t l (Underline k) = (k \<le> 2)"
| "opening_bound t l _ = True"

text \<open>The marker guard limits the list index to nine digits. The width
bound includes at most three leading columns, ten marker characters and
four columns of padding.\<close>

lemma item_mark_bound:
 fixes k :: nat
 assumes h: "(if k=0 then has [45,43,42] c else k\<le>9 \<and> has [46,41] c)"
 shows "k \<le> 9 \<and> c \<le> 127 \<and> \<not>horizontal c \<and> c \<noteq> 0"
 using h by (auto split: if_splits)

lemma opening_guard:
 "(Option.bind (guardP b) f = Some x) = (b \<and> f () = Some x)" by (cases b) (simp_all add: guardP_def)

lemma listMarker_bound:
 assumes h: "listMarker l restricted = Some v"
 shows "opening_bound t l v"
proof -
 let ?p = "strip 3 l"
 let ?xs = "content ?p"
 let ?ds = "takeWhile digit (take 10 ?xs)"
 let ?k = "length ?ds"
 let ?c = "at0 (drop ?k ?xs)"
 let ?start = "if ?k = 0 then None else Some (number 10 ?ds)"
 let ?q = "skipCols (Suc ?k) ?p"
 let ?r = "strip 5 ?q"
 let ?pad = "if blank ?r \<or> column ?r - column ?q > 4 then 1 else column ?r - column ?q"
 let ?body = "strip ?pad ?q"
 let ?w = "column ?q - column l + ?pad"
 have marker: "(if ?k=0 then has [45,43,42] ?c else ?k\<le>9 \<and> has [46,41] ?c)"
   and eq: "v = Item ?c ?start ?w ?body"
   using h unfolding listMarker_def Let_def opening_guard option.inject by blast+
 have dk: "?k \<le> 9" and dc: "?c \<le> 127" and ink: "\<not>horizontal ?c" and nz: "?c \<noteq> 0"
   using item_mark_bound[OF marker] by blast+
 have st: "\<forall>n. ?start = Some n \<longrightarrow> n < 10^9"
   using decimal_number[OF dk] by (cases "?k=0") simp_all
 have pad: "?pad \<le> 4" by simp
 have q: "column ?q = column ?p + Suc ?k" by (simp add: skipCols_def)
 have below: "column ?q \<le> column l + 13" using q dk strip_column[of 3 l] by arith
 have dx: "column ?q - column l \<le> 13" using below by arith
 have w: "?w \<le> 17" using add_le_mono[OF dx pad] by simp
 have cost: "colmass (content ?body) \<le> colmass (content l) \<and> ink (content ?body) < ink (content l)"
   by (rule item_body[OF ink nz]) simp
 have cols: "column ?body + colmass (content ?body) \<le> column l + colmass (content l)"
   by (rule order_trans[OF strip_columns],rule order_trans[OF skip_column_le[OF nz] strip_columns])
 show ?thesis unfolding eq opening_bound.simps using dc w st cost cols by blast
qed
lemma ospace_trim: "length (trim xs) \<le> length xs"
 unfolding trim_def rtrim_def by (simp only: length_rev,rule order_trans[OF length_dropWhile_le],simp only: length_rev,rule length_dropWhile_le)

lemma ospace_atx:
 assumes a: "atx (content (strip 4 l)) = Some v"
 shows "opening_bound t l v"
proof -
 let ?xs = "content (strip 4 l)"
 let ?k = "length (runOf 35 ?xs)"
 let ?ys = "drop ?k ?xs"
 let ?body = "rtrim ?ys"
 let ?cut = "dropWhile ((=) 35) (rev ?body)"
 let ?raw = "if horizontal (at0 ?cut) then rev ?cut else ?body"
 have k: "?k \<le> 6" and eq: "v = Heading ?k (trim ?raw)"
   using a unfolding atx_def Let_def by (auto split: if_splits)
 have body: "length ?body \<le> length ?ys"
   unfolding rtrim_def by (simp only: length_rev,rule order_trans[OF length_dropWhile_le],simp)
 have cut: "length (rev ?cut) \<le> length ?body"
   by (simp only: length_rev,rule order_trans[OF length_dropWhile_le],simp)
 have raw: "length ?raw \<le> length ?body" using cut by (cases "horizontal (at0 ?cut)") simp_all
 have le: "length ?ys \<le> length ?xs" by simp
 have txbound: "length (trim ?raw) \<le> length ?xs"
   by (rule order_trans[OF ospace_trim],rule order_trans[OF raw],rule order_trans[OF body le])
 show ?thesis unfolding eq opening_bound.simps using k txbound by blast
qed

lemma ospace_fence:
 assumes a: "fence t i (content (strip 4 l)) = Some v"
 shows "opening_bound t l v"
proof -
 let ?xs = "content (strip 4 l)"
 let ?k = "length (runOf (at0 ?xs) ?xs)"
 let ?s = "trim (drop ?k ?xs)"
 have eq: "v = Literal (Fenced (at0 ?xs) ?k i (unescape t ?s))"
   using a unfolding fence_def Let_def opening_guard option.inject by blast
 have m: "length ?s \<le> length ?xs" by (rule order_trans[OF ospace_trim]) simp
 show ?thesis unfolding eq opening_bound.simps by (rule exI[of _ ?s]) (simp add: m)
qed

definition all_openers where
 "all_openers t l a = (\<forall>v. a = Some v \<longrightarrow> opening_bound t l v)"

lemma openers_alt:
 assumes "all_openers t l a" "all_openers t l b"
 shows "all_openers t l (a \<oplus>\<^sub>p b)"
 using assms by (cases a) (simp_all add: retry_def)

lemma openers_case:
 assumes "all_openers t l a"
 shows "opening_bound t l (case_option Prose id a)"
 using assms by (cases a) (auto simp: all_openers_def)

section \<open>Bounds for the ordered choice of line productions\<close>

lemma opening_space: "opening_bound t l (openLine t interrupt present l)"
proof -
 let ?p = "strip 4 l"
 let ?xs = "content ?p"
 let ?i = "column ?p - column l"
 let ?active = "interrupt \<and> present"
 have a: "all_openers t l (map_option Quoted (peel QuoteFrame l))"
 proof (cases "peel QuoteFrame l")
  case None
  then show ?thesis by (simp add: all_openers_def)
 next
  case (Some q)
  then show ?thesis using quote_peel_mass[OF Some] peel_columns[OF Some] by (auto simp: all_openers_def)
 qed
 have b: "all_openers t l (atx ?xs)"
   unfolding all_openers_def by (intro allI impI,erule ospace_atx)
 have c: "all_openers t l (fence t ?i ?xs)"
   unfolding all_openers_def by (intro allI impI,erule ospace_fence)
 have e: "all_openers t l (setext ?active ?xs)"
   by (auto simp: all_openers_def setext_def Let_def split: if_splits)
 have f: "all_openers t l (thematic ?xs)"
   by (auto simp: all_openers_def thematic_def Let_def split: if_splits)
 have g: "all_openers t l (listMarker l ?active)"
   unfolding all_openers_def by (intro allI impI,erule listMarker_bound)
 show ?thesis
 proof (cases "blank ?p")
  case True
  then show ?thesis by (simp add: openLine_def Let_def)
 next
  case nonblank: False
  have nb: "\<not> blank l" using nonblank by (simp add: ink_blank[symmetric] strip_ink)
  have d: "all_openers t l (map_option (Literal \<circ> HtmlBlock) (htmlStart interrupt ?xs))"
    using nb by (cases "htmlStart interrupt ?xs") (simp_all add: all_openers_def)
  show ?thesis
  proof (cases "?i \<ge> 4")
   case True
   have m: "column l + 4 \<le> column ?p" using True by arith
   show ?thesis unfolding openLine_def Let_def using nonblank True m by (cases interrupt) simp_all
  next
   case False
   show ?thesis unfolding openLine_def Let_def if_not_P[OF nonblank] if_not_P[OF False]
     by (rule openers_case, rule openers_alt[OF a], rule openers_alt[OF b],
         rule openers_alt[OF c], rule openers_alt[OF d], rule openers_alt[OF e], rule openers_alt[OF f g])
  qed
 qed
qed

lemma quoted_mass:
 "openLine t False True l = Quoted q \<Longrightarrow>
   colmass (content q) \<le> colmass (content l) \<and> ink (content q) < ink (content l)"
 using opening_space[of t l False True] by auto

lemma item_mass:
 "openLine t False True l = Item d st w q \<Longrightarrow>
   colmass (content q) \<le> colmass (content l) \<and> ink (content q) < ink (content l)"
 using opening_space[of t l False True] by auto

lemma open_item_bounds:
 "openLine t False True l = Item d st w q \<Longrightarrow>
  d \<le> 127 \<and> w \<le> 17 \<and> (\<forall>n. st=Some n \<longrightarrow> n < 10^9)"
 using opening_space[of t l False True] by auto

lemma open_indented:
 "openLine t False present l = Literal Indented \<Longrightarrow>
   column l + 4 \<le> column (strip 4 l) \<and> \<not>blank (strip 4 l)"
 using opening_space[of t l False present] by auto

lemma open_html: "openLine t False present l = Literal (HtmlBlock e) \<Longrightarrow> \<not> blank l"
 using opening_space[of t l False present] by auto

lemma open_fenced:
 "openLine t False present l = Literal (Fenced c k i info) \<Longrightarrow>
   \<exists>s. info = unescape t s \<and> length s \<le> length (content (strip 4 l))"
 using opening_space[of t l False present] by auto

lemma open_heading:
 "openLine t False present l = Heading k txt \<Longrightarrow>
   k \<le> 6 \<and> length txt \<le> length (content (strip 4 l))"
 using opening_space[of t l False present] by auto

lemma open_underline:
 "openLine t True present l = Underline k \<Longrightarrow> k \<le> 2"
 using opening_space[of t l True present] by auto

lemma quoted_columns: "openLine t False True l = Quoted q \<Longrightarrow> column q + colmass (content q) \<le> column l + colmass (content l)"
 using opening_space[of t l False True] by auto

lemma item_columns: "openLine t False True l = Item d st w q \<Longrightarrow> column q + colmass (content q) \<le> column l + colmass (content l)"
 using opening_space[of t l False True] by auto

section \<open>Preservation of a fixed alphabet through container prefixes\<close>

lemma op_space_char: "sp \<in> ref_chars t" by (simp add: ref_chars_def)
lemma op_drop_chars:
 "valid_ref_word t xs \<Longrightarrow> valid_ref_word t (drop k xs)" by (erule subset_trans[OF set_drop_subset])
lemma op_dropWhile_chars:
 "valid_ref_word t xs \<Longrightarrow> valid_ref_word t (dropWhile f xs)" by (auto dest: set_dropWhileD)
lemma op_trim_chars:
 "valid_ref_word t xs \<Longrightarrow> valid_ref_word t (trim xs)"
 by (simp only: trim_def rtrim_def set_rev,rule op_dropWhile_chars,simp only: set_rev,erule op_dropWhile_chars)

lemma op_stripCols_chars:
 assumes "valid_ref_word t xs"
 shows "valid_ref_word t (content (stripCols xs i n))"
 using assms
proof (induction xs arbitrary: i n)
 case Nil
 then show ?case by simp
next
 case (Cons c cs)
 have h: "valid_ref_word t (content (stripCols cs a b))" for a b
   by (rule Cons.IH) (use Cons.prems in auto)
 show ?case using Cons.prems by (auto simp: Let_def h op_space_char split: if_splits)
qed

lemma strip_chars: "valid_ref_word t (content l) \<Longrightarrow> valid_ref_word t (content (strip n l))"
 unfolding strip_def by (erule op_stripCols_chars)

lemma skip_chars: "valid_ref_word t (content l) \<Longrightarrow> valid_ref_word t (content (skipCols k l))"
 unfolding skipCols_def by (simp only: line.sel,erule op_drop_chars)
lemma peel_chars:
 assumes "peel f l = Some q" and chars: "valid_ref_word t (content l)"
 shows "valid_ref_word t (content q)"
proof (cases f)
 case QuoteFrame
 with assms(1) have eq: "q=strip 1 (skipCols 1 (strip 3 l))" by (auto simp: Let_def split: if_splits)
 show ?thesis unfolding eq by (rule strip_chars,rule skip_chars,rule strip_chars,rule chars)
next
 case (ItemFrame w)
 with assms(1) have eq: "q=strip w l" by (auto simp: Let_def split: if_splits)
 show ?thesis unfolding eq by (rule strip_chars,rule chars)
qed

lemma view_chars_general:
 assumes "view path l=(q,present)" "valid_ref_word t (content l)"
 shows "valid_ref_word t (content q)"
 using assms
proof (induction path arbitrary: l)
 case Nil
 then show ?case by simp
next
 case (Cons a path)
 show ?case
 proof (cases "peel a l")
  case None
  with Cons.prems show ?thesis by simp
 next
  case (Some r)
  with Cons.prems have ve: "view path r = (q,present)" by simp
  show ?thesis by (rule Cons.IH[OF ve peel_chars[OF Some Cons.prems(2)]])
 qed
qed

lemma view_chars: "view path (Line 0 x)=(l,present) \<Longrightarrow> valid_ref_word t x \<Longrightarrow> valid_ref_word t (content l)"
 by (erule view_chars_general) simp

section \<open>Payloads carried by line productions\<close>

text \<open>The inherited alphabet includes the two fixed dictionaries used
for folding and entity expansion. Block markers only discard source
characters or expand indentation. Fenced code information can also
introduce characters through the unescape production.\<close>

fun opener_chars :: "tables \<Rightarrow> opener \<Rightarrow> bool" where
 "opener_chars t (Quoted q) = valid_ref_word t (content q)"
| "opener_chars t (Item d st w q) = valid_ref_word t (content q)"
| "opener_chars t (Literal (Fenced c k i info)) = valid_ref_word t info"
| "opener_chars t (Heading k txt) = valid_ref_word t txt"
| "opener_chars t _ = True"

lemma listMarker_chars:
 assumes h: "listMarker l restricted = Some v"
 assumes a: "valid_ref_word t (content l)"
 shows "opener_chars t v"
proof -
 let ?p = "strip 3 l"
 let ?xs = "content ?p"
 let ?ds = "takeWhile digit (take 10 ?xs)"
 let ?k = "length ?ds"
 let ?c = "at0 (drop ?k ?xs)"
 let ?start = "if ?k = 0 then None else Some (number 10 ?ds)"
 let ?q = "skipCols (Suc ?k) ?p"
 let ?r = "strip 5 ?q"
 let ?pad = "if blank ?r \<or> column ?r - column ?q > 4 then 1 else column ?r - column ?q"
 let ?body = "strip ?pad ?q"
 let ?w = "column ?q - column l + ?pad"
 have eq: "v = Item ?c ?start ?w ?body"
   using h unfolding listMarker_def Let_def opening_guard option.inject by blast
 show ?thesis unfolding eq opener_chars.simps
   by (rule strip_chars,rule skip_chars,rule strip_chars,rule a)
qed

lemma oalpha_atx:
 assumes a: "atx (content (strip 4 l)) = Some v"
 assumes ok: "valid_ref_word t (content l)"
 shows "opener_chars t v"
proof -
 let ?xs = "content (strip 4 l)"
 let ?k = "length (runOf 35 ?xs)"
 let ?ys = "drop ?k ?xs"
 let ?body = "rtrim ?ys"
 let ?cut = "dropWhile ((=) 35) (rev ?body)"
 let ?raw = "if horizontal (at0 ?cut) then rev ?cut else ?body"
 have eq: "v = Heading ?k (trim ?raw)"
   using a unfolding atx_def Let_def by (auto split: if_splits)
 have ys: "valid_ref_word t ?ys" by (rule op_drop_chars,rule strip_chars,rule ok)
 have body: "valid_ref_word t ?body"
   unfolding rtrim_def by (simp only: set_rev,rule op_dropWhile_chars,simp only: set_rev,rule ys)
 have cut: "valid_ref_word t (rev ?cut)"
   by (simp only: set_rev,rule op_dropWhile_chars,simp only: set_rev,rule body)
 have raw: "valid_ref_word t ?raw" using body cut by (cases "horizontal (at0 ?cut)") simp_all
 show ?thesis unfolding eq opener_chars.simps by (rule op_trim_chars[OF raw])
qed

lemma oalpha_fence:
 assumes a: "fence t i (content (strip 4 l)) = Some v"
 assumes ok: "valid_ref_word t (content l)"
 shows "opener_chars t v"
proof -
 let ?xs = "content (strip 4 l)"
 let ?k = "length (runOf (at0 ?xs) ?xs)"
 let ?s = "trim (drop ?k ?xs)"
 have eq: "v = Literal (Fenced (at0 ?xs) ?k i (unescape t ?s))"
   using a unfolding fence_def Let_def opening_guard option.inject by blast
 show ?thesis unfolding eq opener_chars.simps
   by (rule ref_unescape_chars,rule op_trim_chars,rule op_drop_chars,rule strip_chars,rule ok)
qed

definition all_op_chars where
 "all_op_chars t a = (\<forall>v. a = Some v \<longrightarrow> opener_chars t v)"

lemma openers_chars_alt:
 assumes "all_op_chars t a" "all_op_chars t b"
 shows "all_op_chars t (a \<oplus>\<^sub>p b)"
 using assms by (cases a) (simp_all add: retry_def)

lemma openers_chars_case:
 assumes "all_op_chars t a"
 shows "opener_chars t (case_option Prose id a)"
 using assms by (cases a) (auto simp: all_op_chars_def)

lemma opening_chars:
 assumes ok: "valid_ref_word t (content l)"
 shows "opener_chars t (openLine t interrupt present l)"
proof -
 let ?p = "strip 4 l"
 let ?xs = "content ?p"
 let ?i = "column ?p - column l"
 let ?active = "interrupt \<and> present"
 have a: "all_op_chars t (map_option Quoted (peel QuoteFrame l))"
 proof (cases "peel QuoteFrame l")
  case None
  then show ?thesis by (simp add: all_op_chars_def)
 next
  case (Some q)
  then show ?thesis using peel_chars[OF Some ok] by (auto simp: all_op_chars_def)
 qed
 have b: "all_op_chars t (atx ?xs)"
   unfolding all_op_chars_def by (intro allI impI,erule oalpha_atx,rule ok)
 have c: "all_op_chars t (fence t ?i ?xs)"
   unfolding all_op_chars_def by (intro allI impI,erule oalpha_fence,rule ok)
 have e: "all_op_chars t (setext ?active ?xs)"
   by (auto simp: all_op_chars_def setext_def Let_def split: if_splits)
 have f: "all_op_chars t (thematic ?xs)"
   by (auto simp: all_op_chars_def thematic_def Let_def split: if_splits)
 have g: "all_op_chars t (listMarker l ?active)"
   unfolding all_op_chars_def by (intro allI impI,erule listMarker_chars,rule ok)
 show ?thesis
 proof (cases "blank ?p")
  case True
  then show ?thesis by (simp add: openLine_def Let_def)
 next
  case nonblank: False
  have d: "all_op_chars t (map_option (Literal \<circ> HtmlBlock) (htmlStart interrupt ?xs))"
    by (cases "htmlStart interrupt ?xs") (simp_all add: all_op_chars_def)
  show ?thesis
  proof (cases "?i \<ge> 4")
   case True
   show ?thesis unfolding openLine_def Let_def using nonblank True by (cases interrupt) simp_all
  next
   case False
   show ?thesis unfolding openLine_def Let_def if_not_P[OF nonblank] if_not_P[OF False]
     by (rule openers_chars_case, rule openers_chars_alt[OF a], rule openers_chars_alt[OF b],
         rule openers_chars_alt[OF c], rule openers_chars_alt[OF d], rule openers_chars_alt[OF e], rule openers_chars_alt[OF f g])
  qed
 qed
qed

lemma open_heading_chars: "openLine t False True l = Heading k txt \<Longrightarrow> valid_ref_word t (content l) \<Longrightarrow> valid_ref_word t txt"
 by (drule opening_chars[where interrupt=False and present=True], simp)

lemma open_fenced_chars: "openLine t False True l = Literal (Fenced c k i info) \<Longrightarrow> valid_ref_word t (content l) \<Longrightarrow> valid_ref_word t info"
 by (drule opening_chars[where interrupt=False and present=True], simp)

lemma open_quoted_chars: "openLine t False True l = Quoted q \<Longrightarrow> valid_ref_word t (content l) \<Longrightarrow> valid_ref_word t (content q)"
 by (drule opening_chars[where interrupt=False and present=True], simp)

lemma open_item_chars: "openLine t False True l = Item d st w q \<Longrightarrow> valid_ref_word t (content l) \<Longrightarrow> valid_ref_word t (content q)"
 by (drule opening_chars[where interrupt=False and present=True], simp)

definition rows_mass :: "linesCM \<Rightarrow> nat" where
 "rows_mass rows = sum_list (map (\<lambda>x. Suc (colmass x)) rows)"

lemma rows_mass_Nil [simp]: "rows_mass [] = 0" by (simp add: rows_mass_def)
lemma rows_mass_Cons [simp]: "rows_mass (x#xs) = Suc (colmass x + rows_mass xs)"
 by (simp add: rows_mass_def)
lemma rows_mass_append [simp]: "rows_mass (xs@ys) = rows_mass xs + rows_mass ys"
 by (simp add: rows_mass_def sum_list_append)

primrec leaf_mass :: "block \<Rightarrow> nat" where
 "leaf_mass (Paragraph xs) = Suc (length xs)"
| "leaf_mass (Header k xs) = Suc (length xs)"
| "leaf_mass Thematic = 1"
| "leaf_mass (CodeBlock info xs) = Suc (length info + length xs)"
| "leaf_mass (RawBlock xs) = Suc (length xs)"
| "leaf_mass (Quote bs) = Suc (sum_list (map leaf_mass bs))"
| "leaf_mass (Listing st b bss) = Suc (sum_list (map (\<lambda>ns. Suc (sum_list ns)) (map (map leaf_mass) bss)))"

definition leafK :: "tables \<Rightarrow> nat" where
 "leafK t = Suc (refK t)"

section \<open>Accounting for source and extracted content\<close>

definition text_mass :: "linesCM \<Rightarrow> nat" where
 "text_mass xs = sum_list (map (\<lambda>x. Suc (length x)) xs)"

lemma text_mass_empty [simp]: "text_mass [] = 0" by (simp add: text_mass_def)
lemma text_mass_cons [simp]: "text_mass (x#xs) = Suc (length x + text_mass xs)"
 by (simp add: text_mass_def)
lemma text_mass_append [simp]: "text_mass (xs@ys) = text_mass xs + text_mass ys"
 by (simp add: text_mass_def sum_list_append)
lemma text_mass_rev [simp]: "text_mass (rev xs) = text_mass xs"
 by (induction xs) (simp_all add: add_ac)
lemma with_lf: "length (concat (map (Cons lf) xs)) = text_mass xs" by (induction xs) simp_all
lemma with_lf_end: "length (concat (map (\<lambda>s. s@[lf]) xs)) = text_mass xs" by (induction xs) simp_all
lemma lineText_mass [simp]: "length (lineText acc) = text_mass acc"
 by (simp add: lineText_def with_lf_end)
lemma join_mass: "length (joinLines xs) \<le> text_mass xs"
 by (cases xs) (simp_all add: joinLines_def with_lf)
lemma strip_short: "length (content (strip n l)) \<le> colmass (content l)"
 by (rule order_trans[OF length_colmass strip_mass])

abbreviation opt_leaf_mass where
 "opt_leaf_mass v \<equiv> (case v of None \<Rightarrow> 0 | Some b \<Rightarrow> leaf_mass b)"

lemma refK_lower: "n \<le> refK t * n"
 using mult_le_mono1[OF refK_pos[of t], of n] by simp

lemma collect_space:
 assumes "collectDefs t ds acc = (env,txt)"
 shows "tape_mass env + length txt \<le> tape_mass ds + refK t * text_mass acc"
proof -
 have d: "tape_mass env + refK t * length txt \<le> tape_mass ds + refK t * length (joinLines (rev acc))"
   using assms unfolding collectDefs_def by (rule definitions_mass)
 have b: "refK t * length (joinLines (rev acc)) \<le> refK t * text_mass acc"
   using mult_le_mono2[OF join_mass[of "rev acc"], of "refK t"] by simp
 show ?thesis using d b refK_lower[of "length txt" t] by arith
qed

lemma end_space:
 assumes "endParagraph t ds acc xs = (v,env,rest)"
 shows "rest = xs \<and> opt_leaf_mass v + tape_mass env \<le> Suc (tape_mass ds + refK t * text_mass acc)"
proof -
 obtain e tx where h: "collectDefs t ds acc = (e,tx)" by (cases "collectDefs t ds acc") simp
 show ?thesis using assms collect_space[OF h] by (cases "tx=[]"; auto simp: endParagraph_def h Let_def; arith)
qed

lemma paragraph_space:
 assumes "parseParagraph xs t path ds acc = (v,env,rest)"
 shows "(\<exists>pre. xs = pre @ rest) \<and> opt_leaf_mass v + tape_mass env + refK t * rows_mass rest
   \<le> Suc (tape_mass ds + refK t * (text_mass acc + rows_mass xs))"
 using assms
proof (induction xs arbitrary: ds acc)
 case Nil
 then have end_nil: "endParagraph t ds acc [] = (v,env,rest)" by simp
 show ?case using end_space[OF end_nil] by auto
next
 case (Cons x xs)
 obtain l pres where vl: "view path (Line 0 x) = (l,pres)" by (cases "view path (Line 0 x)") simp
 let ?body = "dropWhile white (content l)"
 have bs: "length ?body \<le> colmass x"
   using length_dropWhile_le[of white "content l"] length_colmass[of "content l"] view_mass[OF vl] by arith
 have bb: "refK t * length ?body \<le> refK t * colmass x" by (rule mult_le_mono2[OF bs])
 have opstep: "openLine t True pres l \<noteq> Prose \<Longrightarrow> (\<And>k. openLine t True pres l \<noteq> Underline k) \<Longrightarrow>
   endParagraph t ds acc (x#xs) = (v,env,rest)"
   using Cons.prems by (cases "openLine t True pres l"; simp_all add: vl Let_def; blast)
 show ?case
 proof (cases "openLine t True pres l = Prose")
  case True
  with Cons.prems have nx: "parseParagraph xs t path ds (?body#acc) = (v,env,rest)"
    by (simp add: vl Let_def)
  from Cons.IH[OF nx] obtain pre where pr: "xs=pre@rest" by blast
  have "(\<exists>pre. x#xs=pre@rest)" by (rule exI[of _ "x#pre"]) (simp add: pr)
  with Cons.IH[OF nx] bb show ?thesis by (auto simp: distrib_left; arith)
 next
  case notProse: False
  show ?thesis
  proof (cases "\<exists>k. openLine t True pres l = Underline k")
   case False
   then have h: "\<And>k. openLine t True pres l \<noteq> Underline k" by blast
   have ed: "endParagraph t ds acc (x#xs) = (v,env,rest)" by (rule opstep[OF notProse h])
   from end_space[OF ed] have r: "rest=x#xs" by simp
   have "(\<exists>pre. x#xs=pre@rest)" by (rule exI[of _ "[]"]) (simp add: r)
   with end_space[OF ed] show ?thesis by (auto simp: distrib_left; arith)
  next
   case True
   then obtain k where u: "openLine t True pres l = Underline k" by blast
   obtain e tx where dc: "collectDefs t ds acc=(e,tx)" by (cases "collectDefs t ds acc") simp
   show ?thesis
   proof (cases "tx=[]")
    case True
    with Cons.prems have nx: "parseParagraph xs t path e [?body] = (v,env,rest)"
      by (simp add: vl Let_def u dc)
    from Cons.IH[OF nx] obtain pre where pr: "xs=pre@rest" by blast
    have p: "(\<exists>pre. x#xs=pre@rest)" by (rule exI[of _ "x#pre"]) (simp add: pr)
    have fb: "refK t * (text_mass [?body] + rows_mass xs) \<le> refK t * rows_mass (x#xs)"
      by (rule mult_le_mono2) (use bs in simp)
    show ?thesis apply (rule conjI[OF p])
      using Cons.IH[OF nx, THEN conjunct2] collect_space[OF dc] fb
      by (simp only: distrib_left; arith)
   next
    case False
    with Cons.prems have id: "v=Some (Header k tx)" "env=e" "rest=xs"
      by (simp_all add: vl Let_def u dc)
    have "(\<exists>pre. x#xs=pre@rest)" by (rule exI[of _ "[x]"]) (simp add: id)
    with collect_space[OF dc] show ?thesis by (auto simp: id distrib_left; arith)
   qed
  qed
 qed
qed

section \<open>Literal leaves and the source prefix they consume\<close>

text \<open>Each retained line is charged to the corresponding source line.
This pointwise accounting matters for indented code, where the scanner
returns trailing blank lines to its caller. A closing fence may consume
one extra line without adding a line to the literal text.\<close>

inductive paid :: "linesCM \<Rightarrow> linesCM \<Rightarrow> linesCM \<Rightarrow> bool" where
 stopPaid: "paid [] xs xs"
| closePaid: "paid [] (x#xs) xs"
| keepPaid: "length s \<le> colmass x \<Longrightarrow> paid ws xs ys \<Longrightarrow> paid (s#ws) (x#xs) ys"

lemma paid_space: "paid ws xs ys \<Longrightarrow>
  (\<exists>pre. xs=pre@ys) \<and> text_mass ws + rows_mass ys \<le> rows_mass xs"
proof (induction rule: paid.induct)
 case (stopPaid xs)
 then show ?case by (auto intro!: exI[of _ "[]"])
next
 case (closePaid x xs)
 show ?case by (auto intro!: exI[of _ "[x]"])
next
 case (keepPaid s x ws xs ys)
 from keepPaid.IH obtain pre where p: "xs=pre@ys" by blast
 have "(\<exists>pre. x#xs=pre@ys)" by (rule exI[of _ "x#pre"]) (simp add: p)
 with keepPaid show ?case by (auto; arith)
qed

lemma rows_drop: "rows_mass (drop k xs) \<le> rows_mass xs"
proof -
 have "rows_mass (take k xs) + rows_mass (drop k xs) = rows_mass xs"
   by (subst rows_mass_append[symmetric]) simp
 then show ?thesis by arith
qed

lemma paid_prefix: "paid ws xs ys \<Longrightarrow>
  text_mass (take k ws) + rows_mass (drop k xs) \<le> rows_mass xs"
proof (induction arbitrary: k rule: paid.induct)
 case (stopPaid xs)
 then show ?case by (simp add: rows_drop)
next
 case (closePaid x xs)
 then show ?case by (simp only: take_Nil text_mass_empty add_0 rows_drop)
next
 case (keepPaid s x ws xs ys)
 show ?case
 proof (cases k)
  case 0
  then show ?thesis by simp
 next
  case (Suc j)
  with keepPaid.IH[of j] keepPaid.hyps(1) show ?thesis by (simp; arith)
 qed
qed

lemma action_short:
 assumes "literalAction kind l=Keep s \<or> literalAction kind l=FinalLine s"
 shows "length s \<le> colmass (content l)"
 using assms by (cases kind; auto simp: Let_def strip_short length_colmass split: if_splits)

lemma literal_paid:
 assumes "literalBody xs path kind None acc = (out,ys)"
 shows "\<exists>ws. rev out = rev acc @ ws \<and> paid ws xs ys"
 using assms
proof (induction xs arbitrary: acc)
 case Nil
 then show ?case by (intro exI[of _ "[]"]) (auto intro: paid.stopPaid)
next
 case (Cons x xs)
 obtain l pres where vl: "view path (Line 0 x) = (l,pres)" by (cases "view path (Line 0 x)") simp
 have h: "colmass (content l) \<le> colmass x" using view_mass[OF vl] by simp
 show ?case
 proof (cases "if pres then literalAction kind l else Leave")
  case (Keep s)
  have bs: "length s \<le> colmass x"
    by (rule order_trans[OF action_short h]) (use Keep in \<open>auto split: if_splits\<close>)
  from Cons.prems Keep have rec: "literalBody xs path kind None (s#acc)=(out,ys)"
    by (simp add: Let_def vl)
  from Cons.IH[OF rec] obtain ws where p: "rev out = rev (s#acc) @ ws" "paid ws xs ys" by blast
  show ?thesis by (rule exI[of _ "s#ws"]) (simp add: p paid.keepPaid[OF bs p(2)])
 next
  case (FinalLine s)
  have bs: "length s \<le> colmass x"
    by (rule order_trans[OF action_short h]) (use FinalLine in \<open>auto split: if_splits\<close>)
  from Cons.prems FinalLine have "out=s#acc" "ys=xs" by (simp_all add: Let_def vl)
  then show ?thesis by (intro exI[of _ "[s]"]) (auto intro: paid.keepPaid[OF bs] paid.stopPaid)
 next
  case CloseFence
  from Cons.prems CloseFence have "out=acc" "ys=xs" by (simp_all add: Let_def vl)
  then show ?thesis by (intro exI[of _ "[]"]) (auto intro: paid.closePaid)
 next
  case Leave
  from Cons.prems Leave have "out=acc" "ys=x#xs" by (simp_all add: Let_def vl)
  then show ?thesis by (intro exI[of _ "[]"]) (auto intro: paid.stopPaid)
 qed
qed

lemma charged_literal:
 assumes "m + rows_mass rest \<le> rows_mass src"
 shows "m + refK t * rows_mass rest \<le> refK t * rows_mass src"
 using mult_le_mono2[OF assms, of "refK t"] refK_lower[of m t]
 by (auto simp: distrib_left; arith)

lemma literal_space:
 assumes cap: "colmass (content l) \<le> colmass x"
   and prod: "openLine t False True l=Literal kind"
   and leaf: "literalLeaf path kind l (x#xs) = (b,rest)"
 shows "(\<exists>pre. xs=pre@rest) \<and> leaf_mass b + refK t * rows_mass rest
    \<le> Suc (refK t * rows_mass (x#xs))"
proof (cases kind)
 case (Fenced c k i info)
 obtain out ys where bd: "literalBody xs path kind None [] = (out,ys)" by (cases "literalBody xs path kind None []") simp
 have id: "b=CodeBlock info (lineText out)" "rest=ys"
   using leaf bd unfolding Fenced by (simp_all add: literalLeaf_def Let_def)
 have orig: "openLine t False True l=Literal (Fenced c k i info)" using prod Fenced by simp
 from open_fenced[OF orig] obtain raw where info: "info = unescape t raw" "length raw \<le> length (content (strip 4 l))" by blast
 have len: "length raw \<le> colmass x" using info strip_short[of 4 l] cap by arith
 have cost: "length info \<le> refK t * colmass x"
   unfolding info(1) by (rule order_trans[OF unescape_space mult_le_mono2[OF len]])
 from literal_paid[OF bd] obtain ws where w: "rev out = rev [] @ ws" "paid ws xs ys" by blast
 have h: "text_mass out + rows_mass ys \<le> rows_mass xs"
   using paid_space[OF w(2)] arg_cong[OF w(1),of text_mass] by simp
 show ?thesis using paid_space[OF w(2)] charged_literal[OF h, of t] cost
   by (auto simp: id distrib_left; arith)
next
 case (HtmlBlock e)
 have bl: "\<not>blank l" using open_html[of t True l e] prod HtmlBlock by simp
 let ?s = "content l"
 have cap': "length ?s \<le> colmass x" by (rule order_trans[OF length_colmass cap])
 show ?thesis
 proof (cases "htmlCloses e ?s")
  case True
  have id: "b=RawBlock (lineText [?s])" "rest=xs"
    using leaf bl True by (simp_all add: HtmlBlock literalLeaf_def Let_def)
  have pre: "\<exists>pre. xs=pre@rest" by (rule exI[of _ "[]"]) (simp add: id)
  have h: "text_mass [?s] + rows_mass xs \<le> rows_mass (x#xs)" by (simp add: cap')
  show ?thesis using pre charged_literal[OF h, of t] by (simp add: id)
 next
  case False
  obtain out ys where bd: "literalBody xs path kind None [?s] = (out,ys)" by (cases "literalBody xs path kind None [?s]") simp
  have id: "b=RawBlock (lineText out)" "rest=ys"
    using leaf bd bl False unfolding HtmlBlock by (simp_all add: literalLeaf_def Let_def)
  from literal_paid[OF bd] obtain ws where w: "rev out = rev [?s] @ ws" "paid ws xs ys" by blast
  have eq: "text_mass out = Suc (length ?s + text_mass ws)"
    using arg_cong[OF w(1), of text_mass] by simp
  have h: "text_mass out + rows_mass ys \<le> rows_mass (x#xs)"
    using paid_space[OF w(2)] eq cap' by (simp; arith)
  show ?thesis using paid_space[OF w(2)] charged_literal[OF h, of t] by (simp add: id)
 qed
next
 case Indented
 let ?s = "content (strip 4 l)"
 let ?P = "list_all horizontal"
 have orig: "openLine t False True l=Literal Indented" using prod Indented by simp
 have bl: "\<not>?P ?s" and col: "column l + 4 \<le> column (strip 4 l)"
   using open_indented[OF orig] by simp_all
 obtain out ys where bd: "literalBody xs path kind None [?s] = (out,ys)" by (cases "literalBody xs path kind None [?s]") simp
 let ?body = "dropWhile ?P out"
 have id: "b=CodeBlock [] (lineText ?body)" "rest=drop (length ?body) (x#xs)"
   using leaf bd col unfolding Indented by (simp_all add: literalLeaf_def Let_def)
 from literal_paid[OF bd] obtain ws where w: "rev out = rev [?s] @ ws" "paid ws xs ys" by blast
 have p: "paid (?s#ws) (x#xs) ys" by (rule paid.keepPaid[OF order_trans[OF strip_short cap] w(2)])
 have out: "out = rev ws @ [?s]" using arg_cong[OF w(1),of rev] by simp
 have len: "0 < length ?body" by (simp add: out dropWhile_append bl)
 obtain n where n: "length ?body=Suc n" using len by (cases "length ?body") auto
 have pre: "\<exists>pre. xs=pre@rest" by (rule exI[of _ "take n xs"]) (simp add: id n)
 have r: "rev ?body = take (length ?body) (?s#ws)"
   by (simp only: dropWhile_eq_drop rev_drop length_drop w(1) rev.simps append.simps)
 have h: "text_mass ?body + rows_mass rest \<le> rows_mass (x#xs)"
   using paid_prefix[OF p, of "length ?body"] by (simp add: id r[symmetric])
 show ?thesis using pre charged_literal[OF h, of t] by (simp add: id(1))
qed

section \<open>The complete leaf transition\<close>

lemma leaf_space_core:
 assumes cap: "colmass (content l) \<le> colmass x" and opn: "opn=openLine t False True l"
   and step: "leaf t path opn l ds (x#xs) = (v,env,rest)"
 shows "(\<exists>pre. xs=pre@rest) \<and>
   opt_leaf_mass v + tape_mass env + refK t * rows_mass rest
   \<le> Suc (tape_mass ds + refK t * rows_mass (x#xs))"
proof -
 let ?body = "dropWhile white (content l)"
 have para_step: "parseParagraph xs t path ds [?body] = (v,env,rest) \<Longrightarrow> ?thesis"
 proof -
  assume h: "parseParagraph xs t path ds [?body] = (v,env,rest)"
  have len: "length ?body \<le> colmass x"
    by (rule order_trans[OF length_dropWhile_le order_trans[OF length_colmass cap]])
  have m: "refK t * (text_mass [?body] + rows_mass xs) \<le> refK t * rows_mass (x#xs)"
    by (rule mult_le_mono2) (use len in simp)
  show ?thesis using paragraph_space[OF h] m by (intro conjI; (blast | arith))
 qed
 show ?thesis
 proof (cases opn)
  case RuleLine
  have id: "v=Some Thematic" "env=ds" "rest=xs" using step by (simp_all add: RuleLine leaf_def)
  have pre: "\<exists>pre. xs=pre@rest" by (rule exI[of _ "[]"]) (simp add: id)
  show ?thesis using pre by (auto simp: id distrib_left)
 next
  case (Heading k tx)
  have id: "v=Some (Header k tx)" "env=ds" "rest=xs" using step by (simp_all add: Heading leaf_def)
  have pre: "\<exists>pre. xs=pre@rest" by (rule exI[of _ "[]"]) (simp add: id)
  have prod: "openLine t False True l=Heading k tx" using opn Heading by simp
  have len: "length tx \<le> colmass x" using open_heading[OF prod] strip_short[of 4 l] cap by arith
  show ?thesis using pre len refK_lower[of "colmass x" t] by (auto simp: id distrib_left; arith)
 next
  case (Literal kind)
  obtain b ys where bd: "literalLeaf path kind l (x#xs)=(b,ys)" by (cases "literalLeaf path kind l (x#xs)") simp
  have id: "v=Some b" "env=ds" "rest=ys" using step by (simp_all add: Literal leaf_def bd Let_def)
  have prod: "openLine t False True l=Literal kind" using opn Literal by simp
  show ?thesis using literal_space[OF cap prod bd] by (auto simp: id; arith)
 next
  case BlankLine then show ?thesis using step by (intro para_step) (simp add: leaf_def)
 next
  case (Quoted q) then show ?thesis using step by (intro para_step) (simp add: leaf_def)
 next
  case (Item d st w q) then show ?thesis using step by (intro para_step) (simp add: leaf_def)
 next
  case (Underline k) then show ?thesis using step by (intro para_step) (simp add: leaf_def)
 next
  case Prose then show ?thesis using step by (intro para_step) (simp add: leaf_def)
 qed
qed

theorem leaf_space:
 assumes "src=x#xs" "colmass (content l) \<le> colmass x" "opn=openLine t False True l"
  "\<And>q. opn \<noteq> Quoted q" "\<And>d st w q. opn \<noteq> Item d st w q" "opn \<noteq> BlankLine"
  "leaf t path opn l ds src = (v,env,rest)"
 shows "(\<exists>pre. xs = pre @ rest) \<and>
   (case v of None \<Rightarrow> 0 | Some b \<Rightarrow> leaf_mass b) + tape_mass env + leafK t * rows_mass rest
   \<le> tape_mass ds + leafK t * rows_mass src"
proof -
 have step: "leaf t path opn l ds (x#xs)=(v,env,rest)" using assms(1,7) by simp
 have h: "(\<exists>pre. xs=pre@rest) \<and> opt_leaf_mass v + tape_mass env + refK t * rows_mass rest
   \<le> Suc (tape_mass ds + refK t * rows_mass (x#xs))" by (rule leaf_space_core[OF assms(2,3) step])
 then obtain pre where p: "xs=pre@rest" by blast
 have r: "rows_mass rest < rows_mass (x#xs)" by (simp add: p)
 show ?thesis unfolding assms(1) leafK_def using h r
   by (simp only: mult_Suc; intro conjI; (blast | arith))
qed

abbreviation rows_valid where "rows_valid t xs \<equiv> (\<forall>x\<in>set xs. valid_ref_word t x)"
primrec leaf_valid :: "tables \<Rightarrow> block \<Rightarrow> bool" where
 "leaf_valid t (Paragraph xs) = valid_ref_word t xs"
| "leaf_valid t (Header k xs) = (k \<le> 6 \<and> valid_ref_word t xs)"
| "leaf_valid t Thematic = True"
| "leaf_valid t (CodeBlock info xs) = (valid_ref_word t info \<and> valid_ref_word t xs)"
| "leaf_valid t (RawBlock xs) = valid_ref_word t xs"
| "leaf_valid t (Quote bs) = list_all id (map (leaf_valid t) bs)"
| "leaf_valid t (Listing st b bss) =
   ((\<forall>n. st=Some n \<longrightarrow> n < 10^9) \<and> list_all (list_all id) (map (map (leaf_valid t)) bss))"

lemma valid_quote [simp]: "leaf_valid t (Quote bs) \<longleftrightarrow> (\<forall>b\<in>set bs. leaf_valid t b)"
 by (simp add: list_all_iff)
lemma valid_listing [simp]: "leaf_valid t (Listing st b bss) \<longleftrightarrow>
 ((\<forall>n. st=Some n \<longrightarrow> n < 10^9) \<and> (\<forall>bs\<in>set bss. \<forall>x\<in>set bs. leaf_valid t x))"
 by (simp add: list_all_iff)

section \<open>Character invariants for line fields and reference extraction\<close>

lemma leaf_lf_char: "lf \<in> ref_chars t"
 using ref_chars_unicode[of t] by auto

lemma leaf_drop_chars:
 "valid_ref_word t xs \<Longrightarrow> valid_ref_word t (dropWhile p xs)" by (meson set_dropWhileD subsetD subsetI)

lemma lineText_valid:
 "rows_valid t acc \<Longrightarrow> valid_ref_word t (lineText acc)" by (auto simp: lineText_def leaf_lf_char)

lemma join_valid:
 "rows_valid t acc \<Longrightarrow> valid_ref_word t (joinLines acc)"
 by (cases acc; auto simp: joinLines_def leaf_lf_char)

lemma collect_valid:
 assumes "rows_valid t acc" "tape_valid t ds" "collectDefs t ds acc=(env,tx)"
 shows "valid_ref_word t tx \<and> tape_valid t env"
proof -
 have r: "rows_valid t (rev acc)" using assms(1) by simp
 show ?thesis using definitions_valid[OF join_valid[OF r] assms(2)] assms(3)
   unfolding collectDefs_def by blast
qed

lemma end_valid:
 assumes "rows_valid t acc" "tape_valid t ds" "endParagraph t ds acc xs=(v,env,rest)"
 shows "(\<forall>b. v=Some b \<longrightarrow> leaf_valid t b) \<and> tape_valid t env"
proof -
 obtain e tx where dc: "collectDefs t ds acc=(e,tx)" by (cases "collectDefs t ds acc") simp
 show ?thesis using collect_valid[OF assms(1,2) dc] assms(3)
   by (cases "tx=[]"; auto simp: endParagraph_def dc Let_def)
qed

lemma paragraph_valid:
 assumes "rows_valid t xs" "rows_valid t acc" "tape_valid t ds"
   "parseParagraph xs t path ds acc = (v,env,rest)"
 shows "(\<forall>b. v=Some b \<longrightarrow> leaf_valid t b) \<and> tape_valid t env"
 using assms
proof (induction xs arbitrary: ds acc)
 case Nil
 then have h: "endParagraph t ds acc [] = (v,env,rest)" by simp
 show ?case by (rule end_valid[OF Nil.prems(2,3) h])
next
 case (Cons x xs)
 obtain l pres where vl: "view path (Line 0 x) = (l,pres)" by (cases "view path (Line 0 x)") simp
 have xs: "rows_valid t xs" and x: "valid_ref_word t x" using Cons.prems(1) by simp_all
 let ?body = "dropWhile white (content l)"
 have bs: "valid_ref_word t ?body" by (rule leaf_drop_chars[OF view_chars[OF vl x]])
 have opstep: "openLine t True pres l \<noteq> Prose \<Longrightarrow> (\<And>k. openLine t True pres l \<noteq> Underline k) \<Longrightarrow>
   endParagraph t ds acc (x#xs) = (v,env,rest)"
   using Cons.prems(4) by (cases "openLine t True pres l"; simp_all add: vl Let_def; blast)
 show ?case
 proof (cases "openLine t True pres l = Prose")
  case True
  with Cons.prems(4) have nx: "parseParagraph xs t path ds (?body#acc) = (v,env,rest)"
    by (simp add: vl Let_def)
  have ac: "rows_valid t (?body#acc)" using bs Cons.prems(2) by simp
  show ?thesis by (rule Cons.IH[OF xs ac Cons.prems(3) nx])
 next
  case notProse: False
  show ?thesis
  proof (cases "\<exists>k. openLine t True pres l = Underline k")
   case False
   then have h: "\<And>k. openLine t True pres l \<noteq> Underline k" by blast
   show ?thesis by (rule end_valid[OF Cons.prems(2,3) opstep[OF notProse h]])
  next
   case True
   then obtain k where u: "openLine t True pres l = Underline k" by blast
   obtain e tx where dc: "collectDefs t ds acc=(e,tx)" by (cases "collectDefs t ds acc") simp
   have chars: "valid_ref_word t tx" "tape_valid t e"
     using collect_valid[OF Cons.prems(2,3) dc] by simp_all
   show ?thesis
   proof (cases "tx=[]")
    case True
    with Cons.prems(4) have nx: "parseParagraph xs t path e [?body] = (v,env,rest)"
      by (simp add: vl Let_def u dc)
    have ac: "rows_valid t [?body]" using bs by simp
    show ?thesis by (rule Cons.IH[OF xs ac chars(2) nx])
   next
    case False
    with Cons.prems(4) have id: "v=Some (Header k tx)" "env=e" by (simp_all add: vl Let_def u dc)
    have k: "k \<le> 6" using open_underline[OF u] by arith
    show ?thesis by (simp add: id chars k)
   qed
  qed
 qed
qed

lemma action_valid:
 assumes "valid_ref_word t (content l)" "literalAction kind l=Keep s \<or> literalAction kind l=FinalLine s"
 shows "valid_ref_word t s"
 using assms by (cases kind; auto simp: Let_def split: if_splits; meson strip_chars subsetD)

lemma body_valid:
 assumes "rows_valid t xs" "rows_valid t acc"
   "\<And>p. fl = Some p \<Longrightarrow> valid_ref_word t (content p)"
   "literalBody xs path kind fl acc = (out,ys)"
 shows "rows_valid t out"
 using assms
proof (induction xs arbitrary: acc fl)
 case Nil
 then show ?case by simp
next
 case (Cons x xs)
 obtain l pres where vl: "(case fl of None \<Rightarrow> view path (Line 0 x) | Some p \<Rightarrow> (p,True))=(l,pres)"
   by (cases "(case fl of None \<Rightarrow> view path (Line 0 x) | Some p \<Rightarrow> (p,True))") simp
 have xs: "rows_valid t xs" and x: "valid_ref_word t x" using Cons.prems(1) by simp_all
 have h: "valid_ref_word t (content l)"
 proof (cases fl)
  case None
  with vl have i: "view path (Line 0 x)=(l,pres)" by simp
  show ?thesis by (rule view_chars[OF i x])
 next
  case (Some p)
  with vl have "fl=Some l" by simp
  then show ?thesis by (rule Cons.prems(3))
 qed
 show ?case
 proof (cases "if pres then literalAction kind l else Leave")
  case (Keep s)
  have bs: "valid_ref_word t s" by (rule action_valid[OF h]) (use Keep in \<open>auto split: if_splits\<close>)
  from Cons.prems(4) Keep have rec: "literalBody xs path kind None (s#acc)=(out,ys)"
    by (simp add: Let_def vl)
  have ac: "rows_valid t (s#acc)" using bs Cons.prems(2) by simp
  show ?thesis by (rule Cons.IH[OF xs ac _ rec]) simp
 next
  case (FinalLine s)
  have bs: "valid_ref_word t s"
    by (rule action_valid[OF h]) (use FinalLine in \<open>auto split: if_splits\<close>)
  from Cons.prems(4) FinalLine have "out=s#acc" by (simp add: Let_def vl)
  with bs Cons.prems(2) show ?thesis by simp
 next
  case CloseFence
  from Cons.prems(4) CloseFence have "out=acc" by (simp add: Let_def vl)
  with Cons.prems(2) show ?thesis by simp
 next
  case Leave
  from Cons.prems(4) Leave have "out=acc" by (simp add: Let_def vl)
  with Cons.prems(2) show ?thesis by simp
 qed
qed

lemma literal_valid:
 assumes rows: "rows_valid t (x#xs)" and l: "valid_ref_word t (content l)"
   and prod: "openLine t False True l=Literal kind"
   and h: "literalLeaf path kind l (x#xs)=(b,ys)"
 shows "leaf_valid t b"
proof -
 have ok: "rows_valid t out" if "literalBody (x#xs) path kind (Some l) []=(out,rest)"
   for out rest by (rule body_valid[OF rows _ _ that]) (use l in auto)
 show ?thesis
 proof (cases kind)
  case (Fenced c k i info)
  obtain out rest where bd: "literalBody xs path kind None []=(out,rest)"
    by (cases "literalBody xs path kind None []") simp
  have out: "rows_valid t out" by (rule body_valid[OF _ _ _ bd]) (use rows in auto)
  have prod': "openLine t False True l=Literal (Fenced c k i info)" using prod Fenced by simp
  have field: "valid_ref_word t info" by (rule open_fenced_chars[OF prod' l])
  have id: "b=CodeBlock info (lineText out)"
    using h bd unfolding Fenced by (simp add: literalLeaf_def Let_def)
  show ?thesis by (simp add: id lineText_valid[OF out] field)
 next
  case (HtmlBlock e)
  obtain out rest where bd: "literalBody (x#xs) path kind (Some l) []=(out,rest)"
    by (cases "literalBody (x#xs) path kind (Some l) []") simp
  have id: "b=RawBlock (lineText out)"
    using h bd unfolding HtmlBlock by (simp add: literalLeaf_def Let_def del: literalBody.simps)
  show ?thesis by (simp add: id lineText_valid[OF ok[OF bd]])
 next
  case Indented
  obtain out rest where bd: "literalBody (x#xs) path kind (Some l) []=(out,rest)"
    by (cases "literalBody (x#xs) path kind (Some l) []") simp
  have id: "b=CodeBlock [] (lineText (dropWhile (list_all horizontal) out))"
    using h bd unfolding Indented by (simp add: literalLeaf_def Let_def del: literalBody.simps)
  have body: "rows_valid t (dropWhile (list_all horizontal) out)"
    using ok[OF bd] by (meson set_dropWhileD)
  show ?thesis by (simp add: id lineText_valid[OF body])
 qed
qed

theorem leaf_chars:
 assumes "rows_valid t (x#xs)" "valid_ref_word t (content l)" "tape_valid t ds"
   "opn = openLine t False True l" "colmass (content l) \<le> colmass x"
   "leaf t path opn l ds (x#xs) = (v,env,rest)"
 shows "(\<forall>b. v=Some b \<longrightarrow> leaf_valid t b) \<and> tape_valid t env \<and> rows_valid t rest"
proof -
 from leaf_space_core[OF assms(5,4,6)] obtain pre where p: "xs=pre@rest" by blast
 have r: "rows_valid t rest" using assms(1) p by simp
 have para_step: "parseParagraph xs t path ds [dropWhile white (content l)]=(v,env,rest) \<Longrightarrow> ?thesis"
 proof -
  assume h: "parseParagraph xs t path ds [dropWhile white (content l)]=(v,env,rest)"
  have ac: "rows_valid t [dropWhile white (content l)]"
    using leaf_drop_chars[OF assms(2), of white] by simp
  have xs: "rows_valid t xs" using assms(1) by simp
  show ?thesis using paragraph_valid[OF xs ac assms(3) h] r by blast
 qed
 show ?thesis
 proof (cases opn)
  case RuleLine
  then show ?thesis using assms(3,6) r by (auto simp: leaf_def)
 next
  case (Heading k tx)
  have prod: "openLine t False True l=Heading k tx" using assms(4) Heading by simp
  have id: "v=Some (Header k tx)" "env=ds" using assms(6) by (simp_all add: Heading leaf_def)
  show ?thesis using open_heading[OF prod] open_heading_chars[OF prod assms(2)] assms(3) r by (simp add: id)
 next
  case (Literal kind)
  obtain b ys where bd: "literalLeaf path kind l (x#xs)=(b,ys)" by (cases "literalLeaf path kind l (x#xs)") simp
  have id: "v=Some b" "env=ds" using assms(6) by (simp_all add: Literal leaf_def bd Let_def)
  have prod: "openLine t False True l=Literal kind" using assms(4) Literal by simp
  show ?thesis using literal_valid[OF assms(1,2) prod bd] assms(3) r by (simp add: id)
 next
  case BlankLine then show ?thesis using assms(6) by (intro para_step) (simp add: leaf_def)
 next
  case (Quoted q) then show ?thesis using assms(6) by (intro para_step) (simp add: leaf_def)
 next
  case (Item d st w q) then show ?thesis using assms(6) by (intro para_step) (simp add: leaf_def)
 next
  case (Underline k) then show ?thesis using assms(6) by (intro para_step) (simp add: leaf_def)
 next
  case Prose then show ?thesis using assms(6) by (intro para_step) (simp add: leaf_def)
 qed
qed

section \<open>Amortized size of all block and definition payloads\<close>

abbreviation forestB_mass where "forestB_mass bs \<equiv> sum_list (map leaf_mass bs)"
definition sib_mass where "sib_mass s = forestB_mass (flushB s)"
lemma empty_mass [simp]: "sib_mass emptyB = 0" by (simp add: sib_mass_def flushB_def)
lemma blank_mass [simp]: "sib_mass (blankB s) = sib_mass s"
 by (simp add: sib_mass_def blankB_def flushB_def split: option.splits batch.splits)
lemma add_mass:
 "sib_mass (addB s v) = sib_mass s + (case v of None \<Rightarrow> 0 | Some b \<Rightarrow> leaf_mass b)"
 by (cases v) (simp_all add: sib_mass_def addB_def flushB_def add.commute)
lemma quote_mass:
 "sib_mass (addB s (Some (Quote (rev (flushB c))))) = sib_mass s + Suc (sib_mass c)"
 by (subst add_mass) (simp add: mass_rev sib_mass_def)
lemma item_growth:
 "sib_mass s + sib_mass c \<le> sib_mass (addItem s d k c) \<and>
  sib_mass (addItem s d k c) \<le> sib_mass s + sib_mass c + 2"
proof (cases "pendingB s")
 case None
 then show ?thesis
  by (simp add: sib_mass_def addItem_def flushB_def mass_rev Let_def add_ac)
next
 case (Some b)
 obtain e start old items where b: "b=Batch e start old items" by (cases b) auto
 show ?thesis
  by (cases "e=d") (simp_all add: Some b sib_mass_def addItem_def flushB_def
       mass_rev Let_def sum_list_append add_ac comp_def)
qed

text \<open>A recursive call either uses a nonhorizontal marker in the current
physical line or consumes at least one line. The measured first line has
already been stripped if it belongs to a newly entered container.\<close>
primrec ticksB :: "linesCM \<Rightarrow> nat" where
 "ticksB [] = 0"
| "ticksB (x#xs) = Suc (ink x + ticksB xs)"
lemma ticksB_append [simp]: "ticksB (xs@ys) = ticksB xs + ticksB ys" by (induction xs) simp_all

fun needB :: "line option \<Rightarrow> linesCM \<Rightarrow> nat" where
 "needB None src = ticksB src"
| "needB (Some l) [] = 0"
| "needB (Some l) (x#xs) = Suc (ink (content l) + ticksB xs)"

fun fitsB :: "line option \<Rightarrow> linesCM \<Rightarrow> bool" where
 "fitsB None src = True"
| "fitsB (Some l) [] = True"
| "fitsB (Some l) (x#xs) = (colmass (content l) \<le> colmass x)"

fun creditB :: "tables \<Rightarrow> cursorB \<Rightarrow> nat" where
 "creditB t (Cursor s ds src) = sib_mass s + tape_mass ds + leafK t * rows_mass src + 2 * ticksB src"
fun remainingB :: "cursorB \<Rightarrow> nat" where
 "remainingB (Cursor s ds ys) = ticksB ys"

lemma sequence_budget:
 assumes fuel: "needB fl src \<le> n" and fits: "fitsB fl src"
 shows "creditB t (sequenceB n t path fl e (Cursor s ds src)) \<le>
   sib_mass s + tape_mass ds + leafK t * rows_mass src + 2 * needB fl src \<and>
   remainingB (sequenceB n t path fl e (Cursor s ds src)) \<le>
     (case fl of None \<Rightarrow> ticksB src | Some _ \<Rightarrow> ticksB (tl src))"
 using fuel fits
proof (induction n arbitrary: path fl e s ds src)
 case 0
 then show ?case by (cases src; cases fl) simp_all
next
 case (Suc n)
 show ?case
 proof (cases src)
  case Nil
  then show ?thesis by (cases fl) simp_all
 next
  case src: (Cons x xs)
  let ?i = "case fl of None \<Rightarrow> ink x | Some q \<Rightarrow> ink (content q)"
  let ?N = "Suc (?i + ticksB xs)"
  have need: "needB fl src = ?N" by (cases fl) (simp_all add: src)
  have n: "?N \<le> Suc n" using Suc.prems(1) need by simp
  have after: "ticksB xs \<le> (case fl of None \<Rightarrow> ticksB src | Some _ \<Rightarrow> ticksB (tl src))"
    by (cases fl) (simp_all add: src)
  obtain l pr where read: "(case fl of None \<Rightarrow> view path (Line 0 x) | Some p \<Rightarrow> (p,True)) = (l,pr)"
    by (cases "case fl of None \<Rightarrow> view path (Line 0 x) | Some p \<Rightarrow> (p,True)") auto
  have good: "colmass (content l) \<le> colmass x \<and> ink (content l) \<le> ?i"
   using read Suc.prems(2) by (cases fl) (auto simp: src dest: view_mass)
  have resume: "creditB t (sequenceB n t path None z (Cursor u env ys)) \<le>
       sib_mass u + tape_mass env + leafK t * rows_mass ys + 2 * ticksB ys \<and>
       remainingB (sequenceB n t path None z (Cursor u env ys)) \<le>
       (case fl of None \<Rightarrow> ticksB src | Some _ \<Rightarrow> ticksB (tl src))"
    if y: "ticksB ys \<le> ticksB xs" for z u env ys
  proof -
   have small: "needB None ys \<le> n" using n y by simp
   note ih = Suc.IH[OF small, of path z u env]
   show ?thesis using ih y after by (simp; arith)
  qed
  let ?P = "\<lambda>z. creditB t z \<le> sib_mass s + tape_mass ds + leafK t * rows_mass src + 2 * needB fl src \<and>
     remainingB z \<le> (case fl of None \<Rightarrow> ticksB src | Some _ \<Rightarrow> ticksB (tl src))"
  have nested: "?P (sequenceB n t path None False (Cursor (join child) env ys))"
    if smaller: "colmass (content q) \<le> colmass (content l) \<and> ink (content q) < ink (content l)"
    and child: "sequenceB n t (path@[f]) (Some q) z (Cursor emptyB ds src) = Cursor child env ys"
    and inc: "sib_mass (join child) \<le> sib_mass s + sib_mass child + 2"
    for q f z child env ys join
  proof -
   have drop: "needB (Some q) src < needB fl src"
    using good smaller need by (simp only: src needB.simps; arith)
   have enough: "needB (Some q) src \<le> n" using drop Suc.prems(1) by arith
   have ok: "fitsB (Some q) src" using smaller good by (simp add: src; arith)
   note branch = Suc.IH[OF enough ok, of "path@[f]" z emptyB ds]
   have bound: "sib_mass child + tape_mass env + leafK t * rows_mass ys + 2*ticksB ys \<le>
                     tape_mass ds + leafK t * rows_mass src + 2*needB (Some q) src"
    and rest: "ticksB ys \<le> ticksB xs"
     using branch child src by (simp_all)
   show ?thesis using resume[OF rest, of False "join child" env] bound drop inc by arith
  qed
  let ?op = "openLine t False True l"
  have simple: "?P (case leaf t path ?op l ds src of (v,env,ys) \<Rightarrow>
      sequenceB n t path None False (Cursor (addB s v) env ys))"
    if nq: "\<And>q. ?op \<noteq> Quoted q" and ni: "\<And>d k w q. ?op \<noteq> Item d k w q" and nb: "?op \<noteq> BlankLine"
  proof -
   obtain v env ys where leaf: "leaf t path ?op l ds src = (v,env,ys)" by (metis prod.exhaust)
   note parts = leaf_space[OF src good[THEN conjunct1] HOL.refl nq ni nb leaf]
   obtain pre where eq: "xs = pre @ ys" using parts by blast
   have rem: "ticksB ys \<le> ticksB xs" by (simp add: eq)
   have inc: "sib_mass (addB s v) + tape_mass env + leafK t * rows_mass ys \<le>
     sib_mass s + tape_mass ds + leafK t * rows_mass src"
      using parts by (simp only: add_mass; arith)
   have budget: "ticksB ys \<le> needB fl src" using rem need by simp
   show ?thesis using resume[OF rem, of False "addB s v" env] inc budget by (simp only: leaf case_prod_conv; arith)
  qed
  show ?thesis
  proof (cases pr)
   case False
   with read have no: "fl=None" by (cases fl) auto
   with read False show ?thesis by (simp add: src)
  next
   case True
   have eq: "(case fl of None \<Rightarrow> view path (Line 0 x) | Some p \<Rightarrow> (p,True)) = (l,True)"
    using read True by simp
   show ?thesis
   proof (cases ?op)
    case BlankLine
    show ?thesis
    proof (cases "e \<and> fl=None")
     case True
     then show ?thesis using eq BlankLine by (simp add: src)
    next
     case False
     have p: "?P (sequenceB n t path None e (Cursor (blankB s) ds xs))"
       using resume[OF order_refl, of e "blankB s" ds] need
       by (simp add: src algebra_simps; arith)
     show ?thesis using p by (simp add: src eq BlankLine False)
    qed
   next
    case (Quoted q)
    obtain c env ys where sub: "sequenceB n t (path@[QuoteFrame]) (Some q) False (Cursor emptyB ds src) = Cursor c env ys"
     by (cases "sequenceB n t (path@[QuoteFrame]) (Some q) False (Cursor emptyB ds src)") auto
    have p: "?P (sequenceB n t path None False (Cursor (addB s (Some (Quote (rev (flushB c))))) env ys))"
      by (rule nested[OF quoted_mass[OF Quoted] sub, where join="\<lambda>k. addB s (Some (Quote (rev (flushB k))))"]) (simp add: quote_mass)
    show ?thesis using p sub by (simp add: src eq Quoted)
   next
    case (Item d start w q)
    obtain c env ys where sub: "sequenceB n t (path@[ItemFrame w]) (Some q) (blank q) (Cursor emptyB ds src) = Cursor c env ys"
     by (cases "sequenceB n t (path@[ItemFrame w]) (Some q) (blank q) (Cursor emptyB ds src)") auto
    have p: "?P (sequenceB n t path None False (Cursor (addItem s d start c) env ys))"
      by (rule nested[OF item_mass[OF Item] sub, where join="addItem s d start"]) (rule item_growth[THEN conjunct2])
    show ?thesis using p sub by (simp add: src eq Item)
   next
    case Literal
    have h: "?P (case leaf t path ?op l ds src of (v,env,ys) \<Rightarrow>
       sequenceB n t path None False (Cursor (addB s v) env ys))"
      by (rule simple) (simp_all add: Literal)
    show ?thesis using h by (simp add: src eq Literal)
   next
    case Heading
    have h: "?P (case leaf t path ?op l ds src of (v,env,ys) \<Rightarrow>
       sequenceB n t path None False (Cursor (addB s v) env ys))"
      by (rule simple) (simp_all add: Heading)
    show ?thesis using h by (simp add: src eq Heading)
   next
    case Underline
    have h: "?P (case leaf t path ?op l ds src of (v,env,ys) \<Rightarrow>
       sequenceB n t path None False (Cursor (addB s v) env ys))"
      by (rule simple) (simp_all add: Underline)
    show ?thesis using h by (simp add: src eq Underline)
   next
    case RuleLine
    have h: "?P (case leaf t path ?op l ds src of (v,env,ys) \<Rightarrow>
       sequenceB n t path None False (Cursor (addB s v) env ys))"
      by (rule simple) (simp_all add: RuleLine)
    show ?thesis using h by (simp add: src eq RuleLine)
   next
    case Prose
    have h: "?P (case leaf t path ?op l ds src of (v,env,ys) \<Rightarrow>
       sequenceB n t path None False (Cursor (addB s v) env ys))"
      by (rule simple) (simp_all add: Prose)
    show ?thesis using h by (simp add: src eq Prose)
   qed
  qed
 qed
qed

section \<open>From physical lines to the complete block forest\<close>

primrec physical :: "linesCM \<Rightarrow> nat" where
 "physical [] = 0"
| "physical (x#xs) = Suc (length x + physical xs)"

lemma physical_rev: "physical (rev xs) = physical xs"
proof -
 have h: "physical (xs @ ys) = physical xs + physical ys" for xs ys
  by (induction xs) auto
 show ?thesis by (induction xs) (simp_all add: h add_ac)
qed

lemma count_split:
 "physical (splitGlyphs xs k cur acc) = Suc (length xs + length cur + physical acc)"
 by (induction xs arbitrary: cur acc) (simp_all add: physical_rev del: rev.simps split: if_splits)

definition rowsOf where
 "rowsOf xs = (let src=splitGlyphs xs lf [] [] in if xs=[] \<or> last xs=lf then butlast src else src)"

lemma physical_rows: "physical (rowsOf xs) \<le> Suc (length xs)"
proof -
 have h: "physical (butlast ys) \<le> physical ys" for ys
  by (induction ys) (auto split: if_splits)
 show ?thesis using h[of "splitGlyphs xs lf [] []"]
  by (auto simp: rowsOf_def count_split Let_def)
qed

lemma physical_ticks: "ticksB rows \<le> physical rows"
 by (induction rows) (auto intro: add_mono ink_length)

lemma physical_cols: "rows_mass rows \<le> 4 * physical rows"
proof (induction rows)
 case Nil
 then show ?case by simp
next
 case (Cons x xs)
 show ?case using Cons.IH colmass_length[of x] by (simp; arith)
qed

lemma ticks_rows: "ticksB (rowsOf xs) \<le> Suc (length xs)"
 by (rule order_trans[OF physical_ticks physical_rows])

lemma cols_rows: "rows_mass (rowsOf xs) \<le> 4 * Suc (length xs)"
 using physical_cols[of "rowsOf xs"] physical_rows[of xs] by arith

definition blocksK where "blocksK t = 4 * leafK t + 2"
definition initialB where "initialB xs = Cursor emptyB [] (rowsOf xs)"
definition finalB where
 "finalB t xs = sequenceB (Suc (2 * length xs)) t [] None False (initialB xs)"

lemma block_credit:
 "creditB t (finalB t xs) \<le> blocksK t * Suc (length xs)"
proof -
 have ink: "needB None (rowsOf xs) \<le> Suc (2 * length xs)"
  using ticks_rows[of xs] by simp
 have a: "creditB t (finalB t xs) \<le> leafK t * rows_mass (rowsOf xs) + 2 * ticksB (rowsOf xs)"
   using sequence_budget[OF ink, of t "[]" False emptyB "[]"]
   by (simp add: finalB_def initialB_def)
 have b: "leafK t * rows_mass (rowsOf xs) \<le> leafK t * (4 * Suc (length xs))"
   by (rule mult_left_mono[OF cols_rows]) simp
 have total: "blocksK t * Suc (length xs) = leafK t * (4 * Suc (length xs)) + 2 * Suc (length xs)"
   by (simp add: blocksK_def algebra_simps)
 show ?thesis unfolding total using a b ticks_rows[of xs] by arith
qed

lemma extract_eq:
 "extractBlocks t xs = (case finalB t xs of Cursor s ds rest \<Rightarrow> (rev (flushB s),rev ds))"
 by (simp add: extractBlocks_def finalB_def initialB_def rowsOf_def Let_def)

theorem extraction_mass:
 assumes "extractBlocks t xs = (bs,ds)"
 shows "forestB_mass bs + tape_mass ds \<le> blocksK t * Suc (length xs)"
 using assms block_credit[of t xs] unfolding extract_eq
 by (cases "finalB t xs") (auto simp: mass_rev sib_mass_def; arith)

lemma norm_acc_length:
 "length (normalizeAcc xs cr acc) \<le> length xs + length acc"
proof (induction xs arbitrary: cr acc)
 case Nil
 then show ?case by simp
next
 case (Cons c cs)
 let ?a = "if c=lf \<and> cr then acc else (if c=13 then lf else scalar c)#acc"
 have le: "length ?a \<le> Suc (length acc)" by simp
 show ?case using Cons.IH[of "c=13" ?a] le by (simp only: normalizeAcc.simps length_Cons; arith)
qed

lemma norm_length: "length (normalize xs) \<le> length xs"
 using norm_acc_length[of xs False "[]"] by (simp add: normalize_def)

theorem normalized_extraction:
 assumes "extractBlocks t (normalize xs) = (bs,ds)"
 shows "forestB_mass bs + tape_mass ds \<le> blocksK t * Suc (length xs)"
 by (rule order_trans[OF extraction_mass[OF assms]]) (simp add: norm_length)

section \<open>Defunctionalizing container recursion\<close>

text \<open>A suspended caller has one return instruction and its already
constructed siblings. No caller retains a copy of the input, the reference
table, an inherited path or an absolute fuel counter. Spent slots remember
the distances between fuel levels in unary. A return crosses these slots to
restore exactly the fuel of its continuation.\<close>

datatype return_kind = RQuote | RItem nat "nat option" nat
datatype block_slot = Spent | Saved return_kind siblings

fun as_frame :: "return_kind \<Rightarrow> frame" where
 "as_frame RQuote = QuoteFrame"
| "as_frame (RItem d start w) = ItemFrame w"

fun stack_path :: "block_slot list \<Rightarrow> pathCM" where
 "stack_path [] = []"
| "stack_path (Spent # ks) = stack_path ks"
| "stack_path (Saved r s # ks) = stack_path ks @ [as_frame r]"

fun resumeB :: "return_kind \<Rightarrow> siblings \<Rightarrow> cursorB \<Rightarrow> cursorB" where
 "resumeB RQuote s (Cursor child ds xs) =
   Cursor (addB s (Some (Quote (rev (flushB child))))) ds xs"
| "resumeB (RItem d start w) s (Cursor child ds xs) =
   Cursor (addItem s d start child) ds xs"

datatype decisionB = StopB | AdvanceB bool cursorB
   | DescendB return_kind siblings line bool cursorB

definition decision :: "tables \<Rightarrow> pathCM \<Rightarrow> line option \<Rightarrow> bool
   \<Rightarrow> cursorB \<Rightarrow> decisionB" where
 "decision t path fl e c =
   (case c of Cursor s ds src \<Rightarrow> (case src of [] \<Rightarrow> StopB | x#xs \<Rightarrow>
     (let (l,present) = (case fl of None \<Rightarrow> view path (Line 0 x) | Some p \<Rightarrow> (p,True))
     in if \<not>present then StopB else
        (case openLine t False True l of
          BlankLine \<Rightarrow> (if e \<and> fl=None then StopB else AdvanceB e (Cursor (blankB s) ds xs))
        | Quoted q \<Rightarrow> DescendB RQuote s q False (Cursor emptyB ds src)
        | Item d start w body \<Rightarrow>
            DescendB (RItem d start w) s body (blank body) (Cursor emptyB ds src)
        | opn \<Rightarrow> (let (v,env,rest) = leaf t path opn l ds src
                  in AdvanceB False (Cursor (addB s v) env rest))))))"

fun expandB :: "nat \<Rightarrow> tables \<Rightarrow> pathCM \<Rightarrow> cursorB \<Rightarrow> decisionB \<Rightarrow> cursorB" where
 "expandB n t path c StopB = c"
| "expandB n t path c (AdvanceB e z) = sequenceB n t path None e z"
| "expandB n t path c (DescendB r s p b z) =
   sequenceB n t path None False
     (resumeB r s (sequenceB n t (path @ [as_frame r]) (Some p) b z))"

lemma sequence_unfold:
 "sequenceB (Suc n) t path fl e c = expandB n t path c (decision t path fl e c)"
proof (cases c)
 case (Cursor s ds src)
 show ?thesis
 proof (cases src)
  case Nil
  then show ?thesis by (simp add: Cursor decision_def)
 next
  case (Cons x xs)
  obtain l present where l: "(case fl of None \<Rightarrow> view path (Line 0 x) | Some p \<Rightarrow> (p,True)) = (l,present)"
    by (rule prod.exhaust)
  show ?thesis by (cases "openLine t False True l")
     (simp_all add: Cursor Cons decision_def l split: if_splits cursorB.splits prod.splits)
 qed
qed

datatype block_machine =
   InvokeB nat "line option" bool cursorB "block_slot list"
 | YieldB nat cursorB "block_slot list"

fun block_step :: "tables \<Rightarrow> block_machine \<Rightarrow> block_machine option" where
 "block_step t (InvokeB 0 fl e c ks) = Some (YieldB 0 c ks)"
| "block_step t (InvokeB (Suc n) fl e c ks) =
   (case decision t (stack_path ks) fl e c of
      StopB \<Rightarrow> Some (YieldB (Suc n) c ks)
    | AdvanceB b z \<Rightarrow> Some (InvokeB n None b z (Spent#ks))
    | DescendB r s p b z \<Rightarrow> Some (InvokeB n (Some p) b z (Saved r s#ks)))"
| "block_step t (YieldB n c []) = None"
| "block_step t (YieldB n c (Spent#ks)) = Some (YieldB (Suc n) c ks)"
| "block_step t (YieldB n c (Saved r s#ks)) =
     Some (InvokeB n None False (resumeB r s c) (Spent#ks))"

text \<open>With dictionaries t, the left block state reaches the right state.\<close>

inductive block_run ::
  "tables \<Rightarrow> block_machine \<Rightarrow> block_machine \<Rightarrow> bool"
  ("_ \<turnstile>\<^sub>B _ \<longrightarrow>\<^sup>* _" [51, 51, 51] 50)
  for t where
  idle:
   "t \<turnstile>\<^sub>B u \<longrightarrow>\<^sup>* u"
| take_step:
   "block_step t u = Some v \<Longrightarrow>
    t \<turnstile>\<^sub>B v \<longrightarrow>\<^sup>* w \<Longrightarrow>
    t \<turnstile>\<^sub>B u \<longrightarrow>\<^sup>* w"

lemma block_run_join:
 "t \<turnstile>\<^sub>B u \<longrightarrow>\<^sup>* v \<Longrightarrow> t \<turnstile>\<^sub>B v \<longrightarrow>\<^sup>* w \<Longrightarrow> t \<turnstile>\<^sub>B u \<longrightarrow>\<^sup>* w"
 by (induction rule: block_run.induct) (auto intro: block_run.take_step)

lemma cross_spent:
 "t \<turnstile>\<^sub>B (YieldB n z (Spent#ks)) \<longrightarrow>\<^sup>* (YieldB (Suc n) z ks)"
 by (rule block_run.take_step[OF _ block_run.idle]) simp

theorem sequence_simulation:
 "t \<turnstile>\<^sub>B (InvokeB n fl e c ks) \<longrightarrow>\<^sup>*
   (YieldB n (sequenceB n t (stack_path ks) fl e c) ks)"
proof (induction n arbitrary: fl e c ks)
 case 0
 show ?case by (rule block_run.take_step[OF _ block_run.idle]) simp
next
 case (Suc n)
 show ?case
 proof (cases "decision t (stack_path ks) fl e c")
  case StopB
  show ?thesis by (rule block_run.take_step[OF _ block_run.idle])
     (simp only: block_step.simps sequence_unfold StopB expandB.simps decisionB.case)
 next
  case (AdvanceB b z)
  have h: "t \<turnstile>\<^sub>B (InvokeB n None b z (Spent#ks)) \<longrightarrow>\<^sup>*
     (YieldB (Suc n) (sequenceB n t (stack_path ks) None b z) ks)"
   using block_run_join[OF Suc.IH[of None b z "Spent#ks"] cross_spent] by simp
  show ?thesis
   by (simp only: sequence_unfold AdvanceB expandB.simps, rule block_run.take_step[OF _ h])
      (simp add: AdvanceB)
 next
  case (DescendB r s p b z)
  let ?child = "sequenceB n t (stack_path ks @ [as_frame r]) (Some p) b z"
  let ?parent = "resumeB r s ?child"
  let ?v = "YieldB (Suc n) (sequenceB n t (stack_path ks) None False ?parent) ks"
  have h: "t \<turnstile>\<^sub>B (InvokeB n None False ?parent (Spent#ks)) \<longrightarrow>\<^sup>* ?v"
    using block_run_join[OF Suc.IH[of None False ?parent "Spent#ks"] cross_spent] by simp
  have k: "t \<turnstile>\<^sub>B (YieldB n ?child (Saved r s#ks)) \<longrightarrow>\<^sup>* ?v"
    by (rule block_run.take_step[OF _ h]) simp
  have l: "t \<turnstile>\<^sub>B (InvokeB n (Some p) b z (Saved r s#ks)) \<longrightarrow>\<^sup>* (YieldB n ?child (Saved r s#ks))"
    using Suc.IH[of "Some p" b z "Saved r s#ks"] by simp
  show ?thesis
    by (simp only: sequence_unfold DescendB expandB.simps,
        rule block_run.take_step[OF _ block_run_join[OF l k]]) (simp add: DescendB)
 qed
qed

section \<open>Finite return alphabet and unary budget\<close>

definition startsB :: "nat option set" where
 "startsB = insert None (Some ` {..<10^9})"

definition kindsB :: "return_kind set" where
 "kindsB = insert RQuote ((\<lambda>(d,k,w). RItem d k w) ` ({..127} \<times> startsB \<times> {..17}))"

lemma finite_kindsB: "finite kindsB" by (simp add: kindsB_def startsB_def)

lemma item_kind:
 assumes "openLine t False True l = Item d k w q"
 shows "RItem d k w \<in> kindsB"
proof -
 have h: "d \<le> 127 \<and> w \<le> 17 \<and> (\<forall>n. k=Some n \<longrightarrow> n < 10^9)"
   using open_item_bounds[OF assms] .
 have st: "k\<in>startsB" using h by (cases k) (auto simp: startsB_def)
 have m: "(d,k,w) \<in> {..127} \<times> startsB \<times> {..17}" using h st by simp
 show ?thesis unfolding kindsB_def
    by (rule Set.insertI2, rule image_eqI[OF _ m]) simp
qed

lemma decision_descend:
 assumes h: "decision t path fl e c = DescendB r s p b z"
 obtains ds x xs l where "c = Cursor s ds (x#xs)" "z = Cursor emptyB ds (x#xs)"
   "(case fl of None \<Rightarrow> view path (Line 0 x) | Some q \<Rightarrow> (q,True)) = (l,True)"
   "(r=RQuote \<and> openLine t False True l = Quoted p) \<or>
    (\<exists>d k w. r=RItem d k w \<and> openLine t False True l = Item d k w p)"
proof -
 obtain y ds src where c: "c=Cursor y ds src" by (cases c)
 obtain x xs where src: "src=x#xs" using h c by (cases src) (auto simp: decision_def)
 obtain l f where fs: "(case fl of None \<Rightarrow> view path (Line 0 x) | Some q \<Rightarrow> (q,True)) = (l,f)"
  by (rule prod.exhaust)
 have h': "y=s \<and> z=Cursor emptyB ds (x#xs) \<and> f \<and>
      ((r=RQuote \<and> openLine t False True l = Quoted p) \<or>
       (\<exists>d k w. r=RItem d k w \<and> openLine t False True l = Item d k w p))"
   using h by (cases "openLine t False True l")
    (auto simp: decision_def c src fs split: if_splits prod.splits)
 show ?thesis using c src fs h' by (intro that[of ds x xs l]) auto
qed

lemma decision_kind:
 assumes h: "decision t path fl e c = DescendB r s p b z"
 shows "r \<in> kindsB"
proof -
 have q: "RQuote\<in>kindsB" by (simp add: kindsB_def)
 show ?thesis by (rule decision_descend[OF h]) (auto intro: item_kind q)
qed

fun slot_code :: "block_slot \<Rightarrow> return_kind option" where
 "slot_code Spent = None"
| "slot_code (Saved r s) = Some r"

definition return_alphabet where "return_alphabet = insert None (Some ` kindsB)"

lemma finite_return_alphabet: "finite return_alphabet"
 by (simp add: return_alphabet_def finite_kindsB)

fun active_fuel :: "block_machine \<Rightarrow> nat" where
 "active_fuel (InvokeB n fl e c ks) = n"
| "active_fuel (YieldB n c ks) = n"

fun callsB :: "block_machine \<Rightarrow> block_slot list" where
 "callsB (InvokeB n fl e c ks) = ks"
| "callsB (YieldB n c ks) = ks"

definition controlB where
 "controlB u = replicate (active_fuel u) None @ map slot_code (callsB u)"

text \<open>Control is a two-part tape. The boundary between active unary fuel
and the slots is the head position. The active mode and two flags require
only finitely many states. The children stored in saved slots are charged
to the payload estimate below.\<close>

lemma block_step_control:
 assumes "block_step t u = Some v"
 shows "length (controlB v) = length (controlB u) \<and>
     set (controlB v) \<subseteq> set (controlB u) \<union> return_alphabet"
proof (cases u)
 case (InvokeB n fl e c ks)
 show ?thesis
 proof (cases n)
  case 0
  with InvokeB assms show ?thesis by (auto simp: controlB_def)
 next
  case (Suc m)
  show ?thesis
  proof (cases "decision t (stack_path ks) fl e c")
   case StopB
   with InvokeB Suc assms show ?thesis by (auto simp: controlB_def)
  next
   case (AdvanceB b z)
   have step: "v = InvokeB m None b z (Spent#ks)" using InvokeB assms Suc AdvanceB by simp
   show ?thesis by (simp add: step InvokeB Suc controlB_def set_replicate_conv_if
                  del: set_map split: if_splits; blast)
  next
   case (DescendB r s p b z)
   have step: "v = InvokeB m (Some p) b z (Saved r s#ks)" using InvokeB assms Suc DescendB by simp
   have rr: "Some r \<in> return_alphabet" unfolding return_alphabet_def
     by (rule Set.insertI2, rule imageI, rule decision_kind[OF DescendB])
   show ?thesis using rr
     by (simp add: step InvokeB Suc controlB_def set_replicate_conv_if
         del: set_map split: if_splits; blast)
  qed
 qed
next
 case (YieldB n c ks)
 show ?thesis
 proof (cases ks)
  case Nil
  with YieldB assms show ?thesis by simp
 next
  case (Cons slot slots)
  show ?thesis
  proof (cases slot)
   case Spent
   have step: "v = YieldB (Suc n) c slots" using YieldB assms Cons Spent by simp
   show ?thesis by (simp add: step YieldB Cons Spent controlB_def set_replicate_conv_if
                  del: set_map split: if_splits; blast)
  next
   case (Saved r s)
   have step: "v = InvokeB n None False (resumeB r s c) (Spent#slots)" using YieldB assms Cons Saved by simp
   have rr: "None \<in> return_alphabet" by (simp add: return_alphabet_def)
   show ?thesis using rr
     by (simp add: step YieldB Cons Saved controlB_def set_replicate_conv_if
         del: set_map split: if_splits; blast)
  qed
 qed
qed

theorem block_control_bound:
 assumes h: "t \<turnstile>\<^sub>B (InvokeB n fl e c []) \<longrightarrow>\<^sup>* u"
 shows "active_fuel u + length (callsB u) = n \<and> set (controlB u) \<subseteq> return_alphabet"
proof -
 have gen: "t \<turnstile>\<^sub>B v \<longrightarrow>\<^sup>* w \<Longrightarrow> length (controlB w) = length (controlB v) \<and>
             set (controlB w) \<subseteq> set (controlB v) \<union> return_alphabet" for v w
 proof (induction rule: block_run.induct)
  case idle
  show ?case by simp
 next
  case (take_step a b z)
  show ?case using block_step_control[OF take_step.hyps(1)] take_step.IH by auto
 qed
 have init: "set (controlB (InvokeB n fl e c [])) \<subseteq> return_alphabet"
   by (auto simp: controlB_def return_alphabet_def set_replicate_conv_if split: if_splits)
 have len: "active_fuel u + length (callsB u) = n" using gen[OF h] by (simp add: controlB_def)
 show ?thesis using gen[OF h] init len by blast
qed

section \<open>All intermediate payloads\<close>

fun cursor_cost :: "(siblings \<Rightarrow> nat) \<Rightarrow> (tape \<Rightarrow> nat) \<Rightarrow> cursorB \<Rightarrow> nat" where
 "cursor_cost Y D (Cursor s ds xs) = Y s + D ds"

fun saved_cost :: "(siblings \<Rightarrow> nat) \<Rightarrow> block_slot list \<Rightarrow> nat" where
 "saved_cost Y [] = 0"
| "saved_cost Y (Spent#ks) = saved_cost Y ks"
| "saved_cost Y (Saved r s#ks) = Y s + saved_cost Y ks"

fun currentB :: "block_machine \<Rightarrow> cursorB" where
 "currentB (InvokeB n fl e c ks) = c"
| "currentB (YieldB n c ks) = c"

definition payloadB where
 "payloadB Y D u = cursor_cost Y D (currentB u) + saved_cost Y (callsB u)"

fun sourceB :: "cursorB \<Rightarrow> linesCM" where "sourceB (Cursor s ds xs) = xs"

lemma block_continuation:
 assumes h: "t \<turnstile>\<^sub>B (InvokeB n fl e c []) \<longrightarrow>\<^sup>* u"
 shows "t \<turnstile>\<^sub>B u \<longrightarrow>\<^sup>* (YieldB n (sequenceB n t [] fl e c) [])"
proof -
 have gen: "t \<turnstile>\<^sub>B a \<longrightarrow>\<^sup>* b \<Longrightarrow> t \<turnstile>\<^sub>B a \<longrightarrow>\<^sup>* d \<Longrightarrow> block_step t d = None \<Longrightarrow> t \<turnstile>\<^sub>B b \<longrightarrow>\<^sup>* d" for a b d
 proof (induction rule: block_run.induct)
  case idle
  then show ?case by simp
 next
  case (take_step a b z)
  from take_step.prems(1) show ?case
    by (cases rule: block_run.cases) (use take_step.hyps(1) take_step.prems(2) take_step.IH in auto)
 qed
 show ?thesis using gen[OF h sequence_simulation] by simp
qed

section \<open>Monotone tape growth and shrinking input\<close>

definition tail_of :: "'a list \<Rightarrow> 'a list \<Rightarrow> bool" where
 "tail_of ys xs \<longleftrightarrow> (\<exists>p. xs = p @ ys)"

lemma tail_reflB [simp]: "tail_of xs xs" by (auto simp: tail_of_def)
lemma tail_consB [simp]: "tail_of xs (x#xs)" by (auto simp: tail_of_def)
lemma tail_prependB: "tail_of ys xs \<Longrightarrow> tail_of ys (x#xs)"
 unfolding tail_of_def by (metis append_Cons)
lemma tail_appendB: "tail_of xs ys \<Longrightarrow> tail_of ys zs \<Longrightarrow> tail_of xs zs"
 unfolding tail_of_def by (metis append_assoc)
lemma tail_dropB [simp]: "tail_of (drop n xs) xs"
 unfolding tail_of_def by (rule exI[of _ "take n xs"]) simp
lemma tail_tlB [simp]: "tail_of (tl xs) xs" by (cases xs) simp_all

lemma definition_suffix:
 "definitions n t ds xs = (env,ys) \<Longrightarrow> tail_of ds env"
proof (induction n arbitrary: ds xs)
 case 0
 then show ?case by simp
next
 case (Suc n)
 show ?case
 proof (cases "referenceDef t xs")
  case None
  with Suc.prems show ?thesis by simp
 next
  case (Some w)
  obtain d zs where w: "w=(d,zs)" by (cases w)
  have h: "definitions n t (d#ds) zs = (env,ys)" using Suc.prems Some w by simp
  show ?thesis by (rule tail_appendB[OF tail_consB Suc.IH[OF h]])
 qed
qed

lemma collected_suffix:
 "collectDefs t ds acc = (env,ys) \<Longrightarrow> tail_of ds env"
 unfolding collectDefs_def by (rule definition_suffix)

lemma endParagraph_suffix:
 "endParagraph t ds acc src = (v,env,ys) \<Longrightarrow> tail_of ds env \<and> ys = src"
 by (auto simp: endParagraph_def split: prod.splits dest: collected_suffix)

lemma paragraph_suffix:
 "parseParagraph xs t path ds acc = (v,env,ys) \<Longrightarrow> tail_of ds env \<and> tail_of ys xs"
proof (induction xs arbitrary: ds acc)
 case Nil
 then show ?case by (auto dest: endParagraph_suffix)
next
 case (Cons x xs)
 obtain l p where h: "view path (Line 0 x) = (l,p)" by (rule prod.exhaust)
 let ?body = "dropWhile white (content l)"
 show ?case
 proof (cases "openLine t True p l")
  case Prose
  have "parseParagraph xs t path ds (?body#acc) = (v,env,ys)" using Cons.prems Prose h by simp
  from Cons.IH[OF this] show ?thesis by (auto intro: tail_prependB)
 next
  case (Underline k)
  obtain env' txt0 where c: "collectDefs t ds acc = (env',txt0)" by (rule prod.exhaust)
  have d: "tail_of ds env'" using collected_suffix[OF c] .
  show ?thesis
  proof (cases "txt0=[]")
   case True
   have "parseParagraph xs t path env' [?body] = (v,env,ys)"
     using Cons.prems h Underline c True by simp
   from Cons.IH[OF this] d show ?thesis by (auto intro: tail_prependB tail_appendB)
  next
   case False
   with Cons.prems h Underline c d show ?thesis by auto
  qed
 qed (use Cons.prems h in \<open>auto dest: endParagraph_suffix\<close>)
qed

lemma literalBody_suffix:
 "literalBody xs path kind firstLine acc = (as',ys) \<Longrightarrow> tail_of ys xs"
proof (induction xs arbitrary: firstLine acc)
 case Nil
 then show ?case by simp
next
 case (Cons x xs)
 from Cons show ?case by (auto simp: Let_def split: prod.splits action.splits intro: tail_prependB)
qed

lemma literalLeaf_suffix:
 "literalLeaf path kind l src = (b,ys) \<Longrightarrow> tail_of ys src"
 by (cases kind) (auto simp: literalLeaf_def Let_def split: prod.splits
       dest: literalBody_suffix intro: tail_appendB[OF _ tail_tlB])

lemma leaf_suffix:
 "leaf t path opn l ds src = (v,env,ys) \<Longrightarrow> tail_of ds env \<and> tail_of ys src"
 by (cases opn) (auto simp: leaf_def split: prod.splits
       dest: literalLeaf_suffix paragraph_suffix intro: tail_appendB[OF _ tail_tlB])

lemma tape_grows:
 assumes "\<And>v ds. D ds \<le> D (v#ds)" "tail_of ds env"
 shows "(D ds::nat) \<le> D env"
proof -
 obtain prefix where h: "env = prefix @ ds" using assms(2) unfolding tail_of_def by blast
 show ?thesis unfolding h
   by (induction prefix) (simp_all, meson assms(1) order_trans)
qed

lemma decision_advance:
 assumes h: "decision t path fl e c = AdvanceB b z"
 obtains s ds xs where "c=Cursor s ds xs" "tail_of (sourceB z) xs"
       "z=Cursor (blankB s) ds (sourceB z) \<or>
          (\<exists>v env. z=Cursor (addB s v) env (sourceB z) \<and> tail_of ds env)"
proof -
 obtain s ds src where c: "c=Cursor s ds src" by (cases c)
 obtain x xs where src: "src=x#xs" using h c by (cases src) (auto simp: decision_def)
 obtain l f where fs: "(case fl of None \<Rightarrow> view path (Line 0 x) | Some q \<Rightarrow> (q,True)) = (l,f)"
   by (rule prod.exhaust)
 obtain v env ys where leaf: "leaf t path (openLine t False True l) l ds src = (v,env,ys)"
   by (metis prod.exhaust)
 have tail: "tail_of ds env \<and> tail_of ys src" using leaf_suffix[OF leaf] .
 have z: "z = Cursor (blankB s) ds xs \<or> z = Cursor (addB s v) env ys"
   using h leaf by (cases "openLine t False True l")
      (auto simp: decision_def c src fs split: if_splits prod.splits)
 show ?thesis
  by (rule that[OF c]) (use tail z src in auto)
qed

lemma step_payload:
 fixes Y :: "siblings \<Rightarrow> nat" and D :: "tape \<Rightarrow> nat"
 assumes add: "\<And>s v. Y s \<le> Y (addB s v)"
 and blank: "\<And>s. Y s \<le> Y (blankB s)"
 and quote: "\<And>s child. Y s + Y child \<le> Y (addB s (Some (Quote (rev (flushB child)))))"
 and item: "\<And>s d k child. Y s + Y child \<le> Y (addItem s d k child)"
 and tape: "\<And>v ds. D ds \<le> D (v#ds)"
 and h: "block_step t u = Some v"
 shows "payloadB Y D u \<le> payloadB Y D v"
proof (cases u)
 case (InvokeB n fl e c ks)
 show ?thesis
 proof (cases n)
  case 0
  with InvokeB h show ?thesis by (auto simp: payloadB_def)
 next
  case (Suc m)
  show ?thesis
  proof (cases "decision t (stack_path ks) fl e c")
   case StopB
   with InvokeB h Suc show ?thesis by (auto simp: payloadB_def)
  next
   case (AdvanceB b z)
   have step: "v = InvokeB m None b z (Spent#ks)" using InvokeB h Suc AdvanceB by simp
   have a: "cursor_cost Y D c \<le> cursor_cost Y D z"
   proof (rule decision_advance[OF AdvanceB])
    fix s ds xs
    assume src: "c = Cursor s ds xs"
    assume "z=Cursor (blankB s) ds (sourceB z) \<or>
       (\<exists>v env. z=Cursor (addB s v) env (sourceB z) \<and> tail_of ds env)"
    then show ?thesis
    proof
     assume "z=Cursor (blankB s) ds (sourceB z)"
     then show ?thesis using src blank[of s] by (cases z) simp
    next
     assume "\<exists>v env. z=Cursor (addB s v) env (sourceB z) \<and> tail_of ds env"
     then obtain w env where wf: "z=Cursor (addB s w) env (sourceB z)" "tail_of ds env" by blast
     have grow: "D ds \<le> D env" by (rule tape_grows[where D=D, OF tape wf(2)])
     have "Y s + D ds \<le> Y (addB s w) + D env"
       using add[of s w] grow by arith
     then show ?thesis using src wf(1) by (cases z) simp
    qed
   qed
   show ?thesis using a by (simp add: InvokeB step payloadB_def)
  next
   case (DescendB r s p b z)
   have step: "v = InvokeB m (Some p) b z (Saved r s#ks)" using InvokeB h Suc DescendB by simp
   show ?thesis by (rule decision_descend[OF DescendB])
       (simp add: payloadB_def InvokeB step; arith)
  qed
 qed
next
 case (YieldB n c ks)
 show ?thesis
 proof (cases ks)
  case Nil
  with YieldB h show ?thesis by simp
 next
  case (Cons k rest)
  show ?thesis
  proof (cases k)
   case Spent
   with YieldB h Cons show ?thesis by (auto simp: payloadB_def)
  next
   case (Saved r s)
   have step: "v = InvokeB n None False (resumeB r s c) (Spent#rest)" using YieldB h Cons Saved by simp
   obtain child ds xs where c: "c=Cursor child ds xs" by (cases c)
   show ?thesis
   proof (cases r)
    case RQuote
    show ?thesis using quote[of s child]
      by (simp add: payloadB_def YieldB Cons Saved step c RQuote; arith)
   next
    case (RItem d start w)
    show ?thesis using item[of s child d start]
      by (simp add: payloadB_def YieldB Cons Saved step c RItem; arith)
   qed
  qed
 qed
qed

theorem reachable_payload_bound:
 fixes Y :: "siblings \<Rightarrow> nat" and D :: "tape \<Rightarrow> nat"
 assumes add: "\<And>s v. Y s \<le> Y (addB s v)"
 and blank: "\<And>s. Y s \<le> Y (blankB s)"
 and quote: "\<And>s child. Y s + Y child \<le> Y (addB s (Some (Quote (rev (flushB child)))))"
 and item: "\<And>s d k child. Y s + Y child \<le> Y (addItem s d k child)"
 and tape: "\<And>v ds. D ds \<le> D (v#ds)"
 and h: "t \<turnstile>\<^sub>B (InvokeB n fl e c []) \<longrightarrow>\<^sup>* u"
 shows "payloadB Y D u \<le> cursor_cost Y D (sequenceB n t [] fl e c)"
proof -
 have gen: "t \<turnstile>\<^sub>B a \<longrightarrow>\<^sup>* b \<Longrightarrow> payloadB Y D a \<le> payloadB Y D b" for a b
 proof (induction rule: block_run.induct)
  case idle
  show ?case by simp
 next
  case (take_step a b z)
  have h1: "payloadB Y D a \<le> payloadB Y D b"
    by (rule step_payload[where Y=Y and D=D, OF add blank quote item tape take_step.hyps(1)])
  show ?case by (rule order_trans[OF h1 take_step.IH])
 qed
 show ?thesis using gen[OF block_continuation[OF h]] by (simp add: payloadB_def)
qed

lemma step_suffix:
 assumes h: "block_step t u = Some v"
 shows "tail_of (sourceB (currentB v)) (sourceB (currentB u))"
proof (cases u)
 case (InvokeB n fl e c ks)
 show ?thesis
 proof (cases n)
  case 0
  with h InvokeB show ?thesis by auto
 next
  case (Suc m)
  show ?thesis
  proof (cases "decision t (stack_path ks) fl e c")
   case StopB
   with h InvokeB Suc show ?thesis by auto
  next
   case (AdvanceB b z)
   have step: "v = InvokeB m None b z (Spent#ks)" using InvokeB h Suc AdvanceB by simp
   show ?thesis by (rule decision_advance[OF AdvanceB]) (simp add: InvokeB step)
  next
   case (DescendB r s p b z)
   have step: "v = InvokeB m (Some p) b z (Saved r s#ks)" using InvokeB h Suc DescendB by simp
   show ?thesis by (rule decision_descend[OF DescendB]) (simp add: InvokeB step)
  qed
 qed
next
 case (YieldB n c ks)
 have r: "sourceB (resumeB k s c) = sourceB c" for k s by (cases k; cases c) simp_all
 show ?thesis
 proof (cases ks)
  case Nil
  with h YieldB show ?thesis by simp
 next
  case (Cons k rest)
  with h YieldB show ?thesis by (cases k) (auto simp: r)
 qed
qed

theorem reachable_suffix:
 assumes h: "t \<turnstile>\<^sub>B (InvokeB n fl e c []) \<longrightarrow>\<^sup>* u"
 shows "\<exists>prefix. sourceB c = prefix @ sourceB (currentB u)"
proof -
 have gen: "t \<turnstile>\<^sub>B a \<longrightarrow>\<^sup>* b \<Longrightarrow> tail_of (sourceB (currentB b)) (sourceB (currentB a))" for a b
 proof (induction rule: block_run.induct)
  case idle
  show ?case by simp
 next
  case (take_step a b z)
  show ?case by (rule tail_appendB[OF take_step.IH step_suffix[OF take_step.hyps(1)]])
 qed
 show ?thesis using gen[OF h] by (simp add: tail_of_def)
qed

fun firstB :: "block_machine \<Rightarrow> line option" where
 "firstB (InvokeB n fl e c ks) = fl"
| "firstB (YieldB n c ks) = None"

definition first_ok where
 "first_ok u \<longleftrightarrow> (\<forall>l. firstB u = Some l \<longrightarrow>
   (\<exists>x xs. sourceB (currentB u) = x#xs \<and> column l + colmass (content l) \<le> colmass x))"

lemma step_first:
 assumes h: "block_step t u = Some v" and ok: "first_ok u"
 shows "first_ok v"
proof (cases u)
 case (InvokeB n fl e c ks)
 show ?thesis
 proof (cases n)
  case 0
  with h InvokeB show ?thesis by (auto simp: first_ok_def)
 next
  case (Suc m)
  show ?thesis
  proof (cases "decision t (stack_path ks) fl e c")
   case StopB
   with h InvokeB Suc show ?thesis by (auto simp: first_ok_def)
  next
   case (AdvanceB b z)
   with h InvokeB Suc show ?thesis by (auto simp: first_ok_def)
  next
   case (DescendB r s p b z)
   have step: "v = InvokeB m (Some p) b z (Saved r s#ks)" using InvokeB h Suc DescendB by simp
   show ?thesis
   proof (rule decision_descend[OF DescendB])
    fix ds x xs l
    assume src: "c = Cursor s ds (x#xs)" "z = Cursor emptyB ds (x#xs)"
    assume fs: "(case fl of None \<Rightarrow> view (stack_path ks) (Line 0 x) | Some q \<Rightarrow> (q,True)) = (l,True)"
    assume kind: "(r=RQuote \<and> openLine t False True l = Quoted p) \<or>
       (\<exists>d k w. r=RItem d k w \<and> openLine t False True l = Item d k w p)"
    have estimate: "column p + colmass (content p) \<le> column l + colmass (content l)"
      using kind by (auto intro: quoted_columns item_columns)
    have parent: "column l + colmass (content l) \<le> colmass x"
      using ok fs by (cases fl) (auto simp: first_ok_def InvokeB src intro: view_columns)
    show ?thesis using order_trans[OF estimate parent] by (simp add: first_ok_def step src)
   qed
  qed
 qed
next
 case (YieldB n c ks)
 show ?thesis
 proof (cases ks)
  case Nil
  with h YieldB show ?thesis by simp
 next
  case (Cons k rest)
  with h YieldB show ?thesis by (cases k) (auto simp: first_ok_def)
 qed
qed

theorem reachable_firstLine:
 assumes h: "t \<turnstile>\<^sub>B (InvokeB n None e c []) \<longrightarrow>\<^sup>* u" and fl: "firstB u = Some l"
 shows "\<exists>x xs. sourceB (currentB u) = x#xs \<and> column l + colmass (content l) \<le> colmass x"
proof -
 have gen: "t \<turnstile>\<^sub>B a \<longrightarrow>\<^sup>* b \<Longrightarrow> first_ok a \<Longrightarrow> first_ok b" for a b
   by (induction rule: block_run.induct) (auto intro: step_first)
 have init: "first_ok (InvokeB n None e c [])" by (simp add: first_ok_def)
 show ?thesis using gen[OF h init] fl unfolding first_ok_def by blast
qed

section \<open>Alphabet validity of active and suspended containers\<close>

definition siblings_valid where
 "siblings_valid t s \<longleftrightarrow> (\<forall>b\<in>set (flushB s). leaf_valid t b) \<and>
    (\<forall>d k tight items. pendingB s = Some (Batch d k tight items) \<longrightarrow> d \<le> 127)"

fun cursor_valid where
 "cursor_valid t (Cursor s ds xs) = (siblings_valid t s \<and> tape_valid t ds \<and> rows_valid t xs)"

fun slot_valid where
 "slot_valid t Spent = True"
| "slot_valid t (Saved r s) = (r\<in>kindsB \<and> siblings_valid t s)"

definition machine_valid where
 "machine_valid t u \<longleftrightarrow> cursor_valid t (currentB u) \<and> (\<forall>k\<in>set (callsB u). slot_valid t k)
                    \<and> (\<forall>l. firstB u=Some l \<longrightarrow> valid_ref_word t (content l))"

lemma valid_emptyB [simp]: "siblings_valid t emptyB" by (simp add: siblings_valid_def flushB_def)

lemma valid_blankB: "siblings_valid t s \<Longrightarrow> siblings_valid t (blankB s)"
 by (simp add: siblings_valid_def blankB_def flushB_def split: option.splits batch.splits)

lemma valid_addB:
 assumes "siblings_valid t s" "\<And>b. v=Some b \<Longrightarrow> leaf_valid t b"
 shows "siblings_valid t (addB s v)"
 using assms by (cases v) (auto simp: siblings_valid_def addB_def flushB_def)

lemma valid_addItem:
 assumes s: "siblings_valid t s" and c: "siblings_valid t child"
     and d: "d \<le> 127" and k: "\<forall>n. start=Some n \<longrightarrow> n < 10^9"
 shows "siblings_valid t (addItem s d start child)"
proof -
 have cs: "\<forall>b\<in>set (flushB child). leaf_valid t b" using c by (simp add: siblings_valid_def)
 have ss: "\<forall>b\<in>set (flushB s). leaf_valid t b" using s by (simp add: siblings_valid_def)
 have fresh: "siblings_valid t (Siblings (flushB s)
    (Some (Batch d start tight [rev (flushB child)])) seen sep gap)" for tight seen sep gap
    using ss cs d k by (simp add: siblings_valid_def flushB_def list_all_iff)
 show ?thesis
 proof (cases "pendingB s")
  case None
  then show ?thesis by (simp add: addItem_def Let_def fresh)
 next
  case (Some batch)
  obtain a j old items where v: "batch = Batch a j old items" by (cases batch)
  show ?thesis
  proof (cases "a = d")
   case False
   then show ?thesis by (simp add: Some v addItem_def Let_def fresh)
  next
   case True
   then show ?thesis using ss cs d
     by (simp add: Some v addItem_def Let_def siblings_valid_def flushB_def list_all_iff)
  qed
 qed
qed

lemma valid_resumeB:
 assumes saved: "slot_valid t (Saved r s)" and z: "cursor_valid t c"
 shows "cursor_valid t (resumeB r s c)"
proof -
 obtain child ds xs where c: "c=Cursor child ds xs" by (cases c)
 have y: "siblings_valid t s" using saved by simp
 have ch: "siblings_valid t child" using z c by simp
 show ?thesis
 proof (cases r)
  case RQuote
  have q: "leaf_valid t (Quote (rev (flushB child)))" using ch by (simp add: siblings_valid_def list_all_iff)
  have "siblings_valid t (addB s (Some (Quote (rev (flushB child)))))"
    by (rule valid_addB[OF y]) (use q in auto)
  with z show ?thesis by (simp add: c RQuote)
 next
  case (RItem d st w)
  have bounds: "d \<le> 127 \<and> (\<forall>n. st=Some n \<longrightarrow> n < 10^9)"
    using saved RItem by (auto simp: kindsB_def startsB_def)
  have "siblings_valid t (addItem s d st child)" using bounds by (intro valid_addItem[OF y ch]) auto
  with z show ?thesis by (simp add: c RItem)
 qed
qed

lemma active_line_valid:
 assumes u: "u = InvokeB n fl e (Cursor s ds (x#xs)) ks"
   and valid: "machine_valid t u" "first_ok u"
   and fs: "(case fl of None \<Rightarrow> view (stack_path ks) (Line 0 x) | Some q \<Rightarrow> (q,True)) = (l,pres)"
 shows "valid_ref_word t (content l) \<and> colmass (content l) \<le> colmass x"
proof (cases fl)
 case None
 have src: "valid_ref_word t x" using u valid(1) by (simp add: machine_valid_def)
 have v: "view (stack_path ks) (Line 0 x) = (l,pres)" using fs None by simp
 show ?thesis using view_mass[OF v] view_chars[OF v src] by blast
next
 case (Some p)
 have a: "valid_ref_word t (content p)" using u valid(1) Some by (simp add: machine_valid_def)
 have b: "column p + colmass (content p) \<le> colmass x" using u valid(2) Some by (simp add: first_ok_def)
 show ?thesis using a b fs Some by (auto; arith)
qed

lemma advance_valid:
 assumes u: "u = InvokeB n fl e c ks" and valid: "machine_valid t u" "first_ok u"
   and h: "decision t (stack_path ks) fl e c = AdvanceB b z"
 shows "cursor_valid t z"
proof -
 obtain s ds src where c: "c=Cursor s ds src" by (cases c)
 obtain x xs where src: "src=x#xs" using h c by (cases src) (auto simp: decision_def)
 obtain l f where fs: "(case fl of None \<Rightarrow> view (stack_path ks) (Line 0 x) | Some q \<Rightarrow> (q,True)) = (l,f)"
   by (rule prod.exhaust)
 have u': "u = InvokeB n fl e (Cursor s ds (x#xs)) ks" by (simp add: u c src)
 have line: "valid_ref_word t (content l) \<and> colmass (content l) \<le> colmass x"
    by (rule active_line_valid[OF u' valid fs])
 let ?opn = "openLine t False True l"
 obtain v env ys where leaf: "leaf t (stack_path ks) ?opn l ds (x#xs) = (v,env,ys)"
   by (metis prod.exhaust)
 have z: "z = Cursor (blankB s) ds xs \<or> z = Cursor (addB s v) env ys"
   using h leaf by (cases ?opn)
      (auto simp: decision_def c src fs split: if_splits prod.splits)
 have data: "siblings_valid t s" "tape_valid t ds" "rows_valid t (x#xs)"
    using valid(1) by (simp_all add: machine_valid_def u')
 have ok: "(\<forall>b. v=Some b \<longrightarrow> leaf_valid t b) \<and> tape_valid t env \<and> rows_valid t ys"
    by (rule leaf_chars[OF data(3) line[THEN conjunct1] data(2) HOL.refl line[THEN conjunct2] leaf])
 have add: "siblings_valid t (addB s v)" by (rule valid_addB[OF data(1)]) (use ok in blast)
 show ?thesis using z data ok valid_blankB[OF data(1)] add by auto
qed

lemma descend_valid:
 assumes u: "u = InvokeB n fl e c ks" and valid: "machine_valid t u" "first_ok u"
   and h: "decision t (stack_path ks) fl e c = DescendB r s p b z"
 shows "slot_valid t (Saved r s) \<and> valid_ref_word t (content p) \<and> cursor_valid t z"
proof (rule decision_descend[OF h])
 fix ds x xs l
 assume c: "c = Cursor s ds (x#xs)" and z: "z = Cursor emptyB ds (x#xs)"
 assume fs: "(case fl of None \<Rightarrow> view (stack_path ks) (Line 0 x) | Some q \<Rightarrow> (q,True)) = (l,True)"
 assume kind: "(r=RQuote \<and> openLine t False True l = Quoted p) \<or>
    (\<exists>d k w. r=RItem d k w \<and> openLine t False True l = Item d k w p)"
 have u': "u = InvokeB n fl e (Cursor s ds (x#xs)) ks" by (simp add: u c)
 have l: "valid_ref_word t (content l)" using active_line_valid[OF u' valid fs] by blast
 have v: "valid_ref_word t (content p)" using l kind
   by (meson open_quoted_chars open_item_chars)
 show ?thesis using valid(1) v decision_kind[OF h] by (simp add: u' z machine_valid_def)
qed

lemma step_valid_B:
 assumes h: "block_step t u = Some v"
    and valid: "machine_valid t u" "first_ok u"
 shows "machine_valid t v"
proof (cases u)
 case (InvokeB n fl e c ks)
 have data: "cursor_valid t c" "\<forall>k\<in>set ks. slot_valid t k"
   using InvokeB valid(1) by (simp_all add: machine_valid_def)
 show ?thesis
 proof (cases n)
  case 0
  with h InvokeB data show ?thesis by (auto simp: machine_valid_def)
 next
  case (Suc m)
  show ?thesis
  proof (cases "decision t (stack_path ks) fl e c")
   case StopB
   with h InvokeB Suc data show ?thesis by (auto simp: machine_valid_def)
  next
   case (AdvanceB b z)
   have step: "v = InvokeB m None b z (Spent#ks)" using InvokeB h Suc AdvanceB by simp
   show ?thesis using advance_valid[OF InvokeB valid AdvanceB] data
     by (simp add: machine_valid_def step)
  next
   case (DescendB r s p b z)
   have step: "v = InvokeB m (Some p) b z (Saved r s#ks)" using InvokeB h Suc DescendB by simp
   show ?thesis using descend_valid[OF InvokeB valid DescendB] data
     by (simp add: machine_valid_def step)
  qed
 qed
next
 case (YieldB n c ks)
 show ?thesis
 proof (cases ks)
  case Nil
  with YieldB h show ?thesis by simp
 next
  case (Cons k rest)
  have data: "cursor_valid t c" "slot_valid t k" "\<forall>r\<in>set rest. slot_valid t r"
    using valid(1) by (simp_all add: machine_valid_def YieldB Cons)
  show ?thesis
  proof (cases k)
   case Spent
   with YieldB h Cons data show ?thesis by (auto simp: machine_valid_def)
  next
   case (Saved r s)
   have step: "v = InvokeB n None False (resumeB r s c) (Spent#rest)" using YieldB h Cons Saved by simp
   have saved: "slot_valid t (Saved r s)" using data(2) Saved by simp
   show ?thesis using valid_resumeB[OF saved data(1)] data(3) by (simp add: machine_valid_def step)
  qed
 qed
qed

theorem reachable_valid:
 assumes rows: "rows_valid t rows" and h: "t \<turnstile>\<^sub>B (InvokeB n None False (Cursor emptyB [] rows) []) \<longrightarrow>\<^sup>* u"
 shows "machine_valid t u"
proof -
 have gen: "t \<turnstile>\<^sub>B a \<longrightarrow>\<^sup>* b \<Longrightarrow> machine_valid t a \<Longrightarrow> first_ok a \<Longrightarrow> machine_valid t b" for a b
 proof (induction rule: block_run.induct)
  case idle
  then show ?case by simp
 next
  case (take_step a b z)
  have next_valid: "machine_valid t b" by (rule step_valid_B[OF take_step.hyps(1) take_step.prems])
  have next_first: "first_ok b" by (rule step_first[OF take_step.hyps(1) take_step.prems(2)])
  show ?case by (rule take_step.IH[OF next_valid next_first])
 qed
 show ?thesis by (rule gen[OF h]) (simp_all add: first_ok_def machine_valid_def rows)
qed

theorem sequence_valid:
 assumes rows: "rows_valid t rows"
 shows "cursor_valid t (sequenceB n t [] None False (Cursor emptyB [] rows))"
proof -
 let ?c = "Cursor emptyB [] rows"
 have h: "t \<turnstile>\<^sub>B (InvokeB n None False ?c []) \<longrightarrow>\<^sup>* (YieldB n (sequenceB n t [] None False ?c) [])"
   using sequence_simulation[of t n None False ?c "[]"] by simp
 show ?thesis using reachable_valid[OF rows h] by (simp add: machine_valid_def)
qed

section \<open>Linear stream of block events\<close>

text \<open>Keep the ordered block boundaries while changing just the arguments
of paragraphs and headings. The stream supports a left-to-right pass with
one active scanner, irrespective of block nesting.\<close>

datatype tagB = ParaT | HeadT nat | RuleT | CodeT | RawT | QuoteT
 | ListT "nat option" bool | MoreT | EndT | LetterT nat
type_synonym 'a event = "tagB + 'a"

fun chunks :: "'a event list list \<Rightarrow> 'a event list" where
 "chunks [] = [Inl EndT]"
| "chunks (w#ws) = Inl MoreT # w @ chunks ws"

definition textB :: "glyphs \<Rightarrow> 'a event list" where
 "textB xs = map (\<lambda>c. Inl (LetterT c)) xs @ [Inl EndT]"

primrec events :: "'a blockNode \<Rightarrow> 'a event list" where
 "events (Paragraph x) = [Inl ParaT,Inr x]"
| "events (Header k x) = [Inl (HeadT k),Inr x]"
| "events Thematic = [Inl RuleT]"
| "events (CodeBlock a b) = Inl CodeT # textB a @ textB b"
| "events (RawBlock a) = Inl RawT # textB a"
| "events (Quote bs) = Inl QuoteT # chunks (map events bs)"
| "events (Listing k t bss) = Inl (ListT k t) # chunks (map chunks (map (map events) bss))"

definition streamB where "streamB bs = chunks (map events bs)"
lemma prefix_text [simp]:
 "(textB xs @ u = textB ys @ v) \<longleftrightarrow> (xs=ys \<and> u=v)"
 unfolding textB_def
proof (induction xs arbitrary: ys)
 case Nil
 then show ?case by (cases ys) simp_all
next
 case (Cons c cs)
 then show ?case by (cases ys) (simp_all add: conj_assoc)
qed

definition prefix_code where
 "prefix_code f x \<longleftrightarrow> (\<forall>y u v. f x @ u = f y @ v \<longrightarrow> x=y \<and> u=v)"

lemma chunks_prefix:
 assumes h: "\<And>x. x\<in>set xs \<Longrightarrow> prefix_code f x"
 shows "prefix_code (\<lambda>w. chunks (map f w)) xs"
 unfolding prefix_code_def
proof (intro allI impI)
 fix ys u v
 show "chunks (map f xs) @ u = chunks (map f ys) @ v \<Longrightarrow> xs=ys \<and> u=v"
 using h
 proof (induction xs arbitrary: ys)
  case Nil
  then show ?case by (cases ys) auto
 next
  case (Cons x xs)
  show ?case
  proof (cases ys)
   case Nil
   with Cons.prems show ?thesis by simp
  next
   case (Cons y zs)
   have p: "prefix_code f x" by (rule Cons.prems(2)) simp
   have a: "x=y \<and> chunks (map f xs) @ u = chunks (map f zs) @ v"
    using p[unfolded prefix_code_def] Cons.prems(1) Cons by (simp; blast)
   have "xs=zs \<and> u=v" by (rule Cons.IH[OF a[THEN conjunct2]]) (auto intro: Cons.prems(2))
   with Cons a show ?thesis by simp
  qed
 qed
qed

lemma events_prefix: "prefix_code events b"
proof (induction b)
 case (Quote bs)
 have h: "prefix_code (\<lambda>w. chunks (map events w)) bs" by (rule chunks_prefix) (auto intro: Quote.IH)
 show ?case unfolding prefix_code_def
  proof (intro allI impI)
  fix y u v
  assume "events (Quote bs) @ u = events y @ v"
  then show "Quote bs = y \<and> u=v" by (cases y) (auto dest: h[unfolded prefix_code_def, rule_format])
 qed
next
 case (Listing st tight bss)
 have h: "prefix_code (\<lambda>w. chunks (map (\<lambda>u. chunks (map events u)) w)) bss"
   by (rule chunks_prefix, rule chunks_prefix) (auto intro: Listing.IH)
 show ?case unfolding prefix_code_def
  proof (intro allI impI)
  fix y u v
  assume "events (Listing st tight bss) @ u = events y @ v"
  then show "Listing st tight bss = y \<and> u=v" by (cases y) (auto simp: comp_def dest: h[unfolded prefix_code_def, rule_format])
 qed
qed (unfold prefix_code_def, (intro allI impI, case_tac y, simp_all)+)

lemma stream_injective: "streamB bs = streamB cs \<Longrightarrow> bs=cs"
proof -
 have p: "prefix_code streamB bs"
   unfolding streamB_def[abs_def] by (rule chunks_prefix) (rule events_prefix)
 assume "streamB bs = streamB cs"
 then have "streamB bs @ [] = streamB cs @ []" by simp
 then show "bs=cs" using p unfolding prefix_code_def by blast
qed

abbreviation onText where "onText f \<equiv> map_sum id f"
lemma onText_text [simp]: "map (onText f) (textB xs) = textB xs" by (simp add: textB_def comp_def)
lemma onText_chunks:
 "map (onText f) (chunks ws) = chunks (map (map (onText f)) ws)" by (induction ws) simp_all

lemma onText_left: "onText f (Inl a) = Inl a" by simp
lemma onText_events:
 "map (onText f) (events b) = events (map_blockNode f b)"
proof (induction b)
 case (Quote bs)
 have "map (map (onText f)) (map events bs) = map events (map (map_blockNode f) bs)"
    by (simp only: map_map, rule map_cong) (auto intro: Quote.IH)
 then show ?case by (simp only: events.simps blockNode.map list.map onText_chunks onText_left)
next
 case (Listing k t bss)
 have a: "map (onText f) (chunks (map events bs)) = chunks (map events (map (map_blockNode f) bs))"
   if "bs\<in>set bss" for bs
 proof -
  have "map (map (onText f)) (map events bs) = map events (map (map_blockNode f) bs)"
   by (simp only: map_map, rule map_cong) (auto intro: Listing.IH[OF that])
  then show ?thesis by (simp only: onText_chunks)
 qed
 have "map (map (onText f)) (map chunks (map (map events) bss)) =
   map chunks (map (map events) (map (map (map_blockNode f)) bss))"
   by (simp only: map_map, rule map_cong) (auto simp: comp_def a)
 then show ?case by (simp only: events.simps blockNode.map list.map onText_chunks onText_left)
qed (simp_all add: textB_def comp_def)

theorem stream_build:
 "streamB (map (buildTree t ks) bs) = map (onText (inlines t ks)) (streamB bs)"
 unfolding streamB_def by (simp only: onText_chunks map_map comp_def onText_events buildTree_def)

fun event_cost :: "glyphs event \<Rightarrow> nat" where
 "event_cost (Inl tag) = 1"
| "event_cost (Inr x) = Suc (length x)"

definition block_tags :: "tables \<Rightarrow> tagB set" where
 "block_tags t = {ParaT,RuleT,CodeT,RawT,QuoteT,MoreT,EndT} \<union>
   HeadT ` {..6} \<union> LetterT ` ref_chars t \<union>
   (\<lambda>(k,b). ListT k b) ` (insert None (Some ` {..<10^9}) \<times> UNIV)"

definition block_cells :: "tables \<Rightarrow> (tagB + nat option) set" where
 "block_cells t = Inl ` block_tags t \<union> Inr ` insert None (Some ` ref_chars t)"

fun pack_events :: "glyphs event list \<Rightarrow> (tagB + nat option) list" where
 "pack_events [] = []"
| "pack_events (Inl tag#es) = Inl tag#pack_events es"
| "pack_events (Inr xs#es) = map (\<lambda>c. Inr (Some c)) xs @ Inr None # pack_events es"

definition pack_blocks :: "block list \<Rightarrow> (tagB + nat option) list" where
 "pack_blocks bs = pack_events (streamB bs)"

section \<open>Prefix-free scalar fields\<close>

lemma packed_field [simp]:
 "(map (\<lambda>c. Inr (Some c)) xs @ Inr None # us =
   map (\<lambda>c. Inr (Some c)) ys @ Inr None # vs) \<longleftrightarrow> xs = ys \<and> us = vs"
proof (induction xs arbitrary: ys)
 case Nil
 then show ?case by (cases ys) simp_all
next
 case (Cons c cs)
 then show ?case by (cases ys) (simp_all add: conj_assoc)
qed

lemma packed_field_tag [simp]:
 "(map (\<lambda>c. Inr (Some c)) xs @ Inr None # us) \<noteq> Inl tag # vs" by (cases xs) simp_all

lemma packed_tag_field [simp]:
 "Inl tag # vs \<noteq> (map (\<lambda>c. Inr (Some c)) xs @ Inr None # us)" by (cases xs) simp_all

lemma pack_events_injective: "pack_events es = pack_events fs \<Longrightarrow> es = fs"
proof (induction es arbitrary: fs rule: pack_events.induct)
 case 1
 then show ?case by (cases fs) (auto, case_tac a, auto)
next
 case (2 tag es)
 show ?case
 proof (cases fs)
  case Nil
  with 2 show ?thesis by simp
 next
  case (Cons x xs)
  with 2 show ?thesis by (cases x; auto)
 qed
next
 case (3 head es)
 show ?case
 proof (cases fs)
  case Nil
  with 3 show ?thesis by simp
 next
  case (Cons x xs)
  with 3 show ?thesis by (cases x; auto)
 qed
qed

lemma pack_injective: "pack_blocks bs=pack_blocks cs \<Longrightarrow> bs=cs"
 unfolding pack_blocks_def by (rule stream_injective, rule pack_events_injective)

section \<open>Aggregate cost including every list boundary\<close>

abbreviation ecost where "ecost es \<equiv> sum_list (map event_cost es)"

lemma pack_events_length: "length (pack_events es) = sum_list (map event_cost es)"
 by (induction es rule: pack_events.induct) simp_all

lemma chunks_mass:
 assumes "\<And>x. x\<in>set xs \<Longrightarrow> Suc (ecost (f x)) \<le> 6 * m x"
 shows "ecost (chunks (map f xs)) \<le> Suc (6 * sum_list (map m xs))"
 using assms
proof (induction xs)
 case Nil
 then show ?case by simp
next
 case (Cons x xs)
 have u: "Suc (ecost (f x)) \<le> 6 * m x" by (rule Cons.prems) simp
 have v: "ecost (chunks (map f xs)) \<le> Suc (6 * sum_list (map m xs))"
   by (rule Cons.IH) (auto intro: Cons.prems)
 show ?case using u v by (simp add: distrib_left; arith)
qed

lemma textB_cost: "ecost (textB xs) = Suc (length xs)"
 unfolding textB_def by (induction xs) simp_all

lemma events_mass: "Suc (ecost (events b)) \<le> 6 * leaf_mass b"
proof (induction b)
 case (Quote bs)
 have u: "ecost (chunks (map events bs)) \<le> Suc (6 * forestB_mass bs)"
   by (rule chunks_mass) (auto intro: Quote.IH)
 show ?case using u by (simp; arith)
next
 case (Listing st tight bss)
 have u: "Suc (ecost (chunks (map events bs))) \<le> 6 * Suc (forestB_mass bs)"
   if h: "bs\<in>set bss" for bs
 proof -
  have v: "ecost (chunks (map events bs)) \<le> Suc (6 * forestB_mass bs)"
    by (rule chunks_mass) (auto intro: Listing.IH h)
  show ?thesis using v by (simp; arith)
 qed
 have v: "ecost (chunks (map (\<lambda>bs. chunks (map events bs)) bss))
    \<le> Suc (6 * sum_list (map (\<lambda>bs. Suc (forestB_mass bs)) bss))" by (rule chunks_mass) (rule u)
 show ?case using v by (simp add: comp_def; arith)
next
 case (Paragraph xs) then show ?case by (simp; arith)
next
 case (Header k xs) then show ?case by (simp; arith)
next
 case Thematic then show ?case by simp
next
 case (CodeBlock u v) then show ?case by (simp add: textB_cost; arith)
next
 case (RawBlock u) then show ?case by (simp add: textB_cost; arith)
qed

lemma streamB_mass: "sum_list (map event_cost (streamB bs)) \<le> 6 * forestB_mass bs + 1"
proof -
 have "ecost (chunks (map events bs)) \<le> Suc (6 * forestB_mass bs)"
   by (rule chunks_mass, rule events_mass)
 then show ?thesis by (simp add: streamB_def)
qed

lemma pack_length: "length (pack_blocks bs) \<le> 6 * forestB_mass bs + 1"
 unfolding pack_blocks_def pack_events_length by (rule streamB_mass)

section \<open>Finite cell alphabet\<close>

lemma finite_block_tags: "finite (block_tags t)" by (simp add: block_tags_def)

lemma pack_finite: "finite (block_cells t)" by (simp add: block_cells_def finite_block_tags)

lemma base_tags [simp]:
 "ParaT\<in>block_tags t" "RuleT\<in>block_tags t" "CodeT\<in>block_tags t"
 "RawT\<in>block_tags t" "QuoteT\<in>block_tags t"
 "MoreT\<in>block_tags t" "EndT\<in>block_tags t" by (simp_all add: block_tags_def)

lemma letter_tag: "c\<in>ref_chars t \<Longrightarrow> LetterT c\<in>block_tags t" by (auto simp: block_tags_def)
lemma heading_tag: "k\<le>6 \<Longrightarrow> HeadT k\<in>block_tags t" by (auto simp: block_tags_def)
lemma list_tag: "(\<forall>n. st=Some n \<longrightarrow> n < 10^9) \<Longrightarrow> ListT st b\<in>block_tags t"
proof -
 assume h: "\<forall>n. st=Some n \<longrightarrow> n < 10^9"
 have item: "(st,b) \<in> (insert None (Some ` {..<10^9}) \<times> UNIV)"
   using h by (cases st) auto
 show ?thesis unfolding block_tags_def by (intro UnI2) (use imageI[OF item, of "\<lambda>(k,b). ListT k b"] in simp)
qed

abbreviation word_events where
 "word_events t es \<equiv> (\<forall>e\<in>set es. case e of Inl tag \<Rightarrow> tag\<in>block_tags t | Inr xs \<Rightarrow> valid_ref_word t xs)"

lemma chunks_valid:
 assumes "\<And>x. x\<in>set xs \<Longrightarrow> word_events t (f x)"
 shows "word_events t (chunks (map f xs))"
 using assms
proof (induction xs)
 case Nil
 then show ?case by simp
next
 case (Cons x xs)
 have h: "word_events t (f x)" by (rule Cons.prems) simp
 have r: "word_events t (chunks (map f xs))" by (rule Cons.IH, rule Cons.prems) simp
 then show ?case using h by auto
qed

lemma textB_valid: "valid_ref_word t xs \<Longrightarrow> word_events t (textB xs)"
 by (auto simp: textB_def intro: letter_tag)

lemma events_valid: "leaf_valid t b \<Longrightarrow> word_events t (events b)"
proof (induction b)
 case (Quote bs)
 have h: "word_events t (chunks (map events bs))"
   by (rule chunks_valid, rule Quote.IH) (use Quote.prems in \<open>auto simp: list_all_iff\<close>)
 show ?case using h by simp
next
 case (Listing st tight bss)
 have h: "word_events t (chunks (map (\<lambda>bs. chunks (map events bs)) bss))"
   by (rule chunks_valid, rule chunks_valid) (use Listing.IH Listing.prems in \<open>auto simp: list_all_iff\<close>)
 have q: "ListT st tight \<in> block_tags t" by (rule list_tag) (use Listing.prems in simp)
 show ?case using h q by (simp add: comp_def)
next
 case (Paragraph xs) then show ?case by simp
next
 case (Header k xs) then show ?case by (auto intro: heading_tag)
next
 case Thematic then show ?case by simp
next
 case (CodeBlock u v)
 then have a: "valid_ref_word t u" "valid_ref_word t v" by simp_all
 then show ?case using textB_valid[OF a(1)] textB_valid[OF a(2)] by auto
next
 case (RawBlock u)
 then have a: "valid_ref_word t u" by simp
 then show ?case using textB_valid[OF a] by simp
qed

lemma streamB_valid:
 "(\<forall>b\<in>set bs. leaf_valid t b) \<Longrightarrow>
   (\<forall>e\<in>set (streamB bs). case e of Inl tag \<Rightarrow> tag\<in>block_tags t | Inr xs \<Rightarrow> valid_ref_word t xs)"
 unfolding streamB_def by (intro chunks_valid events_valid) simp

lemma pack_events_valid: "word_events t es \<Longrightarrow> set (pack_events es) \<subseteq> block_cells t"
 by (induction es rule: pack_events.induct) (auto simp: block_cells_def image_iff)

lemma pack_valid: "(\<forall>b\<in>set bs. leaf_valid t b) \<Longrightarrow> set (pack_blocks bs) \<subseteq> block_cells t"
 unfolding pack_blocks_def by (rule pack_events_valid, rule streamB_valid)

section \<open>Every reachable block state, including suspended siblings\<close>

definition startBlock where
 "startBlock xs = InvokeB (Suc (2 * length xs)) None False (initialB xs) []"
abbreviation liveBlocks where "liveBlocks u \<equiv> payloadB sib_mass tape_mass u"
definition line_cost where
 "line_cost u = (case firstB u of None \<Rightarrow> 0 | Some l \<Rightarrow> column l + colmass (content l))"

definition spaceB where
 "spaceB u = active_fuel u + length (callsB u) + liveBlocks u +
   rows_mass (sourceB (currentB u)) + line_cost u"

theorem blocks_run:
 "t \<turnstile>\<^sub>B (startBlock xs) \<longrightarrow>\<^sup>* (YieldB (Suc (2*length xs)) (finalB t xs) [])"
 unfolding startBlock_def finalB_def by (rule sequence_simulation[where ks="[]", simplified])

lemma visible_payload:
 assumes run: "t \<turnstile>\<^sub>B (startBlock xs) \<longrightarrow>\<^sup>* u"
 shows "liveBlocks u \<le> blocksK t * Suc (length xs)"
proof -
 have h: "liveBlocks u \<le> cursor_cost sib_mass tape_mass (finalB t xs)"
   unfolding finalB_def
 proof (rule reachable_payload_bound[OF _ _ _ _ _ run[unfolded startBlock_def]])
  show "\<And>s v. sib_mass s \<le> sib_mass (addB s v)" by (simp add: add_mass)
  show "\<And>s. sib_mass s \<le> sib_mass (blankB s)" by simp
  show "\<And>s c. sib_mass s + sib_mass c \<le> sib_mass (addB s (Some (Quote (rev (flushB c)))))"
    by (simp add: quote_mass)
  show "\<And>s d k c. sib_mass s + sib_mass c \<le> sib_mass (addItem s d k c)"
    by (rule item_growth[THEN conjunct1])
  show "\<And>v ds. tape_mass ds \<le> tape_mass (v#ds)" by (simp add: tape_mass_def)
 qed
 have "cursor_cost sib_mass tape_mass (finalB t xs) \<le> creditB t (finalB t xs)"
   by (cases "finalB t xs") simp
 then show ?thesis using h block_credit[of t xs] by arith
qed

theorem blocks_space:
 assumes run: "t \<turnstile>\<^sub>B (startBlock xs) \<longrightarrow>\<^sup>* u"
 shows "spaceB u \<le> (blocksK t + 10) * Suc (length xs)"
   and "set (controlB u) \<subseteq> return_alphabet"
proof -
 note h = run[unfolded startBlock_def]
 note ctrl = block_control_bound[OF h]
 show "set (controlB u) \<subseteq> return_alphabet" using ctrl by blast
 obtain pre where inpt: "rowsOf xs = pre @ sourceB (currentB u)"
   using reachable_suffix[OF h] by (auto simp: initialB_def)
 have sz: "rows_mass (sourceB (currentB u)) \<le> 4 * Suc (length xs)"
   using cols_rows[of xs] by (simp only: inpt rows_mass_append; arith)
 have first: "line_cost u \<le> rows_mass (sourceB (currentB u))"
 proof (cases "firstB u")
  case None
  then show ?thesis by (simp add: line_cost_def)
 next
  case (Some l)
  obtain x ys where eq: "sourceB (currentB u)=x#ys"
    "column l + colmass (content l) \<le> colmass x"
     using reachable_firstLine[OF h Some] by blast
  show ?thesis using eq by (simp add: line_cost_def Some; arith)
 qed
 show "spaceB u \<le> (blocksK t + 10) * Suc (length xs)"
   unfolding spaceB_def distrib_right
   using ctrl[THEN conjunct1] sz first visible_payload[OF run] by arith
qed

section \<open>Input alphabet and the extracted document\<close>

lemma splitGlyphs_valid:
 assumes "valid_ref_word t xs" "valid_ref_word t cur" "rows_valid t acc"
 shows "rows_valid t (splitGlyphs xs sep cur acc)"
 using assms
proof (induction xs arbitrary: cur acc)
 case Nil
 then show ?case by simp
next
 case (Cons c cs)
 have cs: "valid_ref_word t cs" using Cons.prems by auto
 show ?case
 proof (cases "c=sep")
  case True
  have "rows_valid t (splitGlyphs cs sep [] (rev cur # acc))"
    by (rule Cons.IH[OF cs]) (simp_all add: Cons.prems)
  then show ?thesis by (simp add: True)
 next
  case False
  have "rows_valid t (splitGlyphs cs sep (c#cur) acc)"
    by (rule Cons.IH[OF cs _ Cons.prems(3)]) (use Cons.prems in auto)
  then show ?thesis by (simp add: False)
 qed
qed

lemma rowsOf_valid:
 assumes "valid_ref_word t xs"
 shows "rows_valid t (rowsOf xs)"
proof -
 have h: "rows_valid t (splitGlyphs xs lf [] [])" by (rule splitGlyphs_valid[OF assms]) simp_all
 show ?thesis using h by (auto simp: rowsOf_def Let_def split: if_splits dest: in_set_butlastD)
qed

lemma normalizeAcc_valid:
 assumes "valid_ref_word t acc"
 shows "valid_ref_word t (normalizeAcc xs cr acc)"
 using assms
proof (induction xs arbitrary: cr acc)
 case Nil
 then show ?case by simp
next
 case (Cons c cs)
 have d: "(if c=13 then lf else scalar c) \<in> ref_chars t"
   by (rule subsetD[OF ref_chars_unicode]) (simp add: scalar_range)
 show ?case unfolding normalizeAcc.simps
   by (rule Cons.IH, cases "c=lf \<and> cr") (simp_all add: d Cons.prems)
qed
lemma normalize_valid: "valid_ref_word t (normalize xs)"
 unfolding normalize_def by (rule normalizeAcc_valid) simp

theorem extract_valid:
 assumes src: "valid_ref_word t xs" and res: "extractBlocks t xs = (bs,ds)"
 shows "(\<forall>b\<in>set bs. leaf_valid t b) \<and> tape_valid t ds"
proof -
 have h: "cursor_valid t (finalB t xs)"
   unfolding finalB_def initialB_def by (rule sequence_valid[OF rowsOf_valid[OF src]])
 obtain s env rest where c: "finalB t xs = Cursor s env rest" by (cases "finalB t xs")
 have bs: "bs = rev (flushB s)" and ds: "ds = rev env"
   using res by (simp_all add: extract_eq c)
 show ?thesis unfolding bs ds using h by (simp add: c siblings_valid_def)
qed

section \<open>One finite word for all live block data\<close>

text \<open>The code of a pending list uses the same listing as the emitted
forest. Only the presence of a pending list, its marker, and the sibling flags
have to be recorded separately. Numeric budgets and columns use unary words.
The slot codes store neither their own copies of a path nor source positions.\<close>

datatype bcell = ModeC "bool option" | DotC
   | FlagC "nat option \<times> bool \<times> bool \<times> bool"
   | RetC "return_kind option" | BlockC "tagB + nat option"
   | DataC "nat option" | GlyphC nat

type_synonym bword = "bcell option list"

definition fieldB :: "('a \<Rightarrow> bcell) \<Rightarrow> 'a list \<Rightarrow> bword" where
 "fieldB f xs = map (Some \<circ> f) xs @ [None]"

lemma fieldB_prefix:
 assumes inj: "inj f"
 shows "(fieldB f xs @ u = fieldB f ys @ v) \<longleftrightarrow> (xs=ys \<and> u=v)"
 unfolding fieldB_def
 by (induction xs arbitrary: ys) (case_tac ys; simp add: inj_eq[OF inj] conj_assoc)+

lemma inj_BlockC: "inj BlockC" by (simp add: inj_def)
lemma inj_DataC: "inj DataC" by (simp add: inj_def)
lemma inj_GlyphC: "inj GlyphC" by (simp add: inj_def)

lemmas fieldsB [simp] = fieldB_prefix[OF inj_BlockC] fieldB_prefix[OF inj_DataC] fieldB_prefix[OF inj_GlyphC]

definition unaryB :: "nat \<Rightarrow> bword" where
 "unaryB n = replicate n (Some DotC) @ [None]"

lemma unaryB_prefix [simp]:
 "(unaryB m @ u = unaryB n @ v) \<longleftrightarrow> (m=n \<and> u=v)"
 unfolding unaryB_def
 by (induction m arbitrary: n) (case_tac n; simp)+

fun rows_code :: "linesCM \<Rightarrow> bword" where
 "rows_code [] = [None]"
| "rows_code (x#xs) = Some DotC # fieldB GlyphC x @ rows_code xs"

lemma rows_code_prefix [simp]:
 "(rows_code xs @ u = rows_code ys @ v) \<longleftrightarrow> (xs=ys \<and> u=v)"
 by (induction xs arbitrary: ys) (case_tac ys; simp add: conj_assoc)+

fun line_code :: "line option \<Rightarrow> bword" where
 "line_code None = [None]"
| "line_code (Some l) = Some DotC # unaryB (column l) @ fieldB GlyphC (content l)"

lemma line_code_prefix [simp]:
 "(line_code l @ u = line_code m @ v) \<longleftrightarrow> (l=m \<and> u=v)"
proof (cases l)
 case None
 then show ?thesis by (cases m) simp_all
next
 case (Some x)
 then show ?thesis
 proof (cases m)
  case None
  with Some show ?thesis by simp
 next
  case (Some y)
  have eq: "x=y \<longleftrightarrow> column x=column y \<and> content x=content y" by (cases x; cases y) simp
  with Some \<open>l=Some x\<close> show ?thesis by (simp add: conj_assoc)
 qed
qed

fun batch_marker :: "batch option \<Rightarrow> nat option" where
 "batch_marker None = None"
| "batch_marker (Some (Batch d k tight items)) = Some d"

definition flagsB where
 "flagsB s = (batch_marker (pendingB s), seenB s, separated s, gapB s)"

definition siblings_code :: "siblings \<Rightarrow> bword" where
 "siblings_code s = Some (FlagC (flagsB s)) # fieldB BlockC (pack_blocks (flushB s))"

lemma flushed_injective:
 assumes "flagsB s = flagsB p" "flushB s = flushB p"
 shows "s = p"
proof -
 obtain xs a f g h where s: "s=Siblings xs a f g h" by (cases s)
 obtain ys b i j k where p: "p=Siblings ys b i j k" by (cases p)
 show ?thesis using assms unfolding s p flagsB_def flushB_def
   by (cases a; cases b) (auto split: batch.splits)
qed

lemma siblings_code_prefix [simp]:
 "(siblings_code s @ u = siblings_code p @ v) \<longleftrightarrow> (s=p \<and> u=v)"
 by (auto simp: siblings_code_def dest: pack_injective intro: flushed_injective)

fun slots_code :: "block_slot list \<Rightarrow> bword" where
 "slots_code [] = [None]"
| "slots_code (Spent#ks) = Some (RetC None)#slots_code ks"
| "slots_code (Saved r s#ks) = Some (RetC (Some r))#siblings_code s @ slots_code ks"

lemma slots_code_prefix [simp]:
 "(slots_code ks @ u = slots_code js @ v) \<longleftrightarrow> (ks=js \<and> u=v)"
proof (induction ks arbitrary: js)
 case Nil
 show ?case
 proof (cases js)
  case Nil
  then show ?thesis by simp
 next
  case (Cons j rest)
  then show ?thesis by (cases j) simp_all
 qed
next
 case (Cons k ks)
 show ?case
 proof (cases js)
  case Nil
  then show ?thesis by (cases k) simp_all
 next
  case (Cons j rest)
  with \<open>\<And>js. (slots_code ks @ u = slots_code js @ v) \<longleftrightarrow> (ks=js \<and> u=v)\<close>
    show ?thesis by (cases k; cases j) (simp_all add: conj_assoc)
 qed
qed

lemma slots_code_inj [simp]: "(slots_code ks = slots_code js) \<longleftrightarrow> ks=js"
 using slots_code_prefix[of ks "[]" js "[]"] by (simp only: append_Nil2 simp_thms)

fun cursor_code :: "cursorB \<Rightarrow> bword" where
 "cursor_code (Cursor s ds rows) = siblings_code s @ fieldB DataC (encode_refs ds) @ rows_code rows"

lemma cursor_code_prefix [simp]:
 "(cursor_code a @ u = cursor_code b @ v) \<longleftrightarrow> (a=b \<and> u=v)"
 by (cases a; cases b) (auto dest: ref_code_inject)

fun modeB :: "block_machine \<Rightarrow> bool option" where
 "modeB (InvokeB n fl e c ks) = Some e"
| "modeB (YieldB n c ks) = None"

definition machine_code :: "block_machine \<Rightarrow> bword" where
 "machine_code u = Some (ModeC (modeB u)) #
   unaryB (active_fuel u) @ line_code (firstB u) @
   cursor_code (currentB u) @ slots_code (callsB u) @ [None]"

section \<open>Length of the complete encoding\<close>

lemma fieldB_size [simp]: "length (fieldB f xs) = Suc (length xs)" by (simp add: fieldB_def)

lemma unaryB_size [simp]: "length (unaryB n) = Suc n" by (simp add: unaryB_def)

lemma rows_code_size: "length (rows_code rows) \<le> 2 * rows_mass rows + 1"
proof (induction rows)
 case Nil
 show ?case by simp
next
 case (Cons x xs)
 show ?case using Cons.IH length_colmass[of x] by (simp; arith)
qed

lemma line_code_size: "length (line_code (firstB u)) \<le> line_cost u + 3"
 unfolding line_cost_def by (cases "firstB u") (simp_all add: length_colmass)

lemma siblings_code_size: "length (siblings_code s) \<le> 6 * sib_mass s + 3"
 using pack_length[of "flushB s"] by (simp add: siblings_code_def sib_mass_def)

lemma slots_code_size:
 "length (slots_code ks) \<le> 6 * saved_cost sib_mass ks + 4 * length ks + 1"
proof (induction ks)
 case Nil
 show ?case by simp
next
 case (Cons k ks)
 show ?case
 proof (cases k)
  case Spent
  then show ?thesis using Cons.IH by (simp; arith)
 next
  case (Saved r s)
  then show ?thesis using Cons.IH siblings_code_size[of s] by (simp; arith)
 qed
qed

lemma cursor_code_size:
 "length (cursor_code c) \<le> 6 * cursor_cost sib_mass tape_mass c + 2 * rows_mass (sourceB c) + 5"
proof (cases c)
 case (Cursor s ds rows)
 show ?thesis using siblings_code_size[of s] ref_code_length[of ds] rows_code_size[of rows]
   by (simp add: Cursor; arith)
qed

theorem machine_code_length: "length (machine_code u) \<le> 12 * Suc (spaceB u)"
 using cursor_code_size[of "currentB u"] slots_code_size[of "callsB u"] line_code_size[of u]
 by (simp add: machine_code_def spaceB_def payloadB_def; arith)

section \<open>Fixed cell alphabet\<close>

definition flags_alphabet :: "(nat option \<times> bool \<times> bool \<times> bool) set" where
 "flags_alphabet = insert None (Some ` {..127}) \<times> UNIV"

definition machine_alphabet :: "tables \<Rightarrow> bcell option set" where
 "machine_alphabet t = insert None (Some ` (
    {DotC} \<union> ModeC ` UNIV \<union> FlagC ` flags_alphabet \<union> RetC ` return_alphabet \<union>
    BlockC ` block_cells t \<union> DataC ` ref_alphabet t \<union> GlyphC ` ref_chars t))"

theorem machine_alphabet_finite: "finite (machine_alphabet t)"
 by (simp add: machine_alphabet_def flags_alphabet_def finite_return_alphabet pack_finite)

lemma code_letters:
 "None \<in> machine_alphabet t"
 "Some DotC \<in> machine_alphabet t"
 "Some (ModeC m) \<in> machine_alphabet t"
 "k \<in> return_alphabet \<Longrightarrow> Some (RetC k) \<in> machine_alphabet t"
 "f \<in> flags_alphabet \<Longrightarrow> Some (FlagC f) \<in> machine_alphabet t"
 "b \<in> block_cells t \<Longrightarrow> Some (BlockC b) \<in> machine_alphabet t"
 "d \<in> ref_alphabet t \<Longrightarrow> Some (DataC d) \<in> machine_alphabet t"
 "x \<in> ref_chars t \<Longrightarrow> Some (GlyphC x) \<in> machine_alphabet t"
 unfolding machine_alphabet_def by (auto intro: imageI)

lemma unaryB_valid: "set (unaryB n) \<subseteq> machine_alphabet t"
 by (auto simp: unaryB_def intro: code_letters)

lemma fieldB_valid:
 assumes "set xs \<subseteq> A" "\<And>x. x \<in> A \<Longrightarrow> Some (f x) \<in> machine_alphabet t"
 shows "set (fieldB f xs) \<subseteq> machine_alphabet t"
 using assms by (auto simp: fieldB_def intro: code_letters)

lemma rows_code_valid:
 "rows_valid t xs \<Longrightarrow> set (rows_code xs) \<subseteq> machine_alphabet t"
proof (induction xs)
 case Nil
 show ?case by (simp add: code_letters)
next
 case (Cons x xs)
 have f: "set (fieldB GlyphC x) \<subseteq> machine_alphabet t"
   by (rule fieldB_valid[OF _ code_letters(8)]) (use Cons.prems in auto)
 have g: "set (rows_code xs) \<subseteq> machine_alphabet t" by (rule Cons.IH) (use Cons.prems in auto)
 show ?case by (simp add: code_letters f g)
qed

lemma line_code_valid:
 "(\<forall>l. fl=Some l \<longrightarrow> valid_ref_word t (content l)) \<Longrightarrow>
   set (line_code fl) \<subseteq> machine_alphabet t"
proof (cases fl)
 case None
 then show ?thesis by (simp add: code_letters)
next
 case (Some l)
 assume h: "\<forall>l. fl=Some l \<longrightarrow> valid_ref_word t (content l)"
 have f: "set (fieldB GlyphC (content l)) \<subseteq> machine_alphabet t"
   by (rule fieldB_valid[OF _ code_letters(8)]) (use h Some in auto)
 show ?thesis by (simp add: Some code_letters unaryB_valid f)
qed

lemma flagsB_valid:
 assumes sv: "siblings_valid t s"
 shows "flagsB s \<in> flags_alphabet"
proof (cases "pendingB s")
 case None
 then show ?thesis by (simp add: flagsB_def flags_alphabet_def)
next
 case (Some a)
 obtain d st tight items where h: "a=Batch d st tight items" by (cases a)
 have d: "d\<le>127" using sv Some h unfolding siblings_valid_def by blast
 show ?thesis by (simp add: flagsB_def flags_alphabet_def Some h d)
qed

lemma siblings_code_valid:
 assumes sv: "siblings_valid t s"
 shows "set (siblings_code s) \<subseteq> machine_alphabet t"
proof -
 have f: "set (fieldB BlockC (pack_blocks (flushB s))) \<subseteq> machine_alphabet t"
   by (rule fieldB_valid[OF pack_valid code_letters(6)]) (use sv in \<open>auto simp: siblings_valid_def\<close>)
 show ?thesis by (simp add: siblings_code_def code_letters(5)[OF flagsB_valid[OF sv]] f)
qed

lemma slots_code_valid:
 "(\<forall>k\<in>set ks. slot_valid t k) \<Longrightarrow> set (slots_code ks) \<subseteq> machine_alphabet t"
proof (induction ks)
 case Nil
 show ?case by (simp add: code_letters)
next
 case (Cons k ks)
 have tail: "set (slots_code ks) \<subseteq> machine_alphabet t" by (rule Cons.IH) (use Cons.prems in auto)
 show ?case
 proof (cases k)
  case Spent
  have valid: "None \<in> return_alphabet" by (simp add: return_alphabet_def)
  show ?thesis by (simp add: Spent tail code_letters(4)[OF valid])
 next
  case (Saved r s)
  have r: "Some r \<in> return_alphabet" using Cons.prems Saved by (auto simp: return_alphabet_def)
  have s: "set (siblings_code s) \<subseteq> machine_alphabet t"
    by (rule siblings_code_valid) (use Cons.prems Saved in auto)
  show ?thesis by (simp add: Saved tail s code_letters(4)[OF r])
 qed
qed

lemma cursor_code_valid:
 assumes c: "cursor_valid t z"
 shows "set (cursor_code z) \<subseteq> machine_alphabet t"
proof (cases z)
 case (Cursor s ds xs)
 have h: "siblings_valid t s" "tape_valid t ds" "rows_valid t xs" using c Cursor by simp_all
 have tape: "set (fieldB DataC (encode_refs ds)) \<subseteq> machine_alphabet t"
   by (rule fieldB_valid[OF h(2) code_letters(7)])
 show ?thesis by (simp add: Cursor siblings_code_valid[OF h(1)] rows_code_valid[OF h(3)] tape)
qed

theorem machine_code_valid:
 assumes "machine_valid t u"
 shows "set (machine_code u) \<subseteq> machine_alphabet t"
proof -
 have data: "cursor_valid t (currentB u)" "\<forall>k\<in>set (callsB u). slot_valid t k"
     "\<forall>l. firstB u=Some l \<longrightarrow> valid_ref_word t (content l)"
   using assms unfolding machine_valid_def by blast+
 show ?thesis by (simp add: machine_code_def code_letters unaryB_valid line_code_valid[OF data(3)]
     cursor_code_valid[OF data(1)] slots_code_valid[OF data(2)])
qed

end
