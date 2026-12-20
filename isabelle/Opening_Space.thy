theory Opening_Space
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

lemma length_colmass: "length xs \<le> colmass xs"
 by (induction xs) (auto split: if_splits)
lemma colmass_length: "colmass xs \<le> 4 * length xs"
 by (induction xs) (auto split: if_splits)
lemma ink_length: "ink xs \<le> length xs"
 by (simp add: ink_def)

lemma ink_blank: "ink xs = 0 \<longleftrightarrow> list_all horizontal xs"
 by (induction xs) (auto simp: ink_def)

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

lemma colmass_spaces: "colmass (replicate k sp @ xs) = k + colmass xs"
 by (induction k) simp_all

lemma ink_spaces: "ink (replicate k sp @ xs) = ink xs"
 by (induction k) (simp_all add: ink_def)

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
   colmass (content l) \<le> colmass x \<and> ink (content l) \<le> ink x"
 by (drule view_mass_general) simp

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
 have b: "ink (drop (Suc k) (content p)) < ink (content p)"
   by (rule ink_drop_marker[OF mark])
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
 "(Option.bind (guardP b) f = Some x) = (b \<and> f () = Some x)"
 by (cases b) (simp_all add: guardP_def)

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

end
