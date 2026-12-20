theory Opening_Alphabet
imports Opening_Space Reference_Encoding
begin

section \<open>Preservation of a fixed alphabet through container prefixes\<close>

lemma op_space_char: "sp \<in> ref_chars t" by (simp add: ref_chars_def)
lemma op_lf_char: "lf \<in> ref_chars t" by (simp add: ref_chars_def)
lemma op_drop_chars:
 "valid_ref_word t xs \<Longrightarrow> valid_ref_word t (drop k xs)"
 by (erule subset_trans[OF set_drop_subset])
lemma op_dropWhile_chars:
 "valid_ref_word t xs \<Longrightarrow> valid_ref_word t (dropWhile f xs)"
 by (auto dest: set_dropWhileD)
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

end
