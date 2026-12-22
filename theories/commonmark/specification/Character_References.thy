theory Character_References
  imports CM_Syntax.Vocabulary
begin

section \<open>CommonMark 0.31.2, 2.4-2.5 and 4.7: decoding and label lookup\<close>

text \<open>This theory is the lexical layer of the declarative specification. It relates
  source text to decoded text (backslash escapes and entity or numeric character
  references, sections 2.4 and 2.5), normalizes link labels (section 4.7) and
  chooses the earliest definition with a given normalized label (section 4.7:
  ``If there are multiple matching reference link definitions, the one that comes
  first in the document is used''). Everything is stated as inductive judgments or
  definitions with lexical side conditions; no rule refers to the converter.\<close>

subsection \<open>Numeric character references (section 2.5)\<close>

text \<open>The value of a single digit in base 10 or base 16. Hexadecimal digits are
  @{text "0-9"}, @{text "a-f"} and @{text "A-F"}.\<close>

definition spec_dec_digit_value :: "nat \<Rightarrow> scalar \<Rightarrow> nat \<Rightarrow> bool" where
  "spec_dec_digit_value b c v =
    ((b = 10 \<or> b = 16) \<and>
     ((48 \<le> point c \<and> point c \<le> 57 \<and> v = point c - 48) \<or>
      (b = 16 \<and> 97 \<le> point c \<and> point c \<le> 102 \<and> v = point c - 87) \<or>
      (b = 16 \<and> 65 \<le> point c \<and> point c \<le> 70 \<and> v = point c - 55)))"

text \<open>A digit string denotes its positional value, most significant digit first.\<close>

definition spec_dec_numeral :: "nat \<Rightarrow> source \<Rightarrow> nat \<Rightarrow> bool" where
  "spec_dec_numeral b ds n =
    (\<exists>vs. list_all2 (spec_dec_digit_value b) ds vs \<and> n = foldl (\<lambda>a v. a * b + v) 0 vs)"

text \<open>``Invalid Unicode code points will be replaced by the REPLACEMENT CHARACTER
  (U+FFFD). For security reasons, the code point U+0000 will also be replaced by
  U+FFFD.'' Invalid code points are the surrogates and everything above U+10FFFF.\<close>

definition spec_dec_codepoint :: "nat \<Rightarrow> scalar \<Rightarrow> bool" where
  "spec_dec_codepoint n c =
    ((n \<noteq> 0 \<and> scalar_valid n \<and> c = scalar_of n) \<or>
     ((n = 0 \<or> \<not> scalar_valid n) \<and> c = scalar_of 65533))"

subsection \<open>Entity lexemes (section 2.5)\<close>

text \<open>@{text "spec_entity lexeme decoded"} relates a complete entity or numeric
  character reference, including the leading @{text "&"} and trailing @{text ";"},
  to its decoded scalars. Three forms:
  \<^item> @{text "&"} followed by a valid HTML5 entity name (a non-empty ASCII
    alphanumeric string found in the pinned entity table, whose value is one or two
    scalars) and @{text ";"};
  \<^item> decimal: @{text "&#"} followed by 1-7 decimal digits and @{text ";"};
  \<^item> hexadecimal: @{text "&#"}, then @{text "X"} or @{text "x"}, then 1-6
    hexadecimal digits and @{text ";"}.\<close>

inductive spec_entity :: "source \<Rightarrow> source \<Rightarrow> bool" where
  spec_entity_named:
    "\<lbrakk> nm \<noteq> []; list_all ascii_alnum nm; entity_name nm = Some d \<rbrakk>
      \<Longrightarrow> spec_entity (ascii ''&'' @ nm @ ascii '';'') d"
| spec_entity_decimal:
    "\<lbrakk> ds \<noteq> []; length ds \<le> 7; spec_dec_numeral 10 ds n; spec_dec_codepoint n c \<rbrakk>
      \<Longrightarrow> spec_entity (ascii ''&#'' @ ds @ ascii '';'') [c]"
| spec_entity_hex:
    "\<lbrakk> x \<in> set (ascii ''xX''); ds \<noteq> []; length ds \<le> 6; spec_dec_numeral 16 ds n;
       spec_dec_codepoint n c \<rbrakk>
      \<Longrightarrow> spec_entity (ascii ''&#'' @ x # ds @ ascii '';'') [c]"

subsection \<open>Escapes and entities in running text (sections 2.4 and 2.5)\<close>

definition spec_dec_backslash :: scalar where
  "spec_dec_backslash = scalar_of 92"

text \<open>A complete entity lexeme begins at the head of the text. This is a predicate
  of the lower stratum @{const spec_entity}; it is used only to forbid the literal
  reading of an @{text "&"} that starts a reference.\<close>

definition spec_dec_entity_at :: "source \<Rightarrow> bool" where
  "spec_dec_entity_at xs = (\<exists>p s d. xs = p @ s \<and> spec_entity p d)"

text \<open>The scalar @{text c}, followed by @{text xs}, starts a lexical escape: either a
  backslash before ASCII punctuation (section 2.4) or an entity lexeme. A backslash
  before any other character, in particular before a line ending, is literal
  (``Backslashes before other characters are treated as literal backslashes''); the
  backslash-newline hard break is therefore not decoded here.\<close>

definition spec_dec_special :: "scalar \<Rightarrow> source \<Rightarrow> bool" where
  "spec_dec_special c xs =
    ((c = spec_dec_backslash \<and> (\<exists>d r. xs = d # r \<and> ascii_punct d)) \<or>
     spec_dec_entity_at (c # xs))"

text \<open>@{text "spec_decode raw decoded"} reads the text from left to right. At each
  position exactly one rule applies: a backslash escape yields the punctuation
  character, an entity lexeme yields its replacement, and every other scalar stands
  for itself. An escaped @{text "&"} does not start a reference because the escape
  consumes it first, and an entity lexeme is delimited by the first following
  @{text ";"}, so the decoding is a function of the input.\<close>

inductive spec_decode :: "source \<Rightarrow> source \<Rightarrow> bool" where
  spec_decode_nil: "spec_decode [] []"
| spec_decode_escape:
    "\<lbrakk> ascii_punct c; spec_decode xs ys \<rbrakk>
      \<Longrightarrow> spec_decode (spec_dec_backslash # c # xs) (c # ys)"
| spec_decode_entity:
    "\<lbrakk> spec_entity p d; spec_decode xs ys \<rbrakk>
      \<Longrightarrow> spec_decode (p @ xs) (d @ ys)"
| spec_decode_plain:
    "\<lbrakk> \<not> spec_dec_special c xs; spec_decode xs ys \<rbrakk>
      \<Longrightarrow> spec_decode (c # xs) (c # ys)"

subsection \<open>Label normalization (section 4.7)\<close>

text \<open>Only the space, the tab and the line ending count as blank in a label
  (``strip leading and trailing spaces, tabs, and line endings''); other Unicode
  white space, such as U+00A0, is an ordinary label character. Line endings are LF
  after the normalization of section 2.3.\<close>

definition spec_label_blank :: "scalar \<Rightarrow> bool" where
  "spec_label_blank c = (point c = 32 \<or> point c = 9 \<or> point c = 10)"

text \<open>@{text "spec_label_split folded words"}: the case-folded text consists of the
  non-blank maximal words @{text words}, separated and surrounded by arbitrary runs of
  blank scalars. Maximality of the words and of the leading run follows from the side
  conditions: a word is non-empty and blank-free, and the remainder is empty or starts
  with a blank.\<close>

inductive spec_label_split :: "source \<Rightarrow> source list \<Rightarrow> bool" where
  spec_label_split_blank:
    "list_all spec_label_blank xs \<Longrightarrow> spec_label_split xs []"
| spec_label_split_word:
    "\<lbrakk> list_all spec_label_blank p; w \<noteq> []; list_all (\<lambda>c. \<not> spec_label_blank c) w;
       r = [] \<or> (\<exists>b r'. r = b # r' \<and> spec_label_blank b); spec_label_split r ws \<rbrakk>
      \<Longrightarrow> spec_label_split (p @ w @ r) (w # ws)"

text \<open>Consecutive internal blank runs collapse to one space.\<close>

fun spec_label_join :: "source list \<Rightarrow> source" where
  "spec_label_join [] = []"
| "spec_label_join [w] = w"
| "spec_label_join (w # v # ws) = w @ scalar_of 32 # spec_label_join (v # ws)"

text \<open>@{text "spec_label raw key"}: @{text raw} is the text strictly between the
  brackets, exactly as written (backslash escapes and entities are not decoded:
  ``matching is performed on normalized strings, not parsed inline content'').
  The key is obtained by the Unicode full case fold of every scalar (example 540,
  where U+1E9E matches @{text "SS"}), then trimming and collapsing blank runs.
  Whether @{text raw} is a valid label (some non-blank character, at most 999
  characters, no unescaped brackets) is decided by the caller.\<close>

definition spec_label :: "source \<Rightarrow> source \<Rightarrow> bool" where
  "spec_label raw key =
    (\<exists>ws. spec_label_split (concat (map full_fold raw)) ws \<and> key = spec_label_join ws)"

subsection \<open>Earliest matching definition (section 4.7)\<close>

text \<open>@{text "spec_first refs key t"}: @{text key} is an already normalized label;
  @{text t} is the target of the first definition in document order whose
  normalized key equals it, even if the use of the label precedes the definition.
  Later definitions with the same key are ignored. The lookup is stated on the list
  of definitions in source order, with stored keys normalized.\<close>

inductive spec_first :: "references \<Rightarrow> source \<Rightarrow> target \<Rightarrow> bool" where
  spec_first_here: "spec_first ((k, t) # rs) k t"
| spec_first_later:
    "\<lbrakk> k' \<noteq> k; spec_first rs k t \<rbrakk> \<Longrightarrow> spec_first ((k', t') # rs) k t"

lemma spec_first_functional:
  assumes "spec_first rs k t"
  shows "spec_first rs k u \<Longrightarrow> u = t"
  using assms
  by (induction rule: spec_first.induct) (auto elim: spec_first.cases)

text \<open>Operational reading of the lookup: the chosen definition is preceded only by
  definitions with other keys.\<close>

lemma spec_first_iff:
  "spec_first rs k (t :: target) \<longleftrightarrow>
    (\<exists>pre post. rs = pre @ (k, t) # post \<and> (\<forall>u. (k, u) \<notin> set pre))"
proof
  assume "spec_first rs k t"
  then show "\<exists>pre post. rs = pre @ (k, t) # post \<and> (\<forall>u. (k, u) \<notin> set pre)"
  proof induction
    case (spec_first_here k t rs)
    show ?case by (rule exI[of _ "[]"], rule exI[of _ rs]) simp
  next
    case (spec_first_later k' k rs t u)
    from spec_first_later.IH obtain pre post
      where pre: "rs = pre @ (k, t) # post" "\<forall>u. (k, u) \<notin> set pre" by blast
    have "(k', u) # rs = ((k', u) # pre) @ (k, t) # post"
      "\<forall>v. (k, v) \<notin> set ((k', u) # pre)"
      using pre spec_first_later.hyps(1) by auto
    then show ?case by blast
  qed
next
  assume "\<exists>pre post. rs = pre @ (k, t) # post \<and> (\<forall>u. (k, u) \<notin> set pre)"
  then obtain pre post where "rs = pre @ (k, t) # post" "\<forall>u. (k, u) \<notin> set pre" by blast
  then show "spec_first rs k t"
  proof (induction pre arbitrary: rs)
    case Nil
    then show ?case by (simp add: spec_first_here)
  next
    case (Cons p pre)
    obtain k' u where p: "p = (k', u)" by (cases p)
    with Cons.prems have "k' \<noteq> k" by auto
    moreover from Cons.IH[of "pre @ (k, t) # post"] Cons.prems
    have "spec_first (pre @ (k, t) # post) k t" by simp
    ultimately show ?case using Cons.prems p by (auto intro: spec_first_later)
  qed
qed

end
