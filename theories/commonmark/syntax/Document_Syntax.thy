theory Document_Syntax
  imports Unicode_Scalar RTG.RTG_Attributes RTG.RTG_Structure
begin

text \<open>Half-open intervals in the source. Positions count scalars, not bytes
  or UTF-16 code units.\<close>

datatype span = Span (left_pos: nat) (right_pos: nat)

definition in_bounds :: "source \<Rightarrow> span \<Rightarrow> bool" where
  "in_bounds xs s = (left_pos s \<le> right_pos s \<and> right_pos s \<le> length xs)"

definition excerpt :: "source \<Rightarrow> span \<Rightarrow> source" where
  "excerpt xs s = drop (left_pos s) (take (right_pos s) xs)"

lemma excerpt_length:
  "in_bounds xs s \<Longrightarrow> length (excerpt xs s) = right_pos s - left_pos s"
  by (simp add: in_bounds_def excerpt_def)

lemma excerpt_split:
  assumes "i \<le> j" "j \<le> k"
  shows "excerpt xs (Span i k) = excerpt xs (Span i j) @ excerpt xs (Span j k)"
proof -
  have eq: "take j (take k xs) = take j xs" using assms by simp
  have "drop i (take k xs) = drop i (take j (take k xs)) @ drop j (take k xs)"
    using take_drop[of "j-i" i "take k xs"] assms
      append_take_drop_id[of "j-i" "drop i (take k xs)"]
    by (simp add: add.commute)
  then show ?thesis by (simp only: eq excerpt_def span.sel)
qed

text \<open>References retain their source order. The target contains a decoded
  destination and optional decoded title, not HTML or a URL-encoded string.\<close>

datatype target = Target (destination: source) (link_title: "source option")
type_synonym references = "(source \<times> target) list"

text \<open>The payload parameter distinguishes block recognition from resolved
  documents. Code blocks carry the info string followed by literal content.
  A list has an optional ordered start, a tightness flag and item bodies.\<close>

rtg_structure where \<open>
  Inline ::= Text(source) | SoftBreak | HardBreak | CodeSpan(source) | RawInline(source)
    | Emphasis(Inline*) | Strong(Inline*) | Link(target, Inline*) | Image(target, Inline*)
  Block(a) ::= Paragraph(a) | Heading(nat, a) | ThematicBreak | CodeBlock(source, source)
    | RawBlock(source) | BlockQuote(Block(a)*) | ListBlock(nat?, bool, Block(a)**)
  Outline ::= Block(source)*
  Document ::= Block(Inline*)*
\<close>

section \<open>CommonMark 2.1: character classes\<close>

definition ascii :: "string \<Rightarrow> source" where
  "ascii s = map (scalar_of \<circ> of_char) s"

rtg_class horizontal :: "scalar \<Rightarrow> bool" where
  "horizontal c" ::= "point c" in [" " | 9]
rtg_end

rtg_attribute ascii_control :: "scalar \<Rightarrow> bool" where \<open>
  ASCIIControl(c) ::= point c < 32 \<or> point c = 127
\<close>

rtg_attribute ascii_punct :: "scalar \<Rightarrow> bool" where \<open>
  ASCIIPunctuation(c) ::= let(n = point c) {
    (ASCII ''!'' \<le> n \<and> n \<le> ASCII ''/'') \<or>
    (ASCII '':'' \<le> n \<and> n \<le> ASCII ''@'') \<or>
    (ASCII ''['' \<le> n \<and> n \<le> ASCII ''`'') \<or>
    (ASCII ''{'' \<le> n \<and> n \<le> ASCII ''~'')
  }
\<close>

rtg_class ascii_digit :: "scalar \<Rightarrow> bool" where
  "ascii_digit c" ::= "point c" in ["0" - "9"]
rtg_end

rtg_class ascii_alpha :: "scalar \<Rightarrow> bool" where
  "ascii_alpha c" ::= "point c" in ["A" - "Z" | "a" - "z"]
rtg_end

rtg_attribute ascii_alnum :: "scalar \<Rightarrow> bool" where \<open>
  ASCIIAlphanumeric(c) ::= ascii_alpha c \<or> ascii_digit c
\<close>

text \<open>The table key is base 128, most significant digit first. Nonzero
  ASCII digits make this encoding unambiguous even across name lengths.\<close>

rtg_attribute name_key :: "source \<Rightarrow> nat" where \<open>
  EntityKey(cs) ::= fold (\<lambda>c n. 128*n + point c) cs 0
\<close>

lemma name_key_snoc [simp]: "name_key (xs @ [c]) = 128 * name_key xs + point c"
  by (simp add: name_key_def)

lemma alnum_digit:
  "ascii_alnum c \<Longrightarrow> 0 < point c \<and> point c < 128"
  by (auto simp: ascii_alnum_def ascii_alpha_def ascii_digit_def)

lemma name_key_injective:
  assumes "list_all ascii_alnum xs" "list_all ascii_alnum ys" "name_key xs = name_key ys"
  shows "xs = ys"
  using assms
proof (induction xs arbitrary: ys rule: rev_induct)
  case Nil
  then show ?case by (cases ys rule: rev_cases) (auto simp: name_key_def dest: alnum_digit)
next
  case (snoc c xs)
  show ?case
  proof (cases ys rule: rev_cases)
    case Nil
    with snoc show ?thesis by (auto simp: name_key_def dest: alnum_digit)
  next
    case (snoc zs d)
    from \<open>list_all ascii_alnum (xs @ [c])\<close> \<open>list_all ascii_alnum ys\<close> snoc
    have bounds: "point c < 128" "point d < 128" by (auto dest: alnum_digit)
    from \<open>name_key (xs @ [c]) = name_key ys\<close> snoc
    have eq: "128 * name_key xs + point c = 128 * name_key zs + point d" by simp
    have "c = d" and "name_key xs = name_key zs"
      using arg_cong[OF eq, of "\<lambda>n. n mod 128"] arg_cong[OF eq, of "\<lambda>n. n div 128"] bounds
      by (simp_all add: point_inject)
    with snoc snoc.IH snoc.prems show ?thesis by simp
  qed
qed

end
