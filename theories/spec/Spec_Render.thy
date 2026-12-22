theory Spec_Render
  imports CommonMark_Base.Vocabulary
begin

section \<open>Declarative HTML rendering of resolved documents\<close>

text \<open>This theory states which HTML output corresponds to a resolved document
  tree.  The conventions are those of the example renderings of the CommonMark 0.31.2
  specification (the reference implementation cmark; section 1.3 of the spec notes that
  the text itself does not prescribe HTML).  Everything is given as relations between a
  tree and the emitted scalars; nothing here depends on any parser or converter.  The
  per-scalar tables are lexical data only.

  Conventions realized by the rules below:
  \<^item> text, code spans, code blocks and attribute values: the four scalars ampersand,
    less-than, greater-than and double quote become named character references;
  \<^item> link and image destinations (sections 6.3, 6.4): every scalar outside the set
    of URL-safe ASCII characters is written as its UTF-8 octets in percent-hex form with
    upper-case digits, while ampersand and apostrophe become character references;
  \<^item> image descriptions (6.4) use the plain string content of their children: text,
    code span and raw inline contents are escaped, soft and hard line breaks become
    one space, and all markup (emphasis, links, nested images) contributes only the
    plain content of its children;
  \<^item> a paragraph that is a direct child of a tight list item (5.3) has no paragraph
    element;
  \<^item> every block starts on a fresh line: a newline is inserted exactly when the
    output so far is non-empty and does not end in a newline, so a loose item reads
    as li, newline, p, while a tight item holding a paragraph reads as li, text,
    closing li.\<close>

subsection \<open>Lexical tables\<close>

definition cmr_lf :: scalar where
  "cmr_lf = scalar_of 10"

text \<open>Escaping of one scalar inside element content or a quoted attribute value.\<close>

definition cmr_html_char :: "scalar \<Rightarrow> source" where
  "cmr_html_char c =
    (if point c = 38 then ascii ''&amp;''
     else if point c = 60 then ascii ''&lt;''
     else if point c = 62 then ascii ''&gt;''
     else if point c = 34 then ascii ''&quot;''
     else [c])"

definition cmr_esc_html :: "source \<Rightarrow> source" where
  "cmr_esc_html xs = concat (map cmr_html_char xs)"

text \<open>UTF-8 octets of a scalar value (RFC 3629).\<close>

definition cmr_utf8 :: "nat \<Rightarrow> nat list" where
  "cmr_utf8 n =
    (if n < 128 then [n]
     else if n < 2048 then [192 + n div 64, 128 + n mod 64]
     else if n < 65536 then
       [224 + n div 4096, 128 + (n div 64) mod 64, 128 + n mod 64]
     else [240 + n div 262144, 128 + (n div 4096) mod 64,
           128 + (n div 64) mod 64, 128 + n mod 64])"

definition cmr_hex_digit :: "nat \<Rightarrow> scalar" where
  "cmr_hex_digit d = scalar_of (if d < 10 then 48 + d else 55 + d)"

definition cmr_pct_byte :: "nat \<Rightarrow> source" where
  "cmr_pct_byte b = [scalar_of 37, cmr_hex_digit (b div 16), cmr_hex_digit (b mod 16)]"

text \<open>Scalars written unchanged in a URL: ASCII alphanumerics and
  @{text "! # $ % ( ) * + , - . / : ; = ? @ _ ~"}.\<close>

definition cmr_href_safe :: "scalar \<Rightarrow> bool" where
  "cmr_href_safe c =
    (ascii_alnum c \<or> point c \<in> {33, 35, 36, 37, 40, 41, 42, 43, 44, 45, 46, 47,
                              58, 59, 61, 63, 64, 95, 126})"

definition cmr_href_char :: "scalar \<Rightarrow> source" where
  "cmr_href_char c =
    (if cmr_href_safe c then [c]
     else if point c = 38 then ascii ''&amp;''
     else if point c = 39 then ascii ''&#x27;''
     else concat (map cmr_pct_byte (cmr_utf8 (point c))))"

definition cmr_esc_href :: "source \<Rightarrow> source" where
  "cmr_esc_href xs = concat (map cmr_href_char xs)"

text \<open>Decimal numerals, used for list start numbers.\<close>

fun cmr_decimal :: "nat \<Rightarrow> source" where
  "cmr_decimal n =
    (if n < 10 then [scalar_of (48 + n)]
     else cmr_decimal (n div 10) @ [scalar_of (48 + n mod 10)])"

subsection \<open>Attributes\<close>

text \<open>Section 6.3 and 6.4: the title of a link or image becomes a title attribute
  when present and non-empty.\<close>

inductive cmr_title :: "source option \<Rightarrow> source \<Rightarrow> bool" where
  title_none: "cmr_title None []"
| title_empty: "cmr_title (Some []) []"
| title_some: \<open>t \<noteq> [] \<Longrightarrow>
    cmr_title (Some t) (ascii '' title="'' @ cmr_esc_html t @ ascii ''"'')\<close>

subsection \<open>Image descriptions\<close>

text \<open>Section 6.4: only the plain string content of the description is used.
  Soft and hard breaks contribute a single space; emphasis, links and images
  (including nested images) contribute the description of their children.\<close>

inductive
  cmr_alt :: "inline \<Rightarrow> source \<Rightarrow> bool" and
  cmr_alts :: "inline list \<Rightarrow> source \<Rightarrow> bool"
where
  alt_text: "cmr_alt (Text s) (cmr_esc_html s)"
| alt_soft: "cmr_alt SoftBreak [scalar_of 32]"
| alt_hard: "cmr_alt HardBreak [scalar_of 32]"
| alt_code: "cmr_alt (CodeSpan s) (cmr_esc_html s)"
| alt_raw: "cmr_alt (RawInline s) (cmr_esc_html s)"
| alt_emph: "cmr_alts xs h \<Longrightarrow> cmr_alt (Emphasis xs) h"
| alt_strong: "cmr_alts xs h \<Longrightarrow> cmr_alt (Strong xs) h"
| alt_link: "cmr_alts xs h \<Longrightarrow> cmr_alt (Link t xs) h"
| alt_image: "cmr_alts xs h \<Longrightarrow> cmr_alt (Image t xs) h"
| alts_nil: "cmr_alts [] []"
| alts_cons: "cmr_alt i h1 \<Longrightarrow> cmr_alts xs h2 \<Longrightarrow> cmr_alts (i # xs) (h1 @ h2)"

subsection \<open>Inline rendering\<close>

text \<open>Sections 6.1 to 6.9.  A code span holds its final content, raw inline HTML is
  copied verbatim, and a break renders as a newline, with a hard break preceded
  by a break element.\<close>

inductive
  cmr_inl :: "inline \<Rightarrow> source \<Rightarrow> bool" and
  cmr_inls :: "inline list \<Rightarrow> source \<Rightarrow> bool"
where
  inl_text: "cmr_inl (Text s) (cmr_esc_html s)"
| inl_soft: "cmr_inl SoftBreak [cmr_lf]"
| inl_hard: "cmr_inl HardBreak (ascii ''<br />'' @ [cmr_lf])"
| inl_code: "cmr_inl (CodeSpan s) (ascii ''<code>'' @ cmr_esc_html s @ ascii ''</code>'')"
| inl_raw: "cmr_inl (RawInline s) s"
| inl_emph: "cmr_inls xs h \<Longrightarrow>
    cmr_inl (Emphasis xs) (ascii ''<em>'' @ h @ ascii ''</em>'')"
| inl_strong: "cmr_inls xs h \<Longrightarrow>
    cmr_inl (Strong xs) (ascii ''<strong>'' @ h @ ascii ''</strong>'')"
| inl_link: \<open>cmr_inls xs h \<Longrightarrow> cmr_title (link_title t) ti \<Longrightarrow>
    cmr_inl (Link t xs)
      (ascii ''<a href="'' @ cmr_esc_href (destination t) @ ascii ''"'' @ ti @
       ascii ''>'' @ h @ ascii ''</a>'')\<close>
| inl_image: \<open>cmr_alts xs a \<Longrightarrow> cmr_title (link_title t) ti \<Longrightarrow>
    cmr_inl (Image t xs)
      (ascii ''<img src="'' @ cmr_esc_href (destination t) @ ascii ''" alt="'' @ a @
       ascii ''"'' @ ti @ ascii '' />'')\<close>
| inls_nil: "cmr_inls [] []"
| inls_cons: "cmr_inl i h1 \<Longrightarrow> cmr_inls xs h2 \<Longrightarrow> cmr_inls (i # xs) (h1 @ h2)"

subsection \<open>Block structure helpers\<close>

text \<open>Fresh-line discipline.  @{text "cmr_cr ls"} is the newline that opens a block
  when the output so far does not end in one; the flag @{text ls} tells that it does
  end in one (or is still empty).  @{text "cmr_ends_nl ls s"} gives the flag after
  appending @{text s}.\<close>

definition cmr_cr :: "bool \<Rightarrow> source" where
  "cmr_cr ls = (if ls then [] else [cmr_lf])"

definition cmr_ends_nl :: "bool \<Rightarrow> source \<Rightarrow> bool" where
  "cmr_ends_nl ls s = (if s = [] then ls else last s = cmr_lf)"

text \<open>Section 4.5: the language class of a fenced code block is the first word of
  its (decoded, trimmed) info string, ending at the first space, tab or line
  ending character; an empty first word yields no class.\<close>

definition cmr_space :: "scalar \<Rightarrow> bool" where
  "cmr_space c = (point c \<in> {9, 10, 11, 12, 13, 32})"

inductive cmr_code_class :: "source \<Rightarrow> source \<Rightarrow> bool" where
  class_none: "takeWhile (\<lambda>c. \<not> cmr_space c) info = [] \<Longrightarrow> cmr_code_class info []"
| class_some: \<open>w = takeWhile (\<lambda>c. \<not> cmr_space c) info \<Longrightarrow> w \<noteq> [] \<Longrightarrow>
    cmr_code_class info (ascii '' class="language-'' @ cmr_esc_html w @ ascii ''"'')\<close>

text \<open>Section 5.3: opening and closing tags of a list.  A bullet list is an
  unordered list; an ordered list shows its start number unless it is 1.\<close>

inductive cmr_list_tags :: "nat option \<Rightarrow> source \<Rightarrow> source \<Rightarrow> bool" where
  tags_bullet: "cmr_list_tags None (ascii ''<ul>'' @ [cmr_lf]) (ascii ''</ul>'' @ [cmr_lf])"
| tags_one: "cmr_list_tags (Some 1) (ascii ''<ol>'' @ [cmr_lf]) (ascii ''</ol>'' @ [cmr_lf])"
| tags_start: \<open>n \<noteq> 1 \<Longrightarrow>
    cmr_list_tags (Some n)
      (ascii ''<ol start="'' @ cmr_decimal n @ ascii ''">'' @ [cmr_lf])
      (ascii ''</ol>'' @ [cmr_lf])\<close>

subsection \<open>Block rendering\<close>

text \<open>@{text "cmr_bl t ls b h"}: block @{text b} renders as @{text h} when the
  output before it ends in a newline iff @{text ls}.  The flag @{text t} holds
  for a direct child of an item of a tight list (5.3), where a paragraph is
  rendered without its element.  @{text cmr_bls} renders a sequence of
  blocks and threads @{text ls}; @{text cmr_items} renders the items of a list,
  each item opening on a fresh line (the output before it always ends in a newline),
  and its first child starting after the opening tag.\<close>

inductive
  cmr_bl :: "bool \<Rightarrow> bool \<Rightarrow> inline list block \<Rightarrow> source \<Rightarrow> bool" and
  cmr_bls :: "bool \<Rightarrow> bool \<Rightarrow> inline list block list \<Rightarrow> source \<Rightarrow> bool" and
  cmr_items :: "bool \<Rightarrow> inline list block list list \<Rightarrow> source \<Rightarrow> bool"
where
  bl_para_tight: "cmr_inls xs h \<Longrightarrow> cmr_bl True ls (Paragraph xs) h"
| bl_para: "cmr_inls xs h \<Longrightarrow>
    cmr_bl False ls (Paragraph xs)
      (cmr_cr ls @ ascii ''<p>'' @ h @ ascii ''</p>'' @ [cmr_lf])"
| bl_heading: "1 \<le> n \<Longrightarrow> n \<le> 6 \<Longrightarrow> cmr_inls xs h \<Longrightarrow>
    cmr_bl t ls (Heading n xs)
      (cmr_cr ls @ ascii ''<h'' @ cmr_decimal n @ ascii ''>'' @ h @
       ascii ''</h'' @ cmr_decimal n @ ascii ''>'' @ [cmr_lf])"
| bl_break: "cmr_bl t ls ThematicBreak (cmr_cr ls @ ascii ''<hr />'' @ [cmr_lf])"
| bl_code: "cmr_code_class info c \<Longrightarrow>
    cmr_bl t ls (CodeBlock info body)
      (cmr_cr ls @ ascii ''<pre><code'' @ c @ ascii ''>'' @ cmr_esc_html body @
       ascii ''</code></pre>'' @ [cmr_lf])"
| bl_raw: "cmr_bl t ls (RawBlock s) (cmr_cr ls @ s @ cmr_cr (cmr_ends_nl True s))"
| bl_quote: "cmr_bls False True bs h \<Longrightarrow>
    cmr_bl t ls (BlockQuote bs)
      (cmr_cr ls @ ascii ''<blockquote>'' @ [cmr_lf] @ h @ cmr_cr (cmr_ends_nl True h) @
       ascii ''</blockquote>'' @ [cmr_lf])"
| bl_list: "cmr_list_tags st op cl \<Longrightarrow> cmr_items tight its h \<Longrightarrow>
    cmr_bl t ls (ListBlock st tight its)
      (cmr_cr ls @ op @ h @ cmr_cr (cmr_ends_nl True h) @ cl)"
| bls_nil: "cmr_bls t ls [] []"
| bls_cons: "cmr_bl t ls b h1 \<Longrightarrow> cmr_bls t (cmr_ends_nl ls h1) bs h2 \<Longrightarrow>
    cmr_bls t ls (b # bs) (h1 @ h2)"
| items_nil: "cmr_items tight [] []"
| items_cons: "cmr_bls tight False bs h1 \<Longrightarrow> cmr_items tight its h2 \<Longrightarrow>
    cmr_items tight (bs # its)
      (ascii ''<li>'' @ h1 @ ascii ''</li>'' @ [cmr_lf] @ h2)"

subsection \<open>Documents\<close>

text \<open>A document is a sequence of top-level blocks (sections 3 and 4) rendered
  from an empty output.  A paragraph at the top level is never tight; the empty
  document renders as the empty output.\<close>

definition spec_render :: "document \<Rightarrow> html \<Rightarrow> bool" where
  "spec_render d h = cmr_bls False True d h"

lemma spec_render_empty [simp]: "spec_render [] h \<longleftrightarrow> h = []"
  by (auto simp: spec_render_def intro: bls_nil elim: cmr_bls.cases)

end
