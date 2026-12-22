theory Convert_Render
  imports CommonMark_Base.Vocabulary
begin

section \<open>Serializer for resolved documents\<close>

text \<open>The serializer writes HTML into a reversed accumulator: the newest scalar is at the
  head.  Appending a string costs its length, and the accumulator answers both
  questions the layout rules ask (is the output so far empty or does it end in a
  newline?) by inspecting its head.  The block traversal never builds an intermediate
  HTML list.  Images traverse their description in a separate text-only mode that
  writes into the very same accumulator.\<close>

subsection \<open>Accumulator primitives\<close>

definition cvr_nl :: scalar where
  "cvr_nl = scalar_of 10"

definition cvr_put :: "source \<Rightarrow> html \<Rightarrow> html" where
  "cvr_put s acc = rev s @ acc"

definition cvr_lit :: "string \<Rightarrow> html \<Rightarrow> html" where
  "cvr_lit s = cvr_put (ascii s)"

text \<open>Fresh line: the output is empty or its last scalar is a newline.\<close>

definition cvr_fresh :: "html \<Rightarrow> bool" where
  "cvr_fresh acc = (case acc of [] \<Rightarrow> True | c # _ \<Rightarrow> c = cvr_nl)"

definition cvr_line :: "html \<Rightarrow> html" where
  "cvr_line acc = (if cvr_fresh acc then acc else cvr_nl # acc)"

definition cvr_eol :: "html \<Rightarrow> html" where
  "cvr_eol acc = cvr_nl # acc"

subsection \<open>Escaping\<close>

text \<open>Element content and attribute values: ampersand, less-than, greater-than and
  the double quote are replaced.\<close>

definition cvr_text_char :: "scalar \<Rightarrow> html \<Rightarrow> html" where
  "cvr_text_char c acc =
    (let n = point c in
     if n = 38 then cvr_lit ''&amp;'' acc
     else if n = 60 then cvr_lit ''&lt;'' acc
     else if n = 62 then cvr_lit ''&gt;'' acc
     else if n = 34 then cvr_lit ''&quot;'' acc
     else c # acc)"

definition cvr_text :: "source \<Rightarrow> html \<Rightarrow> html" where
  "cvr_text s acc = foldl (\<lambda>a c. cvr_text_char c a) acc s"

text \<open>URLs: the UTF-8 octets of every scalar outside the safe set are percent-encoded
  with upper-case hexadecimal digits.\<close>

definition cvr_octets :: "nat \<Rightarrow> nat list" where
  "cvr_octets n =
    (if n < 128 then [n]
     else if n < 2048 then [192 + n div 64, 128 + n mod 64]
     else if n < 65536 then [224 + n div 4096, 128 + n div 64 mod 64, 128 + n mod 64]
     else [240 + n div 262144, 128 + n div 4096 mod 64, 128 + n div 64 mod 64,
           128 + n mod 64])"

definition cvr_hex :: "nat \<Rightarrow> scalar" where
  "cvr_hex d = (if d < 10 then scalar_of (48 + d) else scalar_of (55 + d))"

definition cvr_percent :: "html \<Rightarrow> nat \<Rightarrow> html" where
  "cvr_percent acc b = cvr_hex (b mod 16) # cvr_hex (b div 16) # scalar_of 37 # acc"

definition cvr_url_safe :: "scalar \<Rightarrow> bool" where
  "cvr_url_safe c =
    (let n = point c in
     ascii_alnum c \<or> n = 33 \<or> (35 \<le> n \<and> n \<le> 37) \<or> (40 \<le> n \<and> n \<le> 47) \<or>
     n = 58 \<or> n = 59 \<or> n = 61 \<or> n = 63 \<or> n = 64 \<or> n = 95 \<or> n = 126)"

definition cvr_url_char :: "scalar \<Rightarrow> html \<Rightarrow> html" where
  "cvr_url_char c acc =
    (if cvr_url_safe c then c # acc
     else if point c = 38 then cvr_lit ''&amp;'' acc
     else if point c = 39 then cvr_lit ''&#x27;'' acc
     else foldl cvr_percent acc (cvr_octets (point c)))"

definition cvr_url :: "source \<Rightarrow> html \<Rightarrow> html" where
  "cvr_url s acc = foldl (\<lambda>a c. cvr_url_char c a) acc s"

text \<open>Decimal numerals: digits are accumulated from the least significant end.\<close>

fun cvr_digits :: "nat \<Rightarrow> source \<Rightarrow> source" where
  "cvr_digits n ds =
    (if n < 10 then scalar_of (48 + n) # ds
     else cvr_digits (n div 10) (scalar_of (48 + n mod 10) # ds))"

definition cvr_dec :: "nat \<Rightarrow> html \<Rightarrow> html" where
  "cvr_dec n acc = cvr_put (cvr_digits n []) acc"

subsection \<open>Inline content\<close>

definition cvr_title :: "source option \<Rightarrow> html \<Rightarrow> html" where
  "cvr_title t acc =
    (case t of
       None \<Rightarrow> acc
     | Some [] \<Rightarrow> acc
     | Some w \<Rightarrow> cvr_lit ''\"'' (cvr_text w (cvr_lit '' title=\"'' acc)))"

text \<open>The flag chooses the text-only mode used inside an image description: scalars of
  text, code spans and raw inlines are escaped, breaks become one space, and every
  element, including a nested link or image, contributes only the content of its
  children.\<close>

primrec
  cvr_inline :: "bool \<Rightarrow> inline \<Rightarrow> html \<Rightarrow> html" and
  cvr_inlines :: "bool \<Rightarrow> inline list \<Rightarrow> html \<Rightarrow> html"
where
  "cvr_inline plain (Text s) acc = cvr_text s acc"
| "cvr_inline plain SoftBreak acc = (if plain then scalar_of 32 # acc else cvr_eol acc)"
| "cvr_inline plain HardBreak acc =
    (if plain then scalar_of 32 # acc else cvr_eol (cvr_lit ''<br />'' acc))"
| "cvr_inline plain (CodeSpan s) acc =
    (if plain then cvr_text s acc
     else cvr_lit ''</code>'' (cvr_text s (cvr_lit ''<code>'' acc)))"
| "cvr_inline plain (RawInline s) acc = (if plain then cvr_text s acc else cvr_put s acc)"
| "cvr_inline plain (Emphasis xs) acc =
    (if plain then cvr_inlines plain xs acc
     else cvr_lit ''</em>'' (cvr_inlines plain xs (cvr_lit ''<em>'' acc)))"
| "cvr_inline plain (Strong xs) acc =
    (if plain then cvr_inlines plain xs acc
     else cvr_lit ''</strong>'' (cvr_inlines plain xs (cvr_lit ''<strong>'' acc)))"
| "cvr_inline plain (Link t xs) acc =
    (if plain then cvr_inlines plain xs acc
     else cvr_lit ''</a>''
       (cvr_inlines plain xs
         (cvr_lit ''>'' (cvr_title (link_title t)
           (cvr_lit ''\"'' (cvr_url (destination t) (cvr_lit ''<a href=\"'' acc)))))))"
| "cvr_inline plain (Image t xs) acc =
    (if plain then cvr_inlines plain xs acc
     else cvr_lit '' />''
       (cvr_title (link_title t)
         (cvr_lit ''\"'' (cvr_inlines True xs
           (cvr_lit ''\" alt=\"'' (cvr_url (destination t) (cvr_lit ''<img src=\"'' acc)))))))"
| "cvr_inlines plain [] acc = acc"
| "cvr_inlines plain (x # xs) acc = cvr_inlines plain xs (cvr_inline plain x acc)"

subsection \<open>Blocks\<close>

text \<open>The language class of a code block is its info string up to the first
  white space scalar.\<close>

definition cvr_blank :: "scalar \<Rightarrow> bool" where
  "cvr_blank c = (let n = point c in n = 32 \<or> (9 \<le> n \<and> n \<le> 13))"

definition cvr_class :: "source \<Rightarrow> html \<Rightarrow> html" where
  "cvr_class info acc =
    (case takeWhile (\<lambda>c. \<not> cvr_blank c) info of
       [] \<Rightarrow> acc
     | w \<Rightarrow> cvr_lit ''\"'' (cvr_text w (cvr_lit '' class=\"language-'' acc)))"

definition cvr_list_open :: "nat option \<Rightarrow> html \<Rightarrow> html" where
  "cvr_list_open st acc =
    (case st of
       None \<Rightarrow> cvr_eol (cvr_lit ''<ul>'' acc)
     | Some n \<Rightarrow>
         if n = 1 then cvr_eol (cvr_lit ''<ol>'' acc)
         else cvr_eol (cvr_lit ''\">'' (cvr_dec n (cvr_lit ''<ol start=\"'' acc))))"

definition cvr_list_close :: "nat option \<Rightarrow> html \<Rightarrow> html" where
  "cvr_list_close st acc =
    cvr_eol (case st of None \<Rightarrow> cvr_lit ''</ul>'' acc | Some _ \<Rightarrow> cvr_lit ''</ol>'' acc)"

text \<open>@{text "cvr_block tight b acc"}: a paragraph that is a direct child of a tight
  list item is written without its element; every other block starts on a fresh line.\<close>

primrec
  cvr_block :: "bool \<Rightarrow> inline list block \<Rightarrow> html \<Rightarrow> html" and
  cvr_blocks :: "bool \<Rightarrow> inline list block list \<Rightarrow> html \<Rightarrow> html" and
  cvr_items :: "bool \<Rightarrow> inline list block list list \<Rightarrow> html \<Rightarrow> html"
where
  "cvr_block tight (Paragraph xs) acc =
    (if tight then cvr_inlines False xs acc
     else cvr_eol (cvr_lit ''</p>'' (cvr_inlines False xs (cvr_lit ''<p>'' (cvr_line acc)))))"
| "cvr_block tight (Heading n xs) acc =
    cvr_eol (cvr_lit ''>'' (cvr_dec n (cvr_lit ''</h''
      (cvr_inlines False xs (cvr_lit ''>'' (cvr_dec n (cvr_lit ''<h'' (cvr_line acc))))))))"
| "cvr_block tight ThematicBreak acc = cvr_eol (cvr_lit ''<hr />'' (cvr_line acc))"
| "cvr_block tight (CodeBlock info body) acc =
    cvr_eol (cvr_lit ''</code></pre>''
      (cvr_text body (cvr_lit ''>'' (cvr_class info (cvr_lit ''<pre><code'' (cvr_line acc))))))"
| "cvr_block tight (RawBlock s) acc = cvr_line (cvr_put s (cvr_line acc))"
| "cvr_block tight (BlockQuote bs) acc =
    cvr_eol (cvr_lit ''</blockquote>''
      (cvr_line (cvr_blocks False bs (cvr_eol (cvr_lit ''<blockquote>'' (cvr_line acc))))))"
| "cvr_block tight (ListBlock st tg its) acc =
    cvr_list_close st (cvr_line (cvr_items tg its (cvr_list_open st (cvr_line acc))))"
| "cvr_blocks tight [] acc = acc"
| "cvr_blocks tight (b # bs) acc = cvr_blocks tight bs (cvr_block tight b acc)"
| "cvr_items tight [] acc = acc"
| "cvr_items tight (bs # its) acc =
    cvr_items tight its (cvr_eol (cvr_lit ''</li>'' (cvr_blocks tight bs (cvr_lit ''<li>'' acc))))"

subsection \<open>Documents\<close>

definition emit_doc :: "document \<Rightarrow> html" where
  "emit_doc d = rev (cvr_blocks False d [])"

subsection \<open>Heading levels\<close>

text \<open>The serializer writes whatever level a heading carries; the specification
  admits only levels 1 to 6.  Both block recognition and the inline stage preserve
  levels read from a line, which are the only headings generated.\<close>

primrec
  cvr_ok_block :: "'a block \<Rightarrow> bool" and
  cvr_ok_blocks :: "'a block list \<Rightarrow> bool" and
  cvr_ok_items :: "'a block list list \<Rightarrow> bool"
where
  "cvr_ok_block (Paragraph x) = True"
| "cvr_ok_block (Heading n x) = (1 \<le> n \<and> n \<le> 6)"
| "cvr_ok_block ThematicBreak = True"
| "cvr_ok_block (CodeBlock i b) = True"
| "cvr_ok_block (RawBlock s) = True"
| "cvr_ok_block (BlockQuote bs) = cvr_ok_blocks bs"
| "cvr_ok_block (ListBlock st tg its) = cvr_ok_items its"
| "cvr_ok_blocks [] = True"
| "cvr_ok_blocks (b # bs) = (cvr_ok_block b \<and> cvr_ok_blocks bs)"
| "cvr_ok_items [] = True"
| "cvr_ok_items (bs # its) = (cvr_ok_blocks bs \<and> cvr_ok_items its)"

end
