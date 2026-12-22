theory Block_Events
  imports Inline_Events
begin

text \<open>Block templates share the output vocabulary declared in
  \<open>Inline_Events\<close>. The flag \<open>tight\<close> suppresses paragraph tags inside tight
  list items; a list passes its own flag to its items.\<close>

fun event_digits :: "nat \<Rightarrow> source" where
  "event_digits n = (if n < 10 then [scalar_of (48+n)]
    else event_digits (n div 10) @ [scalar_of (48+n mod 10)])"

definition event_blank :: "scalar \<Rightarrow> bool" where
  "event_blank c = (let n = point c in n = 32 \<or> (9 \<le> n \<and> n \<le> 13))"

rtg_output class_events info :: "source \<Rightarrow> event list" where \<open>
  match until event_blank info
  render Nil ::=
  render w ::= " class=\"language-" glyph w "\""
\<close>

rtg_output list_open_events st :: "nat option \<Rightarrow> event list" where \<open>
  render None ::= "<ul>" newline
  render Some(n) ::=
    if n = 1 then "<ol>" newline
    else "<ol start=\"" verbatim (event_digits n) "\"" ">" newline
\<close>

rtg_output list_close_events st :: "nat option \<Rightarrow> event list" where \<open>
  pick st of None ::= "</ul>" | Some(_) ::= "</ol>" newline
\<close>

rtg_template
  block_events f [tight] :: "('a \<Rightarrow> event list) \<Rightarrow> bool \<Rightarrow> 'a block \<Rightarrow> event list" and
  block_stream f [tight] :: "('a \<Rightarrow> event list) \<Rightarrow> bool \<Rightarrow> 'a block list \<Rightarrow> event list" and
  item_stream f [tight] :: "('a \<Rightarrow> event list) \<Rightarrow> bool \<Rightarrow> 'a block list list \<Rightarrow> event list" where \<open>
block_events:
  render Paragraph(xs) ::= fresh "<p>" f xs "</p>" newline
  tight Paragraph(xs) ::= f xs
  render Heading(n, xs) ::=
    fresh "<h" verbatim (event_digits n) ">" f xs "</h" verbatim (event_digits n) ">" newline
  render ThematicBreak ::= fresh "<hr />" newline
  render CodeBlock(info, body) ::=
    fresh "<pre><code" class_events info ">" glyph body "</code></pre>" newline
  render RawBlock(s) ::= fresh verbatim s fresh
  render BlockQuote(bs) ::=
    fresh "<blockquote>" newline not tight bs fresh "</blockquote>" newline
  render ListBlock(st, tg, its) ::=
    fresh list_open_events st render its under tg fresh list_close_events st
block_stream:
  render Nil ::=
  render Cons(b, bs) ::= render b render bs
item_stream:
  render Nil ::=
  render Cons(bs, its) ::= "<li>" render bs "</li>" newline render its
\<close>

end
