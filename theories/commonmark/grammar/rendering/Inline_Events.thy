theory Inline_Events
  imports Output_Events RTG.RTG_Templates
begin

text \<open>Events are written with the output vocabulary of the serializer. Every
  template below generates the primitive recursive function of the same name;
  a \<open>plain\<close> rule replaces the \<open>render\<close> rule in alt-text mode.\<close>

rtg_emission glyph Glyph verbatim Verbatim url UrlChar fresh FreshLine mark Mark char scalar_of

rtg_output title_events t :: "source option \<Rightarrow> event list" where \<open>
  render None ::=
  render Some(w) ::= if empty w then else " title=\"" glyph w "\""
\<close>

rtg_template
  inline_events [plain] :: "bool \<Rightarrow> inline \<Rightarrow> event list" and
  inline_stream [plain] :: "bool \<Rightarrow> inline list \<Rightarrow> event list" where \<open>
inline_events:
  render Text(s) ::= glyph s
  render SoftBreak ::= newline
  plain SoftBreak ::= " "
  render HardBreak ::= "<br />" newline
  plain HardBreak ::= " "
  render CodeSpan(s) ::= "<code>" glyph s "</code>"
  plain CodeSpan(s) ::= glyph s
  render RawInline(s) ::= verbatim s
  plain RawInline(s) ::= glyph s
  render Emphasis(xs) ::= "<em>" render xs "</em>"
  plain Emphasis(xs) ::= render xs
  render Strong(xs) ::= "<strong>" render xs "</strong>"
  plain Strong(xs) ::= render xs
  render Link(t, xs) ::=
    "<a href=\"" url (destination t) "\"" title_events (link_title t) ">" render xs "</a>"
  plain Link(t, xs) ::= render xs
  render Image(t, xs) ::=
    "<img src=\"" url (destination t) "\" alt=\"" plain xs "\"" title_events (link_title t) " />"
  plain Image(t, xs) ::= render xs
inline_stream:
  render Nil ::=
  render Cons(x, xs) ::= render x render xs
\<close>

end
