theory Output_Events
  imports Scalar_Derivations RTG.RTG_Syntax
begin

datatype tag = POpen | PClose | HeadingOpen | HeadingClose | TagEnd | Hr
  | CodeBlockOpen | CodeBlockClose | ClassOpen | QuoteOpen | QuoteClose
  | UlOpen | UlClose | OlOpen | OlStart | OlClose | ItemOpen | ItemClose
  | EmOpen | EmClose | StrongOpen | StrongClose | CodeOpen | CodeClose
  | LinkOpen | ImageOpen | AltOpen | TitleOpen | AttrClose | ImageClose
  | AnchorClose | BreakTag

instance tag :: finite
proof
  have "(UNIV :: tag set) = set [POpen, PClose, HeadingOpen, HeadingClose, TagEnd, Hr,
    CodeBlockOpen, CodeBlockClose, ClassOpen, QuoteOpen, QuoteClose, UlOpen, UlClose,
    OlOpen, OlStart, OlClose, ItemOpen, ItemClose, EmOpen, EmClose, StrongOpen,
    StrongClose, CodeOpen, CodeClose, LinkOpen, ImageOpen, AltOpen, TitleOpen,
    AttrClose, ImageClose, AnchorClose, BreakTag]"
    by (auto; case_tac x; auto)
  then show "finite (UNIV :: tag set)" by (metis finite_set)
qed

datatype event = Glyph scalar | Verbatim scalar | UrlChar scalar | FreshLine | Mark tag

instance event :: finite
proof
  have "(UNIV :: event set) = Glyph ` UNIV \<union> Verbatim ` UNIV \<union>
      UrlChar ` UNIV \<union> {FreshLine} \<union> Mark ` UNIV"
    by (auto; case_tac x; auto)
  then show "finite (UNIV :: event set)" by (metis finite_Un finite_insert finite_imageI finite_UNIV finite.emptyI)
qed

rtg_literals tag_bytes :: "tag \<Rightarrow> html" via "ascii" where
  POpen            ::= "<p>"
| PClose           ::= "</p>"
| HeadingOpen      ::= "<h"
| HeadingClose     ::= "</h"
| TagEnd           ::= ">"
| Hr               ::= "<hr />"
| CodeBlockOpen    ::= "<pre><code"
| CodeBlockClose   ::= "</code></pre>"
| ClassOpen        ::= " class=\"language-"
| QuoteOpen        ::= "<blockquote>"
| QuoteClose       ::= "</blockquote>"
| UlOpen           ::= "<ul>"
| UlClose          ::= "</ul>"
| OlOpen           ::= "<ol>"
| OlStart          ::= "<ol start=\""
| OlClose          ::= "</ol>"
| ItemOpen         ::= "<li>"
| ItemClose        ::= "</li>"
| EmOpen           ::= "<em>"
| EmClose          ::= "</em>"
| StrongOpen       ::= "<strong>"
| StrongClose      ::= "</strong>"
| CodeOpen         ::= "<code>"
| CodeClose        ::= "</code>"
| LinkOpen         ::= "<a href=\""
| ImageOpen        ::= "<img src=\""
| AltOpen          ::= "\" alt=\""
| TitleOpen        ::= " title=\""
| AttrClose        ::= "\""
| ImageClose       ::= " />"
| AnchorClose      ::= "</a>"
| BreakTag         ::= "<br />"
rtg_end

rtg_render event_text :: "scalar \<Rightarrow> html" where
  "event_text c" ::=
    "ascii ''&amp;''" when "point c = (ASCII ''&'')" |
    "ascii ''&lt;''" when "point c = (ASCII ''<'')" |
    "ascii ''&gt;''" when "point c = (ASCII ''>'')" |
    "ascii ''&quot;''" when "point c = 34" |
    "[c]" otherwise
rtg_end

rtg_predicate event_safe :: "scalar \<Rightarrow> bool" where
  "event_safe c" ::=
    "let n = point c in ascii_alnum c \<or> n = 33 \<or>
       (35 \<le> n \<and> n \<le> 37) \<or> (40 \<le> n \<and> n \<le> 47) \<or>
       n = 58 \<or> n = 59 \<or> n = 61 \<or> n = 63 \<or> n = 64 \<or> n = 95 \<or> n = 126"
rtg_end

rtg_render event_utf8 :: "nat \<Rightarrow> nat list" where
  "event_utf8 n" ::=
    "[n]" when "n < 128" |
    "[192 + n div 64, 128 + n mod 64]" when "n < 2048" |
    "[224 + n div 4096, 128 + n div 64 mod 64, 128 + n mod 64]" when "n < 65536" |
    "[240 + n div 262144, 128 + n div 4096 mod 64,
      128 + n div 64 mod 64, 128 + n mod 64]" otherwise
rtg_end

rtg_render event_hex :: "nat \<Rightarrow> scalar" where
  "event_hex n" ::= "scalar_of (if n < 10 then 48 + n else 55 + n)"
rtg_end

rtg_render event_percent :: "nat \<Rightarrow> html" where
  "event_percent n" ::= "[scalar_of (ASCII ''%''), event_hex (n div 16), event_hex (n mod 16)]"
rtg_end

rtg_render event_url :: "scalar \<Rightarrow> html" where
  "event_url c" ::=
    "[c]" when "event_safe c" |
    "ascii ''&amp;''" when "point c = (ASCII ''&'')" |
    "ascii ''&#x27;''" when "point c = 39" |
    "concat (map event_percent (event_utf8 (point c)))" otherwise
rtg_end

fun event_bytes :: "bool \<Rightarrow> event \<Rightarrow> html" where
  "event_bytes f (Glyph c) = event_text c"
| "event_bytes f (Verbatim c) = [c]"
| "event_bytes f (UrlChar c) = event_url c"
| "event_bytes f FreshLine = (if f then [] else [scalar_of 10])"
| "event_bytes f (Mark t) = tag_bytes t"

rtg_predicate event_fresh :: "bool \<Rightarrow> event \<Rightarrow> bool" where
  "event_fresh f e" ::=
    "let b = event_bytes f e in if b = [] then f else last b = scalar_of 10"
rtg_end

fun walk :: "bool \<Rightarrow> event list \<Rightarrow> html" where
  "walk f [] = []"
| "walk f (e # es) = event_bytes f e @ walk (event_fresh f e) es"

fun walk_end :: "bool \<Rightarrow> event list \<Rightarrow> bool" where
  "walk_end f [] = f"
| "walk_end f (e # es) = walk_end (event_fresh f e) es"

lemma walk_append: "walk f (xs @ ys) = walk f xs @ walk (walk_end f xs) ys"
  by (induction xs arbitrary: f) auto

lemma walk_end_append: "walk_end f (xs @ ys) = walk_end (walk_end f xs) ys"
  by (induction xs arbitrary: f) auto

end
