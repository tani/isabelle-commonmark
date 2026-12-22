theory Events
  imports Grammar.Composition Base.Vocabulary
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

fun tag_bytes :: "tag \<Rightarrow> html" where
  "tag_bytes POpen = ascii ''<p>''"
| "tag_bytes PClose = ascii ''</p>''"
| "tag_bytes HeadingOpen = ascii ''<h''"
| "tag_bytes HeadingClose = ascii ''</h''"
| "tag_bytes TagEnd = ascii ''>''"
| "tag_bytes Hr = ascii ''<hr />''"
| "tag_bytes CodeBlockOpen = ascii ''<pre><code''"
| "tag_bytes CodeBlockClose = ascii ''</code></pre>''"
| "tag_bytes ClassOpen = ascii '' class=\"language-''"
| "tag_bytes QuoteOpen = ascii ''<blockquote>''"
| "tag_bytes QuoteClose = ascii ''</blockquote>''"
| "tag_bytes UlOpen = ascii ''<ul>''"
| "tag_bytes UlClose = ascii ''</ul>''"
| "tag_bytes OlOpen = ascii ''<ol>''"
| "tag_bytes OlStart = ascii ''<ol start=\"''"
| "tag_bytes OlClose = ascii ''</ol>''"
| "tag_bytes ItemOpen = ascii ''<li>''"
| "tag_bytes ItemClose = ascii ''</li>''"
| "tag_bytes EmOpen = ascii ''<em>''"
| "tag_bytes EmClose = ascii ''</em>''"
| "tag_bytes StrongOpen = ascii ''<strong>''"
| "tag_bytes StrongClose = ascii ''</strong>''"
| "tag_bytes CodeOpen = ascii ''<code>''"
| "tag_bytes CodeClose = ascii ''</code>''"
| "tag_bytes LinkOpen = ascii ''<a href=\"''"
| "tag_bytes ImageOpen = ascii ''<img src=\"''"
| "tag_bytes AltOpen = ascii ''\" alt=\"''"
| "tag_bytes TitleOpen = ascii '' title=\"''"
| "tag_bytes AttrClose = ascii ''\"''"
| "tag_bytes ImageClose = ascii '' />''"
| "tag_bytes AnchorClose = ascii ''</a>''"
| "tag_bytes BreakTag = ascii ''<br />''"

definition event_text :: "scalar \<Rightarrow> html" where
  "event_text c = (if point c = 38 then ascii ''&amp;''
    else if point c = 60 then ascii ''&lt;''
    else if point c = 62 then ascii ''&gt;''
    else if point c = 34 then ascii ''&quot;'' else [c])"

definition event_safe :: "scalar \<Rightarrow> bool" where
  "event_safe c = (let n = point c in ascii_alnum c \<or> n = 33 \<or>
    (35 \<le> n \<and> n \<le> 37) \<or> (40 \<le> n \<and> n \<le> 47) \<or>
    n = 58 \<or> n = 59 \<or> n = 61 \<or> n = 63 \<or> n = 64 \<or> n = 95 \<or> n = 126)"

definition event_utf8 :: "nat \<Rightarrow> nat list" where
  "event_utf8 n = (if n < 128 then [n]
    else if n < 2048 then [192 + n div 64, 128 + n mod 64]
    else if n < 65536 then [224 + n div 4096, 128 + n div 64 mod 64, 128 + n mod 64]
    else [240 + n div 262144, 128 + n div 4096 mod 64,
      128 + n div 64 mod 64, 128 + n mod 64])"

definition event_hex :: "nat \<Rightarrow> scalar" where
  "event_hex n = scalar_of (if n < 10 then 48 + n else 55 + n)"

definition event_percent :: "nat \<Rightarrow> html" where
  "event_percent n = [scalar_of 37, event_hex (n div 16), event_hex (n mod 16)]"

definition event_url :: "scalar \<Rightarrow> html" where
  "event_url c = (if event_safe c then [c]
    else if point c = 38 then ascii ''&amp;''
    else if point c = 39 then ascii ''&#x27;''
    else concat (map event_percent (event_utf8 (point c))))"

fun event_bytes :: "bool \<Rightarrow> event \<Rightarrow> html" where
  "event_bytes f (Glyph c) = event_text c"
| "event_bytes f (Verbatim c) = [c]"
| "event_bytes f (UrlChar c) = event_url c"
| "event_bytes f FreshLine = (if f then [] else [scalar_of 10])"
| "event_bytes f (Mark t) = tag_bytes t"

definition event_fresh :: "bool \<Rightarrow> event \<Rightarrow> bool" where
  "event_fresh f e = (let b = event_bytes f e in
    if b = [] then f else last b = scalar_of 10)"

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
