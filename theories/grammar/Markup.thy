theory Markup
imports Scalars
begin

text \<open>Recognize raw HTML and autolinks with ordered lexical patterns. A successful match
  returns the suffix needed by the surrounding block or inline rule.\<close>

section \<open>Parsing expressions for raw HTML and autolinks\<close>

text \<open>Name the character classes available to lexical tests.\<close>
datatype alphabet = Alpha | AlNum | HSpace | Except glyphs | Among glyphs

text \<open>Interpret a character class on a single input code point.\<close>
fun accepts :: "alphabet \<Rightarrow> nat \<Rightarrow> bool" where
 "accepts Alpha c = letter c"
| "accepts AlNum c = alnum c"
| "accepts HSpace c = horizontal c"
| "accepts (Except xs) c = (\<not> has xs c)"
| "accepts (Among xs) c = has xs c"

text \<open>Represent lexical expressions as data for the prefix matcher.\<close>
datatype pattern = Lit glyphs | Test alphabet | ThenP pattern pattern (infixr "\<diamond>" 65)
  | EitherP pattern pattern (infixr "\<oplus>\<^sub>l" 60) | StarP pattern | Through glyphs

text \<open>Allow an empty match when the first alternative fails.\<close>
abbreviation optP where "optP p \<equiv> p \<oplus>\<^sub>l Lit []"

text \<open>Require a first match before greedy repetition.\<close>
abbreviation plusP where "plusP p \<equiv> p \<diamond> StarP p"

text \<open>Match a literal character in tag and attribute patterns without constructing a
  string at run time.\<close>
abbreviation charP where "charP c \<equiv> Lit [c]"

text \<open>Turn a fixed string into a lexical pattern.\<close>
abbreviation token where "token s \<equiv> Lit (ascii s)"

text \<open>Test membership in a fixed set of literal characters.\<close>
abbreviation anyOf where "anyOf s \<equiv> Test (Among (ascii s))"

text \<open>Consume through a terminator so the surrounding rule can resume on the suffix.\<close>
primrec through :: "glyphs \<Rightarrow> glyphs \<Rightarrow> glyphs option" where
 "through [] stop = None"
| "through (c#cs) stop = (if begins stop (c#cs) then Some (drop (length stop) (c#cs))
   else through cs stop)"

text \<open>Iterate a lexical match with bounded fuel to implement repetition.\<close>
primrec repeatP :: "nat \<Rightarrow> (glyphs \<Rightarrow> glyphs option) \<Rightarrow> glyphs \<Rightarrow> glyphs" where
 "repeatP 0 f xs = xs"
| "repeatP (Suc n) f xs = (case f xs of None \<Rightarrow> xs | Some ys \<Rightarrow> repeatP n f ys)"

text \<open>Interpret a pattern as a recognizer returning the unused suffix on success.\<close>
primrec readP :: "pattern \<Rightarrow> glyphs \<Rightarrow> glyphs option" where
 "readP (Lit p) xs = (if begins p xs then Some (drop (length p) xs) else None)"
| "readP (Test a) xs = (case xs of [] \<Rightarrow> None | c#cs \<Rightarrow> if accepts a c then Some cs else None)"
| "readP (p \<diamond> q) xs = Option.bind (readP p xs) (readP q)"
| "readP (p \<oplus>\<^sub>l q) xs = (readP p xs \<oplus>\<^sub>p readP q xs)"
| "readP (StarP p) xs = Some (repeatP (length xs) (readP p) xs)"
| "readP (Through stop) xs = through xs stop"

subsection \<open>Lexical productions\<close>

text \<open>Postfix repetition binds more tightly than concatenation, which
  in turn binds more tightly than left-biased choice. The three operators
  expand to the existing bounded pattern interpreter.\<close>

text \<open>Introduce notation for greedy repetition. Use it in the tag and attribute patterns
  below.\<close>
notation StarP ("_\<^sup>*" [81] 80)

text \<open>Introduce notation for one or more matches. Use it in the tag and attribute
  patterns below.\<close>
notation plusP ("_\<^sup>+" [81] 80)

text \<open>Introduce notation for an optional match. Use it in the tag and attribute patterns
  below.\<close>
notation optP ("_\<^sup>?" [81] 80)

text \<open>Match horizontal spacing inside HTML syntax.\<close>
cm_rule hspaces where
  "hspaces \<longmapsto>\<^sub>r (Test HSpace)\<^sup>*"

text \<open>Allow optional spacing around tag components.\<close>
cm_rule gapP where
  "gapP \<longmapsto>\<^sub>r hspaces \<diamond> (charP lf \<diamond> hspaces)\<^sup>?"

text \<open>Require separation before an attribute name.\<close>
cm_rule gap1 where
  "gap1 \<longmapsto>\<^sub>r ((Test HSpace)\<^sup>+ \<diamond> (charP lf \<diamond> hspaces)\<^sup>?
             \<oplus>\<^sub>l charP lf \<diamond> hspaces)"

text \<open>Recognize an alphabetic tag name followed by letters, digits or hyphens.\<close>
cm_rule tagName where
  "tagName \<longmapsto>\<^sub>r Test Alpha \<diamond> (Test AlNum \<oplus>\<^sub>l charP glyph ''-'')\<^sup>*"

text \<open>Check the initial and subsequent character classes of an attribute name.\<close>
cm_rule attrName where
  "attrName \<longmapsto>\<^sub>r (Test Alpha \<oplus>\<^sub>l anyOf ''_:'') \<diamond> (Test AlNum \<oplus>\<^sub>l anyOf ''_.:-'')\<^sup>*"

text \<open>Match an attribute value enclosed by the chosen quote character.\<close>
cm_rule quotedP where
  "quotedP q \<longmapsto>\<^sub>r charP q \<diamond> (Test (Except [q]))\<^sup>* \<diamond> charP q"

text \<open>Select a quoted or unquoted attribute value.\<close>
cm_rule attrValue where
  "attrValue \<longmapsto>\<^sub>r
     (quotedP squote \<oplus>\<^sub>l quotedP dquote
      \<oplus>\<^sub>l (Test (Except [sp, tab, lf, dquote, squote, glyph ''='', glyph ''<'', glyph ''>'', tick]))\<^sup>+)"

text \<open>Parse a separated attribute with an optional assignment.\<close>
cm_rule attributeP where
  "attributeP \<longmapsto>\<^sub>r gap1 \<diamond> attrName \<diamond> (gapP \<diamond> charP glyph ''='' \<diamond> gapP \<diamond> attrValue)\<^sup>?"

text \<open>Recognize an opening tag with attributes and an optional closing slash.\<close>
cm_rule openTag where
  "openTag \<longmapsto>\<^sub>r charP glyph ''<'' \<diamond> tagName \<diamond> attributeP\<^sup>* \<diamond> gapP
               \<diamond> (charP glyph ''/'')\<^sup>? \<diamond> charP glyph ''>''"

text \<open>Recognize an end tag and its permitted trailing space.\<close>
cm_rule closeTag where
  "closeTag \<longmapsto>\<^sub>r token ''</'' \<diamond> tagName \<diamond> gapP \<diamond> charP glyph ''>''"

text \<open>Combine the supported inline HTML forms in a single lexical choice.\<close>
cm_rule htmlP where
  "htmlP \<longmapsto>\<^sub>r (openTag \<oplus>\<^sub>l closeTag
    \<oplus>\<^sub>l token ''<!--'' \<diamond> (charP glyph ''>'' \<oplus>\<^sub>l token ''->'' \<oplus>\<^sub>l Through (ascii ''-->''))
    \<oplus>\<^sub>l token ''<?'' \<diamond> Through (ascii ''?>'')
    \<oplus>\<^sub>l token ''<!'' \<diamond> Test Alpha \<diamond> Through codes ''>''
    \<oplus>\<^sub>l token ''<![CDATA['' \<diamond> Through (ascii '']]>''))"

text \<open>End the local shorthand for greedy repetition so later theories can reuse the
  superscript without a lexical interpretation.\<close>
no_notation StarP ("_\<^sup>*" [81] 80)

text \<open>End the local shorthand for one or more matches so later theories can reuse the
  superscript without a lexical interpretation.\<close>
no_notation plusP ("_\<^sup>+" [81] 80)

text \<open>End the local shorthand for an optional match so later theories can reuse the
  superscript without a lexical interpretation.\<close>
no_notation optP ("_\<^sup>?" [81] 80)

subsection \<open>Autolinks\<close>

text \<open>Check the scheme prefix of a URI autolink.\<close>
cm_rule scheme :: "glyphs \<Rightarrow> bool" where
  "scheme xs \<longmapsto>\<^sub>r (let s = takeWhile (\<lambda>c. alnum c \<or> has codes ''+.-'' c) xs in
    letter (at0 xs) \<and> 2 \<le> length s \<and> length s \<le> 32 \<and> at0 (drop (length s) xs) = glyph '':'')"

text \<open>Validate one component of an email domain.\<close>
cm_rule dnsLabel :: "glyphs \<Rightarrow> bool" where
  "dnsLabel ds \<longmapsto>\<^sub>r (alnum (at0 ds) \<and> length ds \<le> 63 \<and> last ds \<noteq> glyph ''-'' \<and> list_all (\<lambda>c. alnum c \<or> c = glyph ''-'') ds)"

text \<open>Split a character sequence at a delimiter for componentwise validation.\<close>
primrec splitGlyphs :: "glyphs \<Rightarrow> nat \<Rightarrow> glyphs \<Rightarrow> glyphs list \<Rightarrow> glyphs list" where
 "splitGlyphs [] sep xs acc = rev (rev xs # acc)"
| "splitGlyphs (c#cs) sep xs acc = (if c=sep then splitGlyphs cs sep [] (rev xs # acc)
    else splitGlyphs cs sep (c#xs) acc)"

text \<open>Check the local part and domain of an email autolink.\<close>
cm_rule email :: "glyphs \<Rightarrow> bool" where
  "email xs \<longmapsto>\<^sub>r (let user = takeWhile (\<lambda>c. alnum c \<or> has ([squote,tick] @ ascii ''.!#$%&*+/=?^_{|}~-'') c) xs;
    ds = drop (length user) xs in
    user \<noteq> [] \<and> at0 ds = glyph ''@'' \<and> list_all dnsLabel (splitGlyphs (tl ds) glyph ''.'' [] []))"

text \<open>Recognize a URI or email address inside angle brackets and return the display text
  and destination for the inline link.\<close>
cm_rule autoLink :: "glyphs \<Rightarrow> (glyphs \<times> glyphs) reading" where
  "autoLink xs \<longmapsto>\<^sub>r (let body = takeWhile (\<lambda>c. 32<c \<and> \<not> has [glyph ''<'',glyph ''>'',127] c) xs; ys = drop (length body) xs
   in if at0 ys \<noteq> glyph ''>'' then None else
     if scheme body then Some ((body,body),tl ys)
     else if email body then Some ((ascii ''mailto:'' @ body,body),tl ys) else None)"
end
