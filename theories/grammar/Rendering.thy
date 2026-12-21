theory Rendering
imports Inlines Blocks
begin

text \<open>Specify the HTML output by resolving the ordered reference tape and rendering the
  resulting trees. The streaming implementation is compared with this specification.\<close>

section \<open>Resolve the ordered tape after building the syntax tree\<close>

text \<open>Use inline forests as block payloads before resolving their addresses.\<close>
type_synonym treeCM = "inline list blockNode"

text \<open>Keep the ordered definition tape alongside the parsed forest.\<close>
type_synonym documentCM = "tape \<times> treeCM list"

text \<open>Specialize the block tree to spans with concrete link targets.\<close>
type_synonym resolved = "target spanNode list blockNode"

text \<open>Obtain the target directly or by lookup in the ordered tape.\<close>
fun addressOf :: "tape \<Rightarrow> address \<Rightarrow> target" where
 "addressOf ds (Direct d) = d"
| "addressOf ds (Indirect key) = case_option ([],[]) id (map_of ds key)"

text \<open>Replace indirect addresses throughout a document before rendering.\<close>
cm_rule resolveRefs :: "documentCM \<Rightarrow> resolved list" where
  "resolveRefs doc \<longmapsto>\<^sub>r map (map_blockNode (map (map_spanNode (addressOf (fst doc))))) (snd doc)"

section \<open>Escaping, UTF-8 percent encoding and HTML attributes\<close>

text \<open>Choose the HTML escape sequence for one character.\<close>
cm_rule escapeChar :: "nat \<Rightarrow> glyphs" where
  "escapeChar c \<longmapsto>\<^sub>r (if c = glyph ''&'' then ascii ''&amp;'' else if c = glyph ''<'' then ascii ''&lt;''
    else if c = glyph ''>'' then ascii ''&gt;'' else if c = dquote then ascii ''&quot;'' else [c])"

text \<open>Escape a sequence intended as HTML text.\<close>
cm_rule escapeHTML :: "glyphs \<Rightarrow> glyphs" where
  "escapeHTML xs \<longmapsto>\<^sub>r concat (map escapeChar xs)"

text \<open>Expand a code point into bytes for URI escaping.\<close>
cm_rule utf :: "nat \<Rightarrow> glyphs" where
  "utf n \<longmapsto>\<^sub>r (if n<128 then [n] else if n<2048 then [192+n div 64,128+n mod 64]
    else if n<65536 then [224+n div 4096,128+(n div 64) mod 64,128+n mod 64]
    else [240+n div 262144,128+(n div 4096) mod 64,128+(n div 64) mod 64,128+n mod 64])"

text \<open>Select a hexadecimal digit for a percent escape.\<close>
cm_rule hex :: "nat \<Rightarrow> nat" where
  "hex n \<longmapsto>\<^sub>r (if n<10 then n+48 else n+55)"

text \<open>Pass permitted URI bytes through unchanged and percent-encode the rest.\<close>
cm_rule percent :: "nat \<Rightarrow> glyphs" where
  "percent c \<longmapsto>\<^sub>r (if alnum c \<or> c = squote \<or> has (ascii ''-_.!~*();,/?:@&=+$#%'') c then [c]
               else [glyph ''%'',hex (c div 16),hex (c mod 16)])"

text \<open>Encode a link destination for use in HTML.\<close>
cm_rule uri :: "glyphs \<Rightarrow> glyphs" where
  "uri xs \<longmapsto>\<^sub>r escapeHTML (concat (map percent (concat (map utf xs))))"

text \<open>Add the attribute name and quotation marks around an already prepared value so
  callers can choose the appropriate escaping rule.\<close>
cm_rule attr :: "string \<Rightarrow> glyphs \<Rightarrow> glyphs" where
  "attr name xs \<longmapsto>\<^sub>r [sp] @ ascii name @ [glyph ''='',dquote] @ xs @ [dquote]"

text \<open>Emit a title attribute only when a title is present.\<close>
cm_rule titleAttr where
  "titleAttr xs \<longmapsto>\<^sub>r (if xs=[] then [] else attr ''title'' (escapeHTML xs))"

text \<open>Surround rendered content with the required markup.\<close>
cm_rule wrap :: "glyphs \<Rightarrow> glyphs \<Rightarrow> glyphs \<Rightarrow> glyphs" where
  "wrap tag attrs body \<longmapsto>\<^sub>r codes ''<'' @ tag @ attrs @ codes ''>'' @ body @ codes ''</'' @ tag @ codes ''>''"

text \<open>Convert a natural number to digits for numeric HTML fields.\<close>
primrec decimal :: "nat \<Rightarrow> nat \<Rightarrow> glyphs" where
 "decimal 0 n = []"
| "decimal (Suc k) n = (if n<10 then [48+n] else decimal k (n div 10) @ [48+n mod 10])"

section \<open>The image description inherits plain-text mode\<close>

text \<open>Combine child renderings in the current text or markup mode.\<close>
definition childrenHTML :: "(bool \<Rightarrow> glyphs) list \<Rightarrow> bool \<Rightarrow> glyphs" where
 "childrenHTML fs mode = concat (map (\<lambda>f. f mode) fs)"

text \<open>Render one resolved inline tree, accounting for the plain text used by images.\<close>
primrec spanHTML :: "target spanNode \<Rightarrow> bool \<Rightarrow> glyphs" where
 "spanHTML (Plain xs) alt = escapeHTML xs"
| "spanHTML (InlineCode xs) alt = (if alt then escapeHTML xs else wrap (ascii ''code'') [] (escapeHTML xs))"
| "spanHTML (InlineHTML xs) alt = (if alt then escapeHTML xs else xs)"
| "spanHTML (Break hard) alt = (if hard \<and> \<not>alt then ascii ''<br />'' @ [lf] else [lf])"
| "spanHTML (Emphasis strong xs) alt =
    (let body = childrenHTML (map spanHTML xs) alt in
     if alt then body else wrap (if strong then ascii ''strong'' else ascii ''em'') [] body)"
| "spanHTML (Link img dest xs) alt =
    (let body = childrenHTML (map spanHTML xs) (alt \<or> img);
         url = uri (fst dest); title = titleAttr (snd dest)
     in if alt then body
        else if img then ascii ''<img'' @ attr ''src'' url @ attr ''alt'' body @ title @ ascii '' />''
        else wrap codes ''a'' (attr ''href'' url @ title) body)"

text \<open>Concatenate the HTML of a sequence of resolved spans.\<close>
cm_rule spansHTML where
  "spansHTML xs \<longmapsto>\<^sub>r childrenHTML (map spanHTML xs) False"

section \<open>Block serialization\<close>

text \<open>Identify paragraph children when deciding list item layout.\<close>
fun isPara :: "resolved \<Rightarrow> bool" where "isPara (Paragraph _) = True" | "isPara _ = False"

text \<open>Render one list item with paragraph boundaries determined by tightness.\<close>
definition itemHTML :: "bool \<Rightarrow> resolved list \<Rightarrow> (bool \<Rightarrow> glyphs) list \<Rightarrow> glyphs" where
 "itemHTML tight bs fs = (let body = childrenHTML fs tight;
    pre = (if bs=[] \<or> (tight \<and> isPara (hd bs)) then [] else [lf]);
    txt = (if bs\<noteq>[] \<and> tight \<and> isPara (last bs) then butlast body else body)
    in wrap (ascii ''li'') [] (pre @ txt) @ [lf])"

text \<open>Assemble the list wrapper and the rendered items.\<close>
definition listingHTML :: "nat option \<Rightarrow> bool \<Rightarrow> resolved list list \<Rightarrow> (bool \<Rightarrow> glyphs) list list \<Rightarrow> glyphs" where
 "listingHTML start tight items fs = (let tag = (if start=None then ascii ''ul'' else ascii ''ol'');
    attrs = (case start of None \<Rightarrow> [] | Some n \<Rightarrow> if n=1 then [] else attr ''start'' (decimal 9 n));
    body = concat (map (\<lambda>(bs,gs). itemHTML tight bs gs) (zip items fs))
    in wrap tag attrs (lf#body) @ [lf])"

text \<open>Derive the code language class from the first word of a fence information string.\<close>
cm_rule languageAttr :: "glyphs \<Rightarrow> glyphs" where
  "languageAttr info \<longmapsto>\<^sub>r (let lang = takeWhile (\<lambda>c. \<not>white c) info; pre = ascii ''language-'' in
    if lang=[] then [] else attr ''class'' (escapeHTML (if begins pre lang then lang else pre @ lang)))"

text \<open>Render each block constructor in its surrounding paragraph context.\<close>
primrec blockHTML :: "resolved \<Rightarrow> bool \<Rightarrow> glyphs" where
 "blockHTML (Paragraph xs) tight = (if tight then spansHTML xs else wrap codes ''p'' [] (spansHTML xs)) @ [lf]"
| "blockHTML (Header k xs) tight = wrap (glyph ''h'' # decimal 1 k) [] (spansHTML xs) @ [lf]"
| "blockHTML Thematic tight = ascii ''<hr />'' @ [lf]"
| "blockHTML (CodeBlock info body) tight =
     wrap (ascii ''pre'') [] (wrap (ascii ''code'') (languageAttr info) (escapeHTML body)) @ [lf]"
| "blockHTML (RawBlock xs) tight = xs"
| "blockHTML (Quote bs) tight = wrap (ascii ''blockquote'') [] (lf # childrenHTML (map blockHTML bs) False) @ [lf]"
| "blockHTML (Listing start t items) tight = listingHTML start t items (map (map blockHTML) items)"

text \<open>Concatenate top-level block renderings to obtain the final HTML.\<close>
cm_rule render :: "resolved list \<Rightarrow> glyphs" where
  "render bs \<longmapsto>\<^sub>r childrenHTML (map blockHTML bs) False"
end
