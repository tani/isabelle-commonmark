theory Openings
imports References
begin

text \<open>Interpret a line in its enclosing quote and list context. The selected opener tells
  the block parser whether to descend, read a leaf or continue a paragraph.\<close>

section \<open>Container prefixes and tab stops\<close>

text \<open>Carry the absolute column with the remaining characters for tab expansion.\<close>
datatype line = Line (column: nat) (content: glyphs)

text \<open>Describe a quote or item prefix to match on subsequent lines.\<close>
datatype frame = QuoteFrame | ItemFrame nat

text \<open>Order the container frames traversed when interpreting a physical line.\<close>
type_synonym pathCM = "frame list"

text \<open>Test whether a line contains only horizontal whitespace.\<close>
abbreviation blank where "blank l \<equiv> list_all horizontal (content l)"

text \<open>Consume indentation by columns, preserving unused space from a partial tab.\<close>
primrec stripCols :: "glyphs \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> line" where
 "stripCols [] i n = Line i []"
| "stripCols (c#cs) i n =
   (if n=0 \<or> \<not>horizontal c then Line i (c#cs) else
     let w = (if c=tab then 4-i mod 4 else 1) in
     if w>n then Line (i+n) (replicate (w-n) sp @ cs)
     else stripCols cs (i+w) (n-w))"

text \<open>Apply column stripping to a line at its current position.\<close>
cm_rule strip :: "nat \<Rightarrow> line \<Rightarrow> line" where
  "strip n l \<longmapsto>\<^sub>r stripCols (content l) (column l) n"

text \<open>Advance by a known number of single-column characters.\<close>
cm_rule skipCols :: "nat \<Rightarrow> line \<Rightarrow> line" where
  "skipCols n l \<longmapsto>\<^sub>r Line (column l+n) (drop n (content l))"

text \<open>Check and remove the prefix required by one container frame.\<close>
fun peel :: "frame \<Rightarrow> line \<Rightarrow> line option" where
 "peel QuoteFrame l = (let p = strip 3 l in
    if at0 (content p) = glyph ''>'' then Some (strip 1 (skipCols 1 p)) else None)"
| "peel (ItemFrame w) l = (let p = strip w l in
    if column p=column l+w \<or> blank p then Some p else None)"

text \<open>Follow a container path and report whether the line matched every prefix.\<close>
primrec view :: "pathCM \<Rightarrow> line \<Rightarrow> line \<times> bool" where
 "view [] l = (l,True)"
| "view (f#fs) l = (case peel f l of None \<Rightarrow> (l,False) | Some p \<Rightarrow> view fs p)"

section \<open>Block-level HTML\<close>

text \<open>Record the condition that terminates an HTML block.\<close>
datatype htmlEnd = Verbatim | Until glyphs | UntilBlank

text \<open>Identify tags whose contents continue until a matching end marker.\<close>
cm_rule verbatimTags where
  "verbatimTags \<longmapsto>\<^sub>r map ascii [''pre'', ''script'', ''style'', ''textarea'']"

text \<open>Recognize block-level tag names when deciding whether HTML interrupts a paragraph.\<close>
cm_rule blockTags where
  "blockTags \<longmapsto>\<^sub>r splitGlyphs (ascii ''address article aside base basefont blockquote body caption center col colgroup dd details dialog dir div dl dt fieldset figcaption figure footer form frame frameset h1 h2 h3 h4 h5 h6 head header hr html iframe legend li link main menu menuitem nav noframes ol optgroup option p param search section summary table tbody td tfoot th thead title tr track ul'') sp [] []"

text \<open>Classify an HTML block start and select its termination condition.\<close>
cm_rule htmlStart :: "bool \<Rightarrow> glyphs \<Rightarrow> htmlEnd option" where
  "htmlStart interrupt xs \<longmapsto>\<^sub>r (if at0 xs \<noteq> glyph ''<'' then None else
   let closing = (at0 (tl xs) = glyph ''/''); ys = drop (if closing then 2 else 1) xs;
       name = map lower (takeWhile (\<lambda>c. alnum c \<or> c = glyph ''-'') ys);
       zs = drop (length name) ys;
       boundary = (zs=[] \<or> horizontal (at0 zs) \<or> at0 zs = glyph ''>'');
       special = List.member verbatimTags name
   in if \<not>closing \<and> special \<and> boundary then Some Verbatim
      else if begins (ascii ''<!--'') xs then Some (Until (ascii ''-->''))
      else if begins (ascii ''<?'') xs then Some (Until (ascii ''?>''))
      else if begins codes ''<!'' xs \<and> letter (at0 (drop 2 xs)) then Some (Until codes ''>'')
      else if begins (ascii ''<![CDATA['') xs then Some (Until (ascii '']]>''))
      else if List.member blockTags name \<and> (boundary \<or> begins codes ''/>'' zs) then Some UntilBlank
      else if \<not>interrupt \<and> (closing \<or> \<not> special) \<and> readP (openTag \<oplus>\<^sub>l closeTag) (rtrim xs) = Some []
           then Some UntilBlank else None)"

text \<open>Test a line against the active HTML termination condition.\<close>
fun htmlCloses :: "htmlEnd \<Rightarrow> glyphs \<Rightarrow> bool" where
 "htmlCloses UntilBlank xs = False"
| "htmlCloses (Until p) xs = (through xs p \<noteq> None)"
| "htmlCloses Verbatim xs = list_ex (\<lambda>s. through (map lower xs) (codes ''</'' @ s @ codes ''>'') \<noteq> None) verbatimTags"

section \<open>Ordered line productions\<close>

text \<open>Carry the parameters needed to continue a literal block.\<close>
datatype literal = Indented | Fenced nat nat nat glyphs | HtmlBlock htmlEnd

text \<open>Describe a possible block start for dispatch by the block parser.\<close>
datatype opener = BlankLine | Literal literal | Quoted line | Heading nat glyphs
  | Underline nat | RuleLine | Item nat "nat option" nat line | Prose

text \<open>Recognize a list marker and compute the indentation expected of its body.\<close>
cm_rule listMarker :: "line \<Rightarrow> bool \<Rightarrow> opener option" where
  "listMarker l restricted \<longmapsto>\<^sub>r do {
    let p = strip 3 l;
    let xs = content p;
    let ds = takeWhile digit (take 10 xs);
    let k = length ds;
    let c = at0 (drop k xs);
    guardP (if k=0 then has codes ''-+*'' c else k\<le>9 \<and> has codes ''.)'' c);
    let start = (if k=0 then None else Some (number 10 ds));
    let q = skipCols (Suc k) p;
    guardP (content q=[] \<or> horizontal (at0 (content q)));
    let r = strip 5 q;
    let pad = (if blank r \<or> column r - column q > 4 then 1 else column r - column q);
    let body = strip pad q;
    guardP (\<not>restricted \<or> ((start=None \<or> start=Some 1) \<and> \<not>blank body));
    Some (Item c start (column q - column l + pad) body) }"

text \<open>Read an ATX heading and remove a permitted trailing hash sequence.\<close>
cm_rule atx :: "glyphs \<Rightarrow> opener option" where
  "atx xs \<longmapsto>\<^sub>r (let n = length (runOf glyph ''#'' xs); ys = drop n xs;
     body = rtrim ys; cut = dropWhile ((=) glyph ''#'') (rev body)
   in if 1\<le>n \<and> n\<le>6 \<and> (ys=[] \<or> horizontal (at0 ys))
      then Some (Heading n (trim (if horizontal (at0 cut) then rev cut else body))) else None)"

text \<open>Recognize a code fence and retain its marker, width and information string.\<close>
cm_rule fence :: "tables \<Rightarrow> nat \<Rightarrow> glyphs \<Rightarrow> opener option" where
  "fence t indent xs \<longmapsto>\<^sub>r do {
    let c = at0 xs;
    guardP (c=tick \<or> c = glyph ''~'');
    let k = length (runOf c xs);
    let info = drop k xs;
    guardP (k\<ge>3 \<and> (c\<noteq>tick \<or> \<not>has info tick));
    Some (Literal (Fenced c k indent (unescape t (trim info)))) }"

text \<open>Read the underline that promotes a paragraph to a setext heading.\<close>
cm_rule setext :: "bool \<Rightarrow> glyphs \<Rightarrow> opener option" where
  "setext active xs \<longmapsto>\<^sub>r (let c = at0 xs in
    if active \<and> has codes ''=-'' c \<and> list_all horizontal (dropWhile ((=) c) xs)
    then Some (Underline (if c = glyph ''='' then 1 else 2)) else None)"

text \<open>Test for a thematic break while allowing intervening whitespace.\<close>
cm_rule thematic :: "glyphs \<Rightarrow> opener option" where
  "thematic xs \<longmapsto>\<^sub>r (let c = at0 xs in
    if has codes ''-_*'' c \<and> list_all (\<lambda>d. c=d \<or> horizontal d) xs \<and> length (filter ((=) c) xs) \<ge> 3
    then Some RuleLine else None)"

text \<open>A missing outer marker is tolerated only when a paragraph continues lazily.\<close>

text \<open>Apply block-start precedence in the current paragraph context.\<close>
cm_rule openLine :: "tables \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> line \<Rightarrow> opener" where
  "openLine t interrupt present l \<longmapsto>\<^sub>r
   (let p = strip 4 l; xs = content p; i = column p - column l; active = (interrupt \<and> present)
    in if blank p then BlankLine
       else if i\<ge>4 then (if interrupt then Prose else Literal Indented)
       else case_option Prose id (
          map_option Quoted (peel QuoteFrame l)
          \<oplus>\<^sub>p atx xs
          \<oplus>\<^sub>p fence t i xs
          \<oplus>\<^sub>p map_option (Literal \<circ> HtmlBlock) (htmlStart interrupt xs)
          \<oplus>\<^sub>p setext active xs
          \<oplus>\<^sub>p thematic xs
          \<oplus>\<^sub>p listMarker l active))"
end
