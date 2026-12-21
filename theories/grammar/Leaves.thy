theory Leaves
imports Openings
begin

text \<open>Read the contents of a leaf block. Literal blocks preserve their text, while
  paragraphs can contribute definitions to the document tape.\<close>

section \<open>Literal leaves\<close>

text \<open>Share a recursive block skeleton between raw and inline-parsed leaves.\<close>
datatype 'a blockNode = Paragraph 'a | Header nat 'a | Thematic
  | CodeBlock glyphs glyphs | RawBlock glyphs | Quote "'a blockNode list"
  | Listing "nat option" bool "'a blockNode list list"

text \<open>Specialize block leaves to text before inline scanning.\<close>
type_synonym block = "glyphs blockNode"

text \<open>Represent the physical rows available to the block parser.\<close>
type_synonym linesCM = "glyphs list"

text \<open>Describe whether a literal block consumes a line and whether it ends there.\<close>
datatype action = Keep glyphs | FinalLine glyphs | CloseFence | Leave

text \<open>Decide how a line extends or terminates the current literal block.\<close>
fun literalAction :: "literal \<Rightarrow> line \<Rightarrow> action" where
 "literalAction Indented l = (let p = strip 4 l in
    if column p < column l + 4 \<and> \<not> blank p then Leave else Keep (content p))"
| "literalAction (Fenced c k indent info) l =
    (let xs = content (strip 3 l); w = length (runOf c xs) in
     if w\<ge>k \<and> list_all horizontal (drop w xs) then CloseFence else Keep (content (strip indent l)))"
| "literalAction (HtmlBlock e) l =
    (if e=UntilBlank \<and> blank l then Leave
     else if htmlCloses e (content l) then FinalLine (content l) else Keep (content l))"

text \<open>Accumulate literal lines until a closing condition or a container boundary.\<close>
primrec literalBody :: "linesCM \<Rightarrow> pathCM \<Rightarrow> literal \<Rightarrow> line option \<Rightarrow> linesCM \<Rightarrow> linesCM \<times> linesCM" where
 "literalBody [] path kind firstLine acc = (acc,[])"
| "literalBody (x#xs) path kind firstLine acc =
    (let (l,present) = (case firstLine of Some p \<Rightarrow> (p,True) | None \<Rightarrow> view path (Line 0 x))
     in case (if present then literalAction kind l else Leave) of
       Keep s \<Rightarrow> literalBody xs path kind None (s#acc)
     | FinalLine s \<Rightarrow> (s#acc,xs)
     | CloseFence \<Rightarrow> (acc,xs)
     | Leave \<Rightarrow> (acc,x#xs))"

text \<open>Restore the order of accumulated literal lines and append a line feed to each.\<close>
cm_rule lineText :: "linesCM \<Rightarrow> glyphs" where
  "lineText acc \<longmapsto>\<^sub>r concat (map (\<lambda>s. s@[lf]) (rev acc))"

text \<open>Package the collected literal body with its block metadata and unread suffix.\<close>
cm_rule literalLeaf :: "pathCM \<Rightarrow> literal \<Rightarrow> line \<Rightarrow> linesCM \<Rightarrow> block \<times> linesCM" where
  "literalLeaf path kind l src \<longmapsto>\<^sub>r
   (case kind of
     Fenced c k i info \<Rightarrow> (let (acc,ys) = literalBody (tl src) path kind None []
                            in (CodeBlock info (lineText acc),ys))
   | HtmlBlock e \<Rightarrow> (let (acc,ys) = literalBody src path kind (Some l) []
                     in (RawBlock (lineText acc),ys))
   | Indented \<Rightarrow> (let (acc,ys) = literalBody src path kind (Some l) [];
                     body = dropWhile (list_all horizontal) acc
                 in (CodeBlock [] (lineText body),drop (length body) src)))"

section \<open>Paragraphs and setext headings\<close>

text \<open>Return a possible block together with definitions and remaining lines.\<close>
type_synonym leafResult = "block option \<times> tape \<times> linesCM"

text \<open>Reassemble paragraph lines before looking for reference definitions.\<close>
cm_rule joinLines :: "linesCM \<Rightarrow> glyphs" where
  "joinLines xs \<longmapsto>\<^sub>r (case xs of [] \<Rightarrow> [] | x#rest \<Rightarrow> x @ concat (map (Cons lf) rest))"

text \<open>Remove leading reference definitions from the paragraph and add them to the tape
  before interpreting any remaining text.\<close>
cm_rule collectDefs :: "tables \<Rightarrow> tape \<Rightarrow> linesCM \<Rightarrow> tape \<times> glyphs" where
  "collectDefs t ds acc \<longmapsto>\<^sub>r definitions (length acc) t ds (joinLines (rev acc))"

text \<open>Finalize the accumulated paragraph when no further continuation is possible.\<close>
cm_rule endParagraph :: "tables \<Rightarrow> tape \<Rightarrow> linesCM \<Rightarrow> linesCM \<Rightarrow> leafResult" where
  "endParagraph t ds acc rest \<longmapsto>\<^sub>r (let (env,xs) = collectDefs t ds acc in
    (if xs=[] then None else Some (Paragraph xs),env,rest))"

text \<open>Read a paragraph while checking interruption, lazy continuation and setext
  headings.\<close>
primrec parseParagraph :: "linesCM \<Rightarrow> tables \<Rightarrow> pathCM \<Rightarrow> tape \<Rightarrow> linesCM \<Rightarrow> leafResult" where
 "parseParagraph [] t path ds acc = endParagraph t ds acc []"
| "parseParagraph (x#xs) t path ds acc =
    (let (l,present) = view path (Line 0 x); body = dropWhile white (content l)
     in case openLine t True present l of
       Prose \<Rightarrow> parseParagraph xs t path ds (body#acc)
     | Underline k \<Rightarrow> (let (env,txt) = collectDefs t ds acc in
         if txt=[] then parseParagraph xs t path env [body] else (Some (Header k txt),env,xs))
     | _ \<Rightarrow> endParagraph t ds acc (x#xs))"
end
