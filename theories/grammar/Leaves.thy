theory Leaves
imports Openings
begin

section \<open>Literal leaves\<close>

datatype 'a blockNode = Paragraph 'a | Header nat 'a | Thematic
  | CodeBlock glyphs glyphs | RawBlock glyphs | Quote "'a blockNode list"
  | Listing "nat option" bool "'a blockNode list list"
type_synonym block = "glyphs blockNode"
type_synonym linesCM = "glyphs list"

datatype action = Keep glyphs | FinalLine glyphs | CloseFence | Leave

fun literalAction :: "literal \<Rightarrow> line \<Rightarrow> action" where
 "literalAction Indented l = (let p = strip 4 l in
    if column p < column l + 4 \<and> \<not> blank p then Leave else Keep (content p))"
| "literalAction (Fenced c k indent info) l =
    (let xs = content (strip 3 l); w = length (runOf c xs) in
     if w\<ge>k \<and> list_all horizontal (drop w xs) then CloseFence else Keep (content (strip indent l)))"
| "literalAction (HtmlBlock e) l =
    (if e=UntilBlank \<and> blank l then Leave
     else if htmlCloses e (content l) then FinalLine (content l) else Keep (content l))"

primrec literalBody :: "linesCM \<Rightarrow> pathCM \<Rightarrow> literal \<Rightarrow> line option \<Rightarrow> linesCM \<Rightarrow> linesCM \<times> linesCM" where
 "literalBody [] path kind firstLine acc = (acc,[])"
| "literalBody (x#xs) path kind firstLine acc =
    (let (l,present) = (case firstLine of Some p \<Rightarrow> (p,True) | None \<Rightarrow> view path (Line 0 x))
     in case (if present then literalAction kind l else Leave) of
       Keep s \<Rightarrow> literalBody xs path kind None (s#acc)
     | FinalLine s \<Rightarrow> (s#acc,xs)
     | CloseFence \<Rightarrow> (acc,xs)
     | Leave \<Rightarrow> (acc,x#xs))"

cm_rule lineText :: "linesCM \<Rightarrow> glyphs" where
  "lineText acc \<longmapsto>\<^sub>r concat (map (\<lambda>s. s@[lf]) (rev acc))"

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
type_synonym leafResult = "block option \<times> tape \<times> linesCM"

cm_rule joinLines :: "linesCM \<Rightarrow> glyphs" where
  "joinLines xs \<longmapsto>\<^sub>r (case xs of [] \<Rightarrow> [] | x#rest \<Rightarrow> x @ concat (map (Cons lf) rest))"

cm_rule collectDefs :: "tables \<Rightarrow> tape \<Rightarrow> linesCM \<Rightarrow> tape \<times> glyphs" where
  "collectDefs t ds acc \<longmapsto>\<^sub>r definitions (length acc) t ds (joinLines (rev acc))"

cm_rule endParagraph :: "tables \<Rightarrow> tape \<Rightarrow> linesCM \<Rightarrow> linesCM \<Rightarrow> leafResult" where
  "endParagraph t ds acc rest \<longmapsto>\<^sub>r (let (env,xs) = collectDefs t ds acc in
    (if xs=[] then None else Some (Paragraph xs),env,rest))"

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
