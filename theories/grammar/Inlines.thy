theory Inlines
imports Emphasis
begin

text \<open>Scan a block leaf using the keys of all document definitions. A successful
  reference carries its key until rendering needs the actual target.\<close>

section \<open>Brackets, references and epochs\<close>

text \<open>Remember the suffix, stack height, image flag and epoch at an opening bracket.\<close>
datatype bracket = Bracket glyphs nat bool nat

text \<open>Keep the unread input, pending pieces and open brackets together for inline
  dispatch.\<close>
datatype scanner = Scan (suffixI: glyphs) (prior: nat) (pieces: stack)
  (heightI: nat) (brackets: "bracket list") (epoch: nat)

text \<open>Expose only label membership to recognition so target strings need not be copied.\<close>
type_synonym keys = "glyphs list"

text \<open>Recognize a reference form and check its normalized key against known definitions.\<close>
cm_rule reference :: "tables \<Rightarrow> keys \<Rightarrow> glyphs \<Rightarrow> glyphs \<Rightarrow> address reading" where
  "reference t ks raw xs \<longmapsto>\<^sub>r do {
    (key,ys) \<leftarrow> (case label t xs of Some r \<Rightarrow> Some r | None \<Rightarrow> do {
       (k,tail) \<leftarrow> label t raw;
       guardP (tail=xs);
       Some (k, if begins codes ''[]'' xs then drop 2 xs else xs) });
    guardP (List.member ks key);
    Some (Indirect key,ys) }"

text \<open>Choose the target after a closing bracket, trying an inline target before a
  reference.\<close>
cm_rule linkEnd :: "tables \<Rightarrow> keys \<Rightarrow> glyphs \<Rightarrow> glyphs \<Rightarrow> (address \<times> nat) reading" where
  "linkEnd t ks raw xs \<longmapsto>\<^sub>r (map_option (\<lambda>(d,ys). ((Direct d,glyph '')''),ys)) (inlineTarget t xs)
     \<oplus>\<^sub>p map_option (\<lambda>(d,ys). ((d,glyph '']''),ys)) (reference t ks raw xs))"

text \<open>Push a piece and increment the recorded stack height while retaining the opening
  brackets and their epoch.\<close>
cm_rule pushPiece :: "scanner \<Rightarrow> piece \<Rightarrow> nat \<Rightarrow> glyphs \<Rightarrow> scanner" where
  "pushPiece s p c ys \<longmapsto>\<^sub>r Scan ys c (p#pieces s) (Suc (heightI s)) (brackets s) (epoch s)"

text \<open>Emit a completed inline node into the current scan.\<close>
abbreviation emitI where "emitI s v \<equiv> pushPiece s (Node v)"

text \<open>Save a bracket checkpoint before reading the prospective link or image description.\<close>
cm_rule openBracket :: "scanner \<Rightarrow> bool \<Rightarrow> glyphs \<Rightarrow> scanner" where
  "openBracket s img xs \<longmapsto>\<^sub>r (let k = heightI s; e = epoch s;
    b = Bracket xs k img e; text = (if img then codes ''!['' else codes ''['')
    in Scan (tl xs) glyph ''['' (Node (Plain text)#pieces s) (Suc k) (b#brackets s) e)"

text \<open>Use the latest checkpoint to form a link or image, or retain a literal bracket.\<close>
cm_rule closeBracket :: "tables \<Rightarrow> keys \<Rightarrow> scanner \<Rightarrow> glyphs \<Rightarrow> scanner" where
  "closeBracket t ks s xs \<longmapsto>\<^sub>r (case brackets s of [] \<Rightarrow> emitI s (Plain codes '']'') glyph '']'' xs
    | Bracket raw k img stamp # older \<Rightarrow>
      let e = epoch s; ps = pieces s; h = heightI s;
          attempt = (if img \<or> stamp=e then linkEnd t ks raw xs else None)
      in case attempt of
        None \<Rightarrow> Scan xs glyph '']'' (Node (Plain codes '']'')#ps) (Suc h) older e
      | Some ((dest,c),ys) \<Rightarrow>
        let body = resolveRuns (take (h-k-1) ps); v = Link img dest body
        in Scan ys c (Node v # drop (h-k) ps) (Suc k) older (if img then e else Suc e))"

section \<open>One left-to-right scan. Each successful arm consumes its leading scalar.\<close>

text \<open>Recognize characters that can be collected without running a special inline rule.\<close>
cm_rule ordinary :: "nat \<Rightarrow> bool" where
  "ordinary c \<longmapsto>\<^sub>r
    (\<not> has [slash, tick, glyph ''&'', glyph ''<'', glyph ''*'', glyph ''_'',
      glyph ''!'', glyph ''['', glyph '']'', lf, sp] c)"

text \<open>Consume a maximal stretch of ordinary text in one scanner step.\<close>
cm_rule plainStep :: "scanner \<Rightarrow> nat \<Rightarrow> glyphs \<Rightarrow> scanner" where
  "plainStep s c cs \<longmapsto>\<^sub>r (let xs = c # takeWhile ordinary cs in
    emitI s (Plain xs) (last xs) (drop (length xs-1) cs))"

text \<open>Distinguish an autolink or HTML construct from a literal less-than sign.\<close>
cm_rule angleStep :: "scanner \<Rightarrow> glyphs \<Rightarrow> scanner" where
  "angleStep s cs \<longmapsto>\<^sub>r (case autoLink cs of
     Some ((url,body),ys) \<Rightarrow> emitI s (Link False (Direct (url,[])) [Plain body]) glyph ''>'' ys
   | None \<Rightarrow> (case readP htmlP (glyph ''<'' # cs) of
       Some ys \<Rightarrow> emitI s (InlineHTML (take (Suc (length cs)-length ys) (glyph ''<'' # cs))) glyph ''>'' ys
     | None \<Rightarrow> plainStep s glyph ''<'' cs))"

text \<open>Look for a code span and preserve unmatched backticks as text.\<close>
cm_rule codeStep :: "scanner \<Rightarrow> glyphs \<Rightarrow> scanner" where
  "codeStep s xs \<longmapsto>\<^sub>r (let ticks = runOf tick xs; w = length ticks; rest = drop w xs
    in case seekTicks rest w 0 [] of
       None \<Rightarrow> emitI s (Plain ticks) tick rest
     | Some (body,ys) \<Rightarrow> emitI s (InlineCode (padCode body)) tick ys)"

text \<open>Classify a contiguous emphasis run before pushing it onto the stack.\<close>
cm_rule markerStep :: "tables \<Rightarrow> scanner \<Rightarrow> nat \<Rightarrow> glyphs \<Rightarrow> scanner" where
  "markerStep t s c xs \<longmapsto>\<^sub>r (let w = length (runOf c xs); ys = drop w xs;
    d = classify t (prior s) c (if ys=[] then lf else at0 ys) w
    in pushPiece s (Run d w) c ys)"

text \<open>Handle whitespace at a possible line break when scanning inline text.\<close>
cm_rule spaceStep :: "scanner \<Rightarrow> glyphs \<Rightarrow> scanner" where
  "spaceStep s xs \<longmapsto>\<^sub>r (let pad = runOf sp xs; ys = drop (length pad) xs
    in if at0 ys=lf then emitI s (Break (length pad \<ge> 2)) lf (dropWhile horizontal (tl ys))
       else emitI s (Plain pad) sp ys)"

text \<open>Select the inline operation from the next input character.\<close>
cm_rule nextInline :: "tables \<Rightarrow> keys \<Rightarrow> scanner \<Rightarrow> nat \<Rightarrow> glyphs \<Rightarrow> scanner" where
  "nextInline t ks s c cs \<longmapsto>\<^sub>r
   ((c=slash \<and> at0 cs=lf) \<leadsto> emitI s (Break True) lf (dropWhile horizontal (tl cs))
   \<box> (c=slash \<and> punct (at0 cs)) \<leadsto> emitI s (Plain [at0 cs]) (at0 cs) (tl cs)
   \<box> (c = glyph ''&'') \<leadsto> (case entity t cs of None \<Rightarrow> plainStep s c cs | Some (v,ys) \<Rightarrow> emitI s (Plain v) glyph '';'' ys)
   \<box> (c=tick) \<leadsto> codeStep s (c#cs)
   \<box> (c = glyph ''<'') \<leadsto> angleStep s cs
   \<box> (c = glyph ''*'' \<or> c = glyph ''_'') \<leadsto> markerStep t s c (c#cs)
   \<box> (c = glyph ''!'' \<and> at0 cs = glyph ''['') \<leadsto> openBracket s True cs
   \<box> (c = glyph ''['') \<leadsto> openBracket s False (c#cs)
   \<box> (c = glyph '']'') \<leadsto> closeBracket t ks s cs
   \<box> (c=lf \<or> c=sp) \<leadsto> spaceStep s (c#cs)
   \<box> plainStep s c cs)"

text \<open>Apply nextInline until the suffix or step allowance runs out, then return the
  unresolved piece stack.\<close>
primrec scan :: "nat \<Rightarrow> tables \<Rightarrow> keys \<Rightarrow> scanner \<Rightarrow> stack" where
 "scan 0 t ks s = pieces s"
| "scan (Suc n) t ks s = (case suffixI s of [] \<Rightarrow> pieces s
    | c#cs \<Rightarrow> scan n t ks (nextInline t ks s c cs))"

text \<open>Initialize the scanner and resolve outstanding delimiters for one block leaf.\<close>
cm_rule inlines :: "tables \<Rightarrow> keys \<Rightarrow> glyphs \<Rightarrow> inline list" where
  "inlines t ks xs \<longmapsto>\<^sub>r resolveRuns (scan (length xs) t ks (Scan xs lf [] 0 [] 0))"
end
