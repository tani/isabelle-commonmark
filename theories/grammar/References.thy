theory References
imports Markup
begin

section \<open>Labels, destinations and titles\<close>

cm_rule gap :: "glyphs \<Rightarrow> glyphs" where
  "gap xs \<longmapsto>\<^sub>r (let ys = dropWhile horizontal xs in if at0 ys=lf then dropWhile horizontal (tl ys) else ys)"

text \<open>An escaped punctuation mark is opaque to the surrounding brackets.
  Only titles prohibit blank lines. The original spelling of a label is retained.\<close>

primrec enclosed :: "glyphs \<Rightarrow> nat \<Rightarrow> glyphs \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> glyphs \<Rightarrow> glyphs reading" where
 "enclosed [] stop banned title esc acc = None"
| "enclosed (c#cs) stop banned title esc acc =
    (if esc \<and> punct c then enclosed cs stop banned title False (c#acc)
     else if c=stop then Some (rev acc,cs)
     else if has banned c \<or> (title \<and> c=lf \<and> at0 (dropWhile horizontal cs)=lf) then None
     else enclosed cs stop banned title (c=slash) (c#acc))"

primrec collapse :: "glyphs \<Rightarrow> bool \<Rightarrow> glyphs \<Rightarrow> glyphs" where
 "collapse [] pending acc = rev acc"
| "collapse (c#cs) pending acc = (if white c then collapse cs (acc\<noteq>[]) acc
    else collapse cs False (c # (if pending then sp#acc else acc)))"

cm_rule label :: "tables \<Rightarrow> glyphs \<Rightarrow> glyphs reading" where
  "label t xs \<longmapsto>\<^sub>r do {
    guardP (at0 xs = glyph ''['');
    (raw,ys) \<leftarrow> enclosed (tl xs) glyph '']'' codes ''['' False False [];
    guardP (length raw \<le> 999);
    let key = collapse (concat (map (casefold t) raw)) False [];
    guardP (key\<noteq>[]);
    Some (key,ys) }"

text \<open>Depth zero leaves the right parenthesis for the enclosing link.\<close>

primrec balanced :: "glyphs \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> glyphs \<Rightarrow> glyphs reading" where
 "balanced [] d esc acc = (if d=0 then Some (rev acc,[]) else None)"
| "balanced (c#cs) d esc acc =
   (if esc \<and> punct c then balanced cs d False (c#acc)
    else if c \<le> 32 \<or> c=127 \<or> (c = glyph '')'' \<and> d=0) then
      (if d=0 then Some (rev acc,c#cs) else None)
    else balanced cs (if c = glyph ''('' then d+1 else if c = glyph '')'' then d-1 else d) (c=slash) (c#acc))"

cm_rule destination :: "tables \<Rightarrow> glyphs \<Rightarrow> glyphs reading" where
  "destination t xs \<longmapsto>\<^sub>r do {
    (raw,ys) \<leftarrow> (if at0 xs = glyph ''<'' then enclosed (tl xs) glyph ''>'' [glyph ''<'',lf] False False []
                else balanced xs 0 False []);
    guardP (at0 xs = glyph ''<'' \<or> raw\<noteq>[]);
    Some (unescape t raw,ys) }"

datatype ending = RightParen | LineEnd

fun finish :: "ending \<Rightarrow> glyphs \<Rightarrow> glyphs option" where
 "finish RightParen xs = (let ys = gap xs in if at0 ys = glyph '')'' then Some (tl ys) else None)"
| "finish LineEnd xs = (let ys = dropWhile horizontal xs in
    if ys=[] \<or> at0 ys=lf then Some (tl ys) else None)"

cm_rule titled :: "tables \<Rightarrow> ending \<Rightarrow> glyphs \<Rightarrow> glyphs \<Rightarrow> target reading" where
  "titled t e url xs \<longmapsto>\<^sub>r do {
   guardP (white (at0 xs));
   let ys = gap xs;
   let q = at0 ys;
   guardP (has [dquote,squote,glyph ''(''] q);
   (raw,zs) \<leftarrow> enclosed (tl ys) (if q = glyph ''('' then glyph '')'' else q) [q] True False [];
   rest \<leftarrow> finish e zs;
   Some ((url,unescape t raw),rest) }"

cm_rule linkBody :: "tables \<Rightarrow> ending \<Rightarrow> glyphs \<Rightarrow> target reading" where
  "linkBody t e xs \<longmapsto>\<^sub>r do {
    (url,ys) \<leftarrow> destination t xs;
    (titled t e url ys \<oplus>\<^sub>p map_option (\<lambda>zs. ((url,[]),zs)) (finish e ys)) }"

cm_rule inlineTarget :: "tables \<Rightarrow> glyphs \<Rightarrow> target reading" where
  "inlineTarget t xs \<longmapsto>\<^sub>r (if at0 xs \<noteq> glyph ''('' then None else
    let ys = gap (tl xs) in if at0 ys = glyph '')'' then Some (([],[]),tl ys) else linkBody t RightParen ys)"

cm_rule referenceDef :: "tables \<Rightarrow> glyphs \<Rightarrow> (glyphs \<times> target) reading" where
  "referenceDef t xs \<longmapsto>\<^sub>r do {
    (key,ys) \<leftarrow> label t (drop (length (runOf sp (take 3 xs))) xs);
    guardP (at0 ys = glyph '':'');
    (dest,zs) \<leftarrow> linkBody t LineEnd (gap (tl ys));
    Some ((key,dest),zs) }"

text \<open>Accumulate the tape backwards. A single reversal at the root gives first-definition priority.\<close>

primrec definitions :: "nat \<Rightarrow> tables \<Rightarrow> tape \<Rightarrow> glyphs \<Rightarrow> tape \<times> glyphs" where
 "definitions 0 t ds xs = (ds,trim xs)"
| "definitions (Suc n) t ds xs = (case referenceDef t xs of None \<Rightarrow> (ds,trim xs)
    | Some (d,ys) \<Rightarrow> definitions n t (d#ds) ys)"
end
