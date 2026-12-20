theory Emphasis
imports References
begin

section \<open>Scoped inline syntax and delimiter reduction\<close>

datatype address = Direct target | Indirect glyphs

datatype 'a spanNode = Plain glyphs | InlineCode glyphs | InlineHTML glyphs | Break bool
  | Emphasis bool "'a spanNode list" | Link bool 'a "'a spanNode list"
type_synonym inline = "address spanNode"

text \<open>The initial width participates in the multiple-of-three test even after
  part of the run has been consumed. Residual widths belong to the stack.\<close>

datatype delimiter = Delim (mark: nat) (initial: nat) (opens: bool) (closes: bool)

datatype piece = Node inline | Run delimiter nat
type_synonym stack = "piece list"

cm_rule flank :: "tables \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "flank t a b \<longmapsto>\<^sub>r (\<not> whitespace t b \<and> (\<not> punctuation t b \<or> whitespace t a \<or> punctuation t a))"

cm_rule classify :: "tables \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> delimiter" where
  "classify t a c b n \<longmapsto>\<^sub>r (let l = flank t a b; r = flank t b a in
     Delim c n (l \<and> (c = glyph ''*'' \<or> \<not>r \<or> punctuation t a)) (r \<and> (c = glyph ''*'' \<or> \<not>l \<or> punctuation t b)))"

definition matches :: "delimiter \<Rightarrow> delimiter \<Rightarrow> bool" (infix "\<sim>\<^sub>d" 50) where
 "a \<sim>\<^sub>d b \<longleftrightarrow> opens a \<and> closes b \<and> mark a = mark b \<and>
    (\<not> (closes a \<or> opens b) \<or> (initial a + initial b) mod 3 \<noteq> 0 \<or>
      (initial a mod 3 = 0 \<and> initial b mod 3 = 0))"

fun literalPiece :: "piece \<Rightarrow> inline" where
 "literalPiece (Node v) = v"
| "literalPiece (Run d k) = Plain (replicate k (mark d))"

primrec nearest :: "stack \<Rightarrow> delimiter \<Rightarrow> inline list \<Rightarrow> (delimiter \<times> nat \<times> inline list \<times> stack) option" where
 "nearest [] b acc = None"
| "nearest (p#ps) b acc = (case p of
     Node x \<Rightarrow> nearest ps b (x#acc)
   | Run a k \<Rightarrow> if a \<sim>\<^sub>d b then Some (a,k,acc,ps)
        else nearest ps b (literalPiece p#acc))"

primrec closeRun :: "nat \<Rightarrow> delimiter \<Rightarrow> nat \<Rightarrow> stack \<Rightarrow> stack" where
 "closeRun 0 b k ps = ps"
| "closeRun (Suc n) b k ps = (case nearest ps b [] of None \<Rightarrow> Run b k#ps
   | Some (a,j,body,rest) \<Rightarrow>
     let strong = (j\<ge>2 \<and> k\<ge>2); w = (if strong then 2 else 1);
         tail = (if j>w then Run a (j-w)#rest else rest);
         reduced = Node (Emphasis strong body)#tail
     in if k>w then closeRun n b (k-w) reduced else reduced)"

fun reduce :: "stack \<Rightarrow> piece \<Rightarrow> stack" where
 "reduce ps (Node v) = Node v#ps"
| "reduce ps (Run d k) = (if closes d then closeRun k d k ps else Run d k#ps)"

cm_rule resolveRuns :: "stack \<Rightarrow> inline list" where
  "resolveRuns ps \<longmapsto>\<^sub>r rev (map literalPiece (foldl reduce [] (rev ps)))"

section \<open>Code spans\<close>

primrec seekTicks :: "glyphs \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> glyphs \<Rightarrow> glyphs reading" where
 "seekTicks [] w k acc = (if k=w then Some (rev (drop k acc),[]) else None)"
| "seekTicks (c#cs) w k acc =
    (if c=tick then seekTicks cs w (k+1) (c#acc)
     else if k=w then Some (rev (drop k acc),c#cs)
     else seekTicks cs w 0 ((if c=lf then sp else c)#acc))"

cm_rule padCode :: "glyphs \<Rightarrow> glyphs" where
  "padCode xs \<longmapsto>\<^sub>r (if at0 xs=sp \<and> last xs=sp \<and> list_ex (\<lambda>c. c\<noteq>sp) xs
    then butlast (tl xs) else xs)"
end
