theory Emphasis
imports References
begin

text \<open>Separate marker classification from matching. The scanner records runs, and
  reduction turns them into nested spans or literal characters.\<close>

section \<open>Scoped inline syntax and delimiter reduction\<close>

text \<open>Distinguish an explicit target from a key whose value will be looked up during
  rendering.\<close>
datatype address = Direct target | Indirect glyphs

text \<open>Parameterize span trees by address type so resolution can change links without
  changing structure.\<close>
datatype 'a spanNode = Plain glyphs | InlineCode glyphs | InlineHTML glyphs | Break bool
  | Emphasis bool "'a spanNode list" | Link bool 'a "'a spanNode list"

text \<open>Specialize a span to the addresses produced before reference resolution.\<close>
type_synonym inline = "address spanNode"

text \<open>The initial width participates in the multiple-of-three test even after
  part of the run has been consumed. Residual widths belong to the stack.\<close>

text \<open>Retain the original run length and flanking permissions for emphasis matching.\<close>
datatype delimiter = Delim (mark: nat) (initial: nat) (opens: bool) (closes: bool)

text \<open>Store either a completed span or the unconsumed part of a delimiter run.\<close>
datatype piece = Node inline | Run delimiter nat

text \<open>Keep pending pieces in scan order as a stack for delimiter reduction.\<close>
type_synonym stack = "piece list"

text \<open>Use adjacent punctuation and whitespace to decide whether a run can flank text.\<close>
cm_rule flank :: "tables \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "flank t a b \<longmapsto>\<^sub>r (\<not> whitespace t b \<and> (\<not> punctuation t b \<or> whitespace t a \<or> punctuation t a))"

text \<open>Compute opening and closing permissions for a marker run.\<close>
cm_rule classify :: "tables \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> delimiter" where
  "classify t a c b n \<longmapsto>\<^sub>r (let l = flank t a b; r = flank t b a in
     Delim c n (l \<and> (c = glyph ''*'' \<or> \<not>r \<or> punctuation t a)) (r \<and> (c = glyph ''*'' \<or> \<not>l \<or> punctuation t b)))"

text \<open>Test compatibility using the marker, flanking flags and original lengths.\<close>
definition matches :: "delimiter \<Rightarrow> delimiter \<Rightarrow> bool" (infix "\<sim>\<^sub>d" 50) where
 "a \<sim>\<^sub>d b \<longleftrightarrow> opens a \<and> closes b \<and> mark a = mark b \<and>
    (\<not> (closes a \<or> opens b) \<or> (initial a + initial b) mod 3 \<noteq> 0 \<or>
      (initial a mod 3 = 0 \<and> initial b mod 3 = 0))"

text \<open>Turn an unmatched run into text when no further pairing is possible.\<close>
fun literalPiece :: "piece \<Rightarrow> inline" where
 "literalPiece (Node v) = v"
| "literalPiece (Run d k) = Plain (replicate k (mark d))"

text \<open>Search backward for a matching opener while collecting the enclosed spans.\<close>
primrec nearest :: "stack \<Rightarrow> delimiter \<Rightarrow> inline list \<Rightarrow> (delimiter \<times> nat \<times> inline list \<times> stack) option" where
 "nearest [] b acc = None"
| "nearest (p#ps) b acc = (case p of
     Node x \<Rightarrow> nearest ps b (x#acc)
   | Run a k \<Rightarrow> if a \<sim>\<^sub>d b then Some (a,k,acc,ps)
        else nearest ps b (literalPiece p#acc))"

text \<open>Consume one or two markers per match and reconsider any residual run.\<close>
primrec closeRun :: "nat \<Rightarrow> delimiter \<Rightarrow> nat \<Rightarrow> stack \<Rightarrow> stack" where
 "closeRun 0 b k ps = ps"
| "closeRun (Suc n) b k ps = (case nearest ps b [] of None \<Rightarrow> Run b k#ps
   | Some (a,j,body,rest) \<Rightarrow>
     let strong = (j\<ge>2 \<and> k\<ge>2); w = (if strong then 2 else 1);
         tail = (if j>w then Run a (j-w)#rest else rest);
         reduced = Node (Emphasis strong body)#tail
     in if k>w then closeRun n b (k-w) reduced else reduced)"

text \<open>Incorporate a single piece into the stack of partially resolved emphasis.\<close>
fun reduce :: "stack \<Rightarrow> piece \<Rightarrow> stack" where
 "reduce ps (Node v) = Node v#ps"
| "reduce ps (Run d k) = (if closes d then closeRun k d k ps else Run d k#ps)"

text \<open>Finish delimiter reduction and return spans in document order.\<close>
cm_rule resolveRuns :: "stack \<Rightarrow> inline list" where
  "resolveRuns ps \<longmapsto>\<^sub>r rev (map literalPiece (foldl reduce [] (rev ps)))"

section \<open>Code spans\<close>

text \<open>Find a closing backtick run of the opening width, skipping runs of other lengths.\<close>
primrec seekTicks :: "glyphs \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> glyphs \<Rightarrow> glyphs reading" where
 "seekTicks [] w k acc = (if k=w then Some (rev (drop k acc),[]) else None)"
| "seekTicks (c#cs) w k acc =
    (if c=tick then seekTicks cs w (k+1) (c#acc)
     else if k=w then Some (rev (drop k acc),c#cs)
     else seekTicks cs w 0 ((if c=lf then sp else c)#acc))"

text \<open>Remove a single pair of padding spaces from a code span containing nonspace text.\<close>
cm_rule padCode :: "glyphs \<Rightarrow> glyphs" where
  "padCode xs \<longmapsto>\<^sub>r (if at0 xs=sp \<and> last xs=sp \<and> list_ex (\<lambda>c. c\<noteq>sp) xs
    then butlast (tl xs) else xs)"
end
