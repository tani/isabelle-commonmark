theory Blocks
imports Leaves
begin

text \<open>Assemble blocks from the inside out. Each recursive call returns the siblings it
  has collected, the updated definition tape and the remaining source rows.\<close>

section \<open>Synthesized attributes of a block sequence\<close>

text \<open>Keep consecutive list items together until the marker changes or the container
  ends.\<close>
datatype batch = Batch nat "nat option" bool "block list list"

text \<open>Retain completed blocks, the pending list and blank-line flags at one nesting
  level.\<close>
datatype siblings = Siblings (doneB: "block list") (pendingB: "batch option")
   (seenB: bool) (separated: bool) (gapB: bool)

text \<open>Start a fresh sibling sequence when descending into a container.\<close>
abbreviation emptyB where "emptyB \<equiv> Siblings [] None False False False"

text \<open>Commit the pending list before emitting the completed siblings.\<close>
cm_rule flushB :: "siblings \<Rightarrow> block list" where
  "flushB s \<longmapsto>\<^sub>r (case pendingB s of None \<Rightarrow> doneB s | Some (Batch c start tight items) \<Rightarrow>
    Listing start tight (rev items) # doneB s)"

text \<open>Test whether a gap separates nonempty siblings when deciding list tightness.\<close>
cm_rule separatedB where
  "separatedB s \<longmapsto>\<^sub>r (separated s \<or> (seenB s \<and> gapB s))"

text \<open>Append a leaf when present and close any preceding list.\<close>
cm_rule addB :: "siblings \<Rightarrow> block option \<Rightarrow> siblings" where
  "addB s v \<longmapsto>\<^sub>r Siblings (case v of None \<Rightarrow> flushB s | Some b \<Rightarrow> b#flushB s)
                 None True (separatedB s) False"

text \<open>Record a blank line so the next sibling can affect tightness.\<close>
cm_rule blankB where
  "blankB s \<longmapsto>\<^sub>r Siblings (doneB s) (pendingB s) (seenB s) (separated s) (seenB s)"

text \<open>Extend the current list or start a new batch when the marker changes.\<close>
cm_rule addItem :: "siblings \<Rightarrow> nat \<Rightarrow> nat option \<Rightarrow> siblings \<Rightarrow> siblings" where
  "addItem s d start child \<longmapsto>\<^sub>r
   (let bs = rev (flushB child); tight = (\<not> separated child);
        fresh = Siblings (flushB s) (Some (Batch d start tight [bs])) True (separatedB s) (gapB child)
    in case pendingB s of None \<Rightarrow> fresh | Some (Batch c k old items) \<Rightarrow>
       if c\<noteq>d then fresh else Siblings (doneB s)
         (Some (Batch d k (old \<and> \<not>gapB s \<and> tight) (bs#items))) True (separated s) (gapB child))"

section \<open>Inherited path, remaining lines, and the definition tape\<close>

text \<open>Carry siblings, accumulated definitions and unread lines between block decisions.\<close>
datatype cursorB = Cursor siblings tape linesCM

text \<open>Dispatch a non-container opener to its leaf parser.\<close>
cm_rule leaf :: "tables \<Rightarrow> pathCM \<Rightarrow> opener \<Rightarrow> line \<Rightarrow> tape \<Rightarrow> linesCM \<Rightarrow> leafResult" where
  "leaf t path opn l ds src \<longmapsto>\<^sub>r (case opn of
    RuleLine \<Rightarrow> (Some Thematic,ds,tl src)
  | Heading k txt \<Rightarrow> (Some (Header k txt),ds,tl src)
  | Literal kind \<Rightarrow> (let (b,ys) = literalLeaf path kind l src in (Some b,ds,ys))
  | _ \<Rightarrow> parseParagraph (tl src) t path ds [dropWhile white (content l)])"

text \<open>A step either consumes a physical line or enters a container after its
  marker. The first line of a child is already stripped by its parent.\<close>

text \<open>Parse siblings recursively, saving the parent context while reading a nested
  container.\<close>
primrec sequenceB :: "nat \<Rightarrow> tables \<Rightarrow> pathCM \<Rightarrow> line option \<Rightarrow> bool \<Rightarrow> cursorB \<Rightarrow> cursorB" where
 "sequenceB 0 t path firstLine emptyItem cur = cur"
| "sequenceB (Suc n) t path firstLine emptyItem cur =
   (case cur of Cursor s ds src \<Rightarrow> case src of [] \<Rightarrow> cur | x#xs \<Rightarrow>
     let (l,present) = (case firstLine of None \<Rightarrow> view path (Line 0 x) | Some p \<Rightarrow> (p,True))
     in if \<not>present then cur else
        case openLine t False True l of
          BlankLine \<Rightarrow> (if emptyItem \<and> firstLine=None then cur else
            sequenceB n t path None emptyItem (Cursor (blankB s) ds xs))
        | Quoted q \<Rightarrow> (case sequenceB n t (path@[QuoteFrame]) (Some q) False (Cursor emptyB ds src) of
            Cursor child env rest \<Rightarrow> sequenceB n t path None False
              (Cursor (addB s (Some (Quote (rev (flushB child))))) env rest))
        | Item d start w body \<Rightarrow>
           (case sequenceB n t (path@[ItemFrame w]) (Some body) (blank body) (Cursor emptyB ds src) of
              Cursor child env rest \<Rightarrow> sequenceB n t path None False (Cursor (addItem s d start child) env rest))
        | opn \<Rightarrow> (let (v,env,rest) = leaf t path opn l ds src
                  in sequenceB n t path None False (Cursor (addB s v) env rest)))"

text \<open>Split normalized input into top-level blocks and the ordered reference tape.\<close>
cm_rule extractBlocks :: "tables \<Rightarrow> glyphs \<Rightarrow> block list \<times> tape" where
  "extractBlocks t xs \<longmapsto>\<^sub>r (let src = splitGlyphs xs lf [] [];
    rows = (if xs=[] \<or> last xs=lf then butlast src else src)
   in case sequenceB (Suc (2 * length xs)) t [] None False (Cursor emptyB [] rows) of
      Cursor s ds rest \<Rightarrow> (rev (flushB s),rev ds))"
end
