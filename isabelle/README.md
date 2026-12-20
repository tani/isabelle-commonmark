# CommonMark in Isabelle/HOL

This session implements the document transducer, its lower productions,
reference resolution and HTML serialization in HOL. Isabelle exports
[CommonMark.scala](generated/code/CommonMark.scala). The handwritten
[Main.scala](Main.scala) converts UTF-8, handles the CLI and loads four
immutable character dictionaries. Both the build and the JAR are independent
of Lean. No bytecode image, Markdown library or test oracle is loaded.

## Run and rebuild

Use Java 21. The default mode reads one document from stdin and emits UTF-8
HTML. The tree mode displays the unresolved syntax and the definition tape.
The batch protocol has one Base64 document per line.

```sh
printf '# *Hello*\n' | java -jar CommonMark-HOL.jar
printf '[仕様][s]\n\n[s]: /文書\n' | java -jar CommonMark-HOL.jar --tree
```

From this directory, use Isabelle2025-2, its bundled Scala 3.3.4, a JDK
and Python 3. The parent directory holds LICENSE, licenses/ and test/.
Only the first step requires Isabelle when working from the checked-in export.

```sh
isabelle build -o parallel_proofs=0 -c -e -D .
export SCALA_HOME="$(isabelle getenv -b SCALA_HOME)"
python3 package.py
python3 check.py java -Xmx640m -jar CommonMark-HOL.jar
python3 check_document.py
python3 check_tape.py
python3 stress.py
python3 bench.py
```

The Scala compiler uses brace syntax with `-no-indent`. Compilation directly
to a JAR preserves case-sensitive class names on macOS. The source is the
unchanged Isabelle export. If desired, regenerate Unicode.txt with
`python3 unicode_data.py /path/to/ucd` using Unicode 15.1 UnicodeData.txt,
CaseFolding.txt and Python's html.entities. The script checks input digests.
The four sorted groups contain space ranges, punctuation/symbol ranges,
case-fold mappings, and HTML5 names encoded as base-128 keys. Each row
stores the group, inclusive key bounds and zero or more result scalars.

## Notation

The snippets use Unicode display approximations of the portable Isabelle
symbols stored in the theories.

```isabelle
production forest :: "Blocks ⊗ Tape" → Forest where
  "splitᵍ (bs, ds) in ⟨ds ⊳ Presence, bs⟩ ⊳ Each BuildTree"

production grammar :: Source → Syntax where
  "Normalize ⊳ Extract ⊳ ⟨π₂, forest⟩ ⊳ Document"

cm_rule tagName where
  "tagName ⟼ᵣ Test Alpha ⋄ StarP (Test AlNum ⊕ₗ charP 45)"
```

| Form | Reading |
|---|---|
| `f ⊳ g` | Feed the result of f to g |
| `⟨f,g⟩` | Apply both to the same input |
| `splitᵍ (x,y) in p` | Locally name the two projections in p |
| `Each f` | Process each block with a shared key environment |
| `p ⋄ q`, `p ⊕ₗ q`, `StarP p` | Lexical concatenation, prioritized choice and greedy repetition |
| `x ⊕ₚ y` | If x returns None, try y on the original input |
| `b ↝ x □ y` | Guarded alternatives, right associative |
| `a ∼ᵈ b` | Compatibility of two emphasis delimiter runs |

The upper `production` command expands projection binders, checks a closed
flow term and proves a typing judgement. At the lower level, `cm_rule`
registers a defining equation in `cm_rules` after checking concrete
first-order attribute types. Lexical patterns have their own datatype.
Recursive productions use HOL's `primrec` and `fun` packages. This is a
shallow embedding for attributed rules. The signature check does not
restrict every HOL expression in a rule body to a finite opcode set.

| Theory | Role |
|---|---|
| Rule_Syntax, Transducer | Equational DSL, guarded branches, typed document productions |
| Scalars, Markup | Normalization, entities, parsing expressions, HTML and autolinks |
| References | Labels, balanced destinations, titles and ordered definitions |
| Openings, Leaves, Blocks | Tab stops, container paths, block precedence and list tightness |
| Emphasis, Inlines | Delimiter pairing, code spans, bracket scope and link epochs |
| Rendering | Reference substitution on typed trees and HTML serialization |
| CommonMark, Laws | Executable interpretation, total document result and composition laws |
| List_Equations | Proved tail-recursive code equations for list processing |
| Paper | LaTeX export of the document productions and typing rules |

## Scope of the results

`grammar_result` characterizes the result of the typed flow by extraction
followed by tree construction with the extracted keys. `parse_total` shows
that evaluation of the document grammar always yields a document. The
option failure branch of `parse` is thus unreachable. The input length
bounds scanning, the delimiter width bounds reduction, and block descent
uses twice the scalar count plus one. These bounds are part of the HOL
definitions. Totality does not prove that each bound suffices for a separate
unbounded semantics. JVM resources can also limit very deep nesting.

[check.py](check.py) sends only the 652 input strings to the JAR and
compares exact HTML bytes with CommonMark 0.31.2. The additional `--check`
compares the composed export with invoking its stages separately. Both use
the same grammar. [stress.py](stress.py) uses independently constructed long
inputs. See [results.txt](results.txt). The tests do not establish equivalence
on every possible input or verify the Scala compiler.

Run `pdflatex notation.tex` to typeset the mathematical overview.
The two fragments under generated/paper/ can be included directly using
amsmath and amssymb. The lower-level examples are condensed by hand.

## Space of the document transducer

Fix the four dictionaries $t$. The input size $n$ counts Unicode
scalars before normalization. The result is an ordered definition tape and
a forest of unresolved blocks and inlines. The grammar tests label presence
while parsing. An indirect link carries its key until reference resolution.
Substitution and HTML rendering fall outside the space theorem. Many uses of
one long destination can produce quadratic HTML.

### Main theorems

[CommonMark_Space.thy](CommonMark_Space.thy) contains the two end-to-end
statements. Both quantify over arbitrary inputs to the executable grammar.

* `commonmark_transduction` proves that the word machine reaches a halt.
  Every halting execution emits exactly `encodeDoc (parse t xs)`. The
  recovered document agrees with the typed production `grammar`.
* `commonmark_space` bounds every prefix of the unguarded execution.
  Let $u$ be its current store, $w$ the output written so far and
  $a$ any workspace described by `scratch_at t u`. Then

  $$
     \mathrm{cellsCM}(u)+|w|+\mathrm{work\_cells}(a)
       \le \mathrm{spaceK}(t)\,(n+1).
  $$

  `spaceK t = 2 * parseK t + scratchK t`. The first two terms pay for the
  current store and the entire output. The last term takes the maximum
  of the bounds for delimiter reduction and paragraph definition collection.
  The coefficients are deliberately loose and depend only on the fixed
  dictionaries. The term $n+1$ accounts for empty input.

`word_at` records applications of the generated `word_step`. The transition
has no budget argument. The cost-indexed `word_run` proves existence of a
bounded execution, and `word_live` transfers that bound to every reachable
store. `finite_tracks` and `finite_reduction_alphabet` establish finiteness
of the alphabets. Unary counters and self-delimiting fields account for
unbounded numbers and sequences. A finite choice of track layouts serves
as control.

### Proof structure

| Part | Invariant and principal theories |
|---|---|
| Input | `Linear_Tape` and `Space_Analysis` give a local normalization machine with $n+1$ tape cells. `Block_Input` and `Extraction_Space` bound the physical rows. |
| Containers | `Block_Stack` turns recursive calls into return instructions, saved siblings and unary gaps in the fuel. The unconsumed rows and definition tape occur once. `Block_Budget`, `Block_Code` and `Block_Decode` prove the live bound and executable left inverse. |
| Paragraphs and definitions | `Leaf_Work` charges accumulators and remaining rows. `Reference_Work` models every iteration of definition collection. `Definition_Budget` combines them, including restarts at setext candidates. `Ref_Decode` preserves duplicate definitions in order. |
| Block traversal | `Block_Events` emits a linear word of boundaries and payloads. `Event_Decode` and `Event_Work` recover the forest and bound the decoder stack. Only one inline scanner is live. |
| Brackets | `Bracket_Space` exhibits the quadratic size of expanded suffixes. `Bracket_Encoding` stores differences of position, piece height and epoch plus a flag. `Compact_Scan` reads at most two openers and reuses the untouched suffix of the code. |
| Delimiters | `Delimiter_Residues` shows that the initial width modulo three suffices during reduction. `Reduction_Space` and `Reduction_Code` charge residual widths, search, failed-search backup and pending pieces. `delimiter_budget` covers every prefix of the piece stack, including link bodies. |
| Composition | `Document_Run` and `Linear_Document` simulate the grammar over structured states. `Word_Machine` implements each transition on words and proves `bounded_grammar`. `Word_Space` lifts the bounds to arbitrary prefixes. `Syntax_Decode` proves `decodeDoc (encodeDoc d) = d` for all documents. |

### Execution and scope

[BoundedDoc.scala](generated/code/BoundedDoc.scala) is a separate Isabelle
export. [check_document.py](check_document.py) iterates `word_step` from
`word_start`, decodes the concatenated output and uses **that document**
for reference resolution and HTML rendering. It checks the word and the
recovered forest and tape against direct grammar evaluation. It also
compares HTML with the 652 expected byte strings. Re-encoding complete
stores costs time, so the ordinary CLI retains the direct grammar export.

The space model counts the stores at grammar transitions and the nested
tracks in `scratch_at`. The JVM heap and call stack are outside that model.
The two refinement sessions below account for individual tape instructions.

## Classical tape machine

[CommonMark_Classical.thy](Local/CommonMark_Classical.thy) proves
`unicode_table` with no premises. Fix the dictionaries $t$. There exist
a finite control set, a list of transition rows, an initial control and
a constant $K$ that work for every string over $\{0,\ldots,1114111\}$.
For an input of $n$ code points the tape has exactly $1+K(n+1)$ cells
in every reachable configuration, including when $n=0$. The machine
halts in the designated control and emits the encoded document
`parse t xs`. Every reachable configuration leads to this same halt.

The theorem `commonmark_table` generalizes this result to any finite
input alphabet. `unicode_LBT` and `commonmark_LBT` state the corresponding
results for the compiled stack machine. The proof uses the following
local implementations.

| Theorem | Operation |
| --- | --- |
| `initial_word_machine` | Read a word over any fixed finite input alphabet, normalize, split rows, construct the initial fuel and encoded block store. |
| `handover_classical` | Read a reachable terminal block store. Reverse the outer sibling sequence and ordered definitions, emit the definition word and prepare the event queue. |
| `activeResult_classical` | Execute the live block machine, including container entry and return, paragraphs, literals and reference collection. |
| `frontTick_classical` | Advance the inline scanner, including links, image labels, code spans, entities, autolinks and inline HTML. |
| `event_classical` | Process one event, including the initial scanner, its counters and the end-of-stream case. |
| `resolveRuns_classical` | Read a valid piece stack, calculate the delimiter residues, search for matches, construct emphasis nodes and materialize unmatched runs. |
| `finish_classical` | Extract a completed scanner's pieces, resolve runs and produce the corresponding syntax word. |

### Machine and representation

[Linear_Tape](Linear_Tape.thy) defines a deterministic one-head machine.
Each instruction reads and rewrites one cell, moves by at most one cell
and emits at most one output symbol. A reachable final configuration
must put the controller at `([],AtTop)`. This requirement excludes a
failed boundary move as the intended halt.

[Stack_Tape](LBT/Stack_Tape.thy) puts four bit stacks in parallel columns,
with one extra column to locate the first blank. Push and pop sweep a
track and return the head to the marked first cell. The control table of
a fixed program is finite by [Stack_Control](LBT/Stack_Control.thy) and
[Stack_Output](LBT/Stack_Output.thy). The finite set of legal controls
limits the residual programs that can occur. A branch can inspect only
the four top symbols, each drawn from zero, one and blank.

[Tree_Language](LBT/Tree_Language.thy) has identity, unit, two projections,
pairing, composition, a binary test and iteration. A leaf encodes as zero.
A pair encodes as one followed by the two prefix codes. The judgment
`builds P A B` quantifies over one fixed expression and one constant.
For every input satisfying `P`, the expression evaluates from `A x` to
`B x` with an evaluation budget proportional to the bit length of
`A x`. The derivation includes termination. The compiler accounts for
saved operands and intermediate stack usage in
[Tree_Compile](LBT/Tree_Compile.thy). Its theorem preserves any suffix
below the operand. [Tree_Classical](LBT/Tree_Classical.thy) connects this
judgment to the machine.

The input is a character-wise binary encoding with a single terminating
zero, as proved by `word_bitsL`. The initial tape holds exactly these bits
and blank padding with a left-end flag. Each alphabet is fixed before
the input is chosen. [Tree_Store](LBT/Tree_Store.thy) uses Hilbert choice
to select an injection on each finite alphabet. This suffices for an
existence theorem. It does not generate an executable transition table.
The output represents the ordered definition table and unresolved syntax
forest. The bit encoding is injective on the output alphabet.
`grammar_bits_iff` relates equality of output bits to the original
`evaluate t grammar` judgment for documents over that alphabet.

### How the proof closes the two local calls

[Wire_Base](Local/Wire_Base.thy) assigns a binary tree representation
`wire` to typed values. A judgment `C A f` abbreviates
`builds (λ_. True) A (λs. wire (f s))`. The method
[wire](Local/Wire_Auto.thy) applies proved closure lemmas to expressions.
Representations describe proof obligations. They add no operations to
the machine. [Wire_Loop](Local/Wire_Loop.thy) separates the decreasing
termination measure from a bound on live data that cannot increase
during a tail call.

* **Blocks.** [Wire_Decode](Local/Wire_Decode.thy) splits delimited
  words into the cursor, reference tape and suspended callers, and
  proves the return conversion on reachable results.
  [Wire_Fields](Local/Wire_Fields.thy) finds the end of a packed
  subtree by tracking the number of pending children. This lets a
  list accept a new item while keeping its other children packed.
  [Wire_Step](Local/Wire_Step.thy) composes the block rules.
  `builds_activeResultL` discharges the active block call.
* **Inlines.** [Wire_Read](Local/Wire_Read.thy) recovers the
  source suffix, the cursor and at most two recent openers.
  [Wire_Stack](Local/Wire_Stack.thy) cuts complete pieces from the
  encoded stack. [Wire_Front](Local/Wire_Front.thy) proves that the
  active prefix satisfies the invariants for emphasis resolution and
  implements `builds_frontTickL`. [Tree_Front](LBT/Tree_Front.thy)
  restores the older bracket records unchanged.

[Tree_Driver](LBT/Tree_Driver.thy) charges for the accumulated output
and the live store. [Classical_CommonMark](LBT/Classical_CommonMark.thy)
provides the composition theorem. [Finite_Transitions](Local/Finite_Transitions.thy)
proves equivalence on every reachable configuration when the transition
function is replaced by a lookup in a fixed list of rows. In
`tableComputesW` the finite table is chosen before the input. Its
output identifies precisely the document returned by `evaluate t grammar`.
The final session rejects open premises and proof oracles in
`builds_activeResultL`, `builds_frontTickL`, `unicode_LBT` and
`unicode_table`. The oracle check follows transitive dependencies.
To rerun this check from the Isabelle project directory with the two
parent sessions already built, use

```sh
isabelle build -o parallel_proofs=0 -d . -c CommonMark_Local
```

### Scope of the document result

The result concerns the executable HOL grammar and its unresolved
document. Reference substitution and HTML serialization are subsequent
operations. The Scala tests run the direct and word-level exports.
They check exact HTML against the official examples and compare the
two syntax encodings. No instruction table is extracted or benchmarked.
The existence theorem gives no JVM heap or running-time guarantee.

SPDX-License-Identifier: GPL-3.0-or-later
