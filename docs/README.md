# CommonMark in Isabelle/HOL

This project implements the document transducer, its lower productions,
reference resolution and HTML serialization in HOL. Isabelle exports
[CommonMark.scala](../generated/code/CommonMark.scala). The handwritten
[Main.scala](../cli/Main.scala) converts UTF-8, handles the CLI and loads four
immutable character dictionaries. Both the build and the JAR are independent
of Lean. No bytecode image, Markdown library or test oracle is loaded.

## Run and rebuild

Run all commands from the repository root. Use Isabelle2025-2, its bundled
Scala 3.3.4, Java 21 and Python 3. The [ROOT](../ROOT) file defines four sessions.
The first command checks proofs and refreshes the tracked Scala
exports. With standalone Scala 3.3.4, set `SCALA_HOME` and skip that command
to use the existing exports.

```sh
make proof
make browse
make jar
printf '# *Hello*\n' | java -jar build/CommonMark-HOL.jar
printf '[仕様][s]\n\n[s]: /文書\n' | java -jar build/CommonMark-HOL.jar --tree
make test
make bench
make paper
```

After `make browse`, open `build/pages/theories.html` to browse project
theories grouped by proof layer, with import links and highlighted source.
The [paper build](../README.md#paper) describes the required tools.

The default mode reads UTF-8 Markdown from stdin and emits UTF-8 HTML.
Tree mode shows the unresolved syntax and definition tape. Batch mode uses
one Base64 document per line. The optional paper target requires Typst and Isabelle/Typst.

To inspect the proofs without Make, run `isabelle build -o parallel_proofs=0 -e -D .`.
All local binaries and typesetting outputs go under `build/`.

The Scala compiler uses brace syntax with `-no-indent`. Compilation directly
to a JAR preserves case-sensitive class names on macOS. The source is the
unchanged Isabelle export. If desired, regenerate `cli/Unicode.txt` with
`python3 tools/unicode_data.py /path/to/ucd` using Unicode 15.1 UnicodeData.txt,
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
  "tagName ⟼ᵣ Test Alpha ⋄ (Test AlNum ⊕ₗ charP glyph ''-'')⁎"
```

| Form | Reading |
|---|---|
| `f ⊳ g` | Feed the result of f to g |
| `⟨f,g⟩` | Apply both to the same input |
| `splitᵍ (x,y) in p` | Locally name the two projections in p |
| `Each f` | Process each block with a shared key environment |
| `glyph ''*''`, `codes ''[]''` | A single terminal and a word, expanded to 42 and [91, 93] |
| `p⁎`, `p⁺`, `p^?` | Greedy repetition, one or more, optional occurrence |
| `p ⋄ q`, `p ⊕ₗ q` | Lexical sequencing and left-biased choice |
| `x ⊕ₚ y` | If x returns None, try y on the original input |
| `b ↝ x □ y` | Guarded alternatives, right associative |
| `a ∼ᵈ b` | Compatibility of two emphasis delimiter runs |

[Rule_Syntax](../theories/grammar/Rule_Syntax.thy) checks the literal
width and expands printable ASCII into HOL natural numbers at parse
time. Use `squote`, `dquote`, `slash` and `tick` for the quote marks,
backslash and backtick. The postfix forms bind more tightly than
sequencing, which binds more tightly than choice. They are scoped to
the lexical productions in [Markup](../theories/grammar/Markup.thy).
The optional operator is a superscript question mark in Isabelle.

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
| CommonMark | Executable interpretation and total document result |
| List_Equations | Proved tail-recursive code equations for list processing |
| Article | Isabelle/Typst extraction of the main result, productions and typing rules |

### Machine judgements

The subscript selects a relation. The left side of the turnstile
supplies its fixed parameters. In the following examples `t` denotes
dictionaries, `δ` a local table, `k` a budget and `w` emitted output.

| Judgement | HOL relation | Meaning |
|---|---|---|
| $t \vdash_B s \longrightarrow^* u$ | `block_run t s u` | Zero or more block steps |
| $k \vdash_R s \longrightarrow^* u$ | `red_steps k s u` | Delimiter reduction within the mass bound |
| $\delta \vdash_T s \longrightarrow^* u$ | `reachL δ s u` | Local tape reachability |
| $t \vdash_D k : s \Downarrow w$ | `runsCM t k s w` | Bounded document execution |
| $t \vdash_W k : s \Downarrow w$ | `word_run t k s w` | Bounded execution on encoded words |
| $k \vdash_S p : m \mathrel{-} w \rightarrow n$ | `execS k p m w n` | Stack bank changes from m to n, emitting w |
| $k \vdash_A p : x \Downarrow y$ | `actsL k p x y` | Silent action on the first stack |
| $k \vdash_E p : x \Downarrow y$ | `evalL k p x y` | Tree program evaluation |
| $k \vdash_H p : s \Downarrow w$ | `streamW k p s w` | Repeated tree evaluation emitting HTML bits |
| $P \vdash_L A \longmapsto B$ | `builds P A B` | A uniform linear-space program maps A to B on domain P |
| $A \vdash_C f$ | `C A f` | Compute f from encoding A, returning a structurally encoded result |

For example, $P \vdash_L A \longmapsto B$ unfolds to the following formula.
Here $\lVert x\rVert$ abbreviates `costL x`, the length of a tree's binary prefix code.

$$
\exists p,c.\ \forall x.\ P(x) \longrightarrow
  c\cdot\lVert A(x)\rVert \vdash_E p : A(x) \Downarrow B(x)
$$

The witnesses precede the input quantifier. One program and one
coefficient must serve every admissible input.

## Scope of the results

`grammar_result` characterizes the result of the typed flow by extraction
followed by tree construction with the extracted keys. `parse_total` shows
that evaluation of the document grammar always yields a document. The
option failure branch of `parse` is thus unreachable. The input length
bounds scanning, the delimiter width bounds reduction, and block descent
uses twice the scalar count plus one. These bounds are part of the HOL
definitions. Totality does not prove that each bound suffices for a separate
unbounded semantics. JVM resources can also limit very deep nesting.

[check.py](../test/check.py) verifies the corpus digest and compares exact
HTML bytes for all 652 inputs. The CLI checks the composed export against
its separate stages. [Check.scala](../test/Check.scala) compares the document
machine with the direct grammar, including encoded outputs, syntax forests
and ordered definition tapes. It also checks the normalization machine.
The suite includes six extra document cases and ten long inputs.
See [results.txt](results.txt). These tests do not verify the Scala compiler
or establish equivalence to the prose specification on every input.

Run `make paper` to rebuild the [full article and appendices](../README.md#paper).
Run `make notation` to typeset [notation.typ](notation.typ) as `build/notation.pdf`.
Appendix A also presents the checked Isabelle statements beside the mathematical guide.

## Linearly bounded attributed transducer grammars

[LBATG](../theories/lbatg/LBATG.thy) is a deterministic, tail-recursive
normal form. A nonterminal inherits a finite label and a zipper of cells.
The zipper consists of a reversed left list and a right list starting
at the focus. A derivation synthesizes an output word. Each step can
prepend one letter to a reversed accumulator but cannot inspect it.

| Expression | Interpretation |
|---|---|
| `StopG` | No production applies |
| `CallG p b m y` | Replace the focus by b, move by m, optionally emit y and tail-call p |
| `NameG q l r` | Select l if the inherited label equals q, otherwise r |
| `ReadG a l r` | Select l if the focus equals a, otherwise r |
| `GuardG q a l r` | Test both literals, sharing one fallback |

For example, `GuardG 0 True (CallG 1 False Stay (Some True)) StopG`
rewrites the focused bit to false, emits true and enters state 1 when
state 0 sees true. The three inference rules of `rewriteG` transfer
cells between the lists without copying or dropping them. An out-of-bounds
move has no successor. Only a terminal derivation in the designated
accepting state counts as a result. `advanceG_iff` equates finite derivations
with execution for some number of steps.

### What the typing theorem guarantees

`checksG` checks all branches against the three alphabets. `fitsG`
bounds the sum of the two list lengths by k n + c. The index is unchanged
by every rule, as proved by `resource_preservation`. The word interface
`typedG` also checks the entry label and requires the encoded input to
fit in 1 + k(n + 1) cells. This last premise is a universal arithmetic
obligation. `type_introG` discharges it by comparing k with the symbol encoding width.
The syntactic restriction to tail calls gives constant
continuation depth. A typed program can still run forever.

`lowerG` compiles the decision tree to a local transition. Conversely,
`quoteG` turns each finite table row into a guard and an action.
`LBATG_simulation` preserves every legal step and every finite run,
including blocked moves. The result holds for arbitrary finite control,
work and output alphabets. `LBATG_iff_table` specializes this correspondence
to total functions using the existing marked input, final state and binary
output conventions of `tableComputesW`. It makes no claim about converting
other Turing machine conventions to that particular external interface.

### CommonMark elaboration and evaluation

[CommonMark_LBATG](../theories/lbatg/CommonMark_LBATG.thy) gives a derived
production `pipelineG S p c r b`. Its two finite tree programs p and r
implement parsing and streaming. The scalar bounds c and b yield the
coefficient (widthL p + widthL r × b) × c × (1 + symbol_widthL S).
The grammar contains only literal attributes and the five constructors.
Labels of the stack compiler serve as opaque names. Rules can only test
them for equality.

The existing proof supplies the two programs existentially. HOL choice
selects these witnesses and an enumeration of the finite transition
relation during mathematical elaboration. The development does not print
or run the expanded CommonMark decision tree. The independently defined
`lbHtml` reads the unique decoded result of grammar derivations.
`lbHtml_code` proves its equality to the staged implementation. Isabelle
uses that equation for both Scala backends, avoiding enumeration and
keeping the executable cost independent of the table size. The syntax
for writing the readable front end remains a shallow embedding.

## CommonMark to HTML on a linearly bounded tape

The main theorem in [CommonMark_Classical.thy](../theories/proof/CommonMark_Classical.thy) has no premises.

```isabelle
theorem commonmark_to_html:
 "tableComputesW {..1114111} (λxs. htmlBitsW (html t xs))"
```

For fixed dictionaries `t`, the transition rows, initial control and
coefficient K are chosen once. Each input of n characters starts with its
binary representation and padding on a tape of 1 + K(n + 1) cells.
A single head reads and writes one cell and moves at most one position.
All reachable configurations preserve the tape size and alphabet. They
reach the same terminal configuration. Its output decodes uniquely by
`htmlBitsW_inj`. The output is append-only and separate from the tape.

### Why the work tape stays linear

A document can refer to the same n-character destination n times. The
resulting HTML can contain a quadratic number of characters. The proof
accounts separately for the work tape and the append-only output.

1. `compiled_correctH` proves that interpreting a sequence of commands
   gives exactly `render (resolveRefs d)`. The commands for indirect links
   carry keys. The ordered definition tape is shared.
2. `C_stackH` bounds both construction stacks. Each entry can retain two
   alternative renderings for image descriptions or tight lists. Charging
   their maximum bounds their combined size within a factor of two.
3. `next_traceH` proves that each call emits the next bit and leaves the
   correct remaining trace. `cap_nextH` bounds the pending fragment, the
   remaining commands and the shared definitions even during a refill.
4. `rendererW_proved` gives one program and one linear bound for **all**
   valid documents. `stream_outputW` and `build_pipeline` compose this
   program with parsing. `machine_table` supplies finite transition rows.

The output code uses a leading one for each list element and a final zero.
An integer k is represented by k repetitions of the bit pair 10 followed
by zero. The Scala CLI uses UTF-8 for transport.

### How the compiler proofs fit together

The [wire method](../theories/proof/Wire.thy) composes proofs of bounded
computability. For example, `("flank t", 2)` fixes the dictionary `t`
and asks Isabelle to derive a rule for two computed arguments. Given
proofs for `f` and `g`, the rule supplies one for `λs. flank t (f s) (g s)`.
The generator unfolds `flank_def` and calls the same tactic as an explicit
`by wire` proof. A missing premise stops the build. Recursive operations
that need a budget invariant still have explicit proofs.

Each intermediate representation carries a different proof obligation.

- The block and inline encodings bound the size of suspended parser states.
  [Word_Machine](../theories/space/Word_Machine.thy) proves that decoding
  recovers the original values. These left inverses also imply injectivity.
- Tree programs compose operations under one budget. The stack compiler
  accounts for traversal and temporary storage when trees become bits.
- The tape simulation implements the stack program with a single head.
  The finite table changes only how a transition is selected. The same
  `transfer_runW` lemma transports runs in both directions.
- The HTML proof passes the encoded document directly to the streaming
  suffix of `build_pipeline`. It does not run the standalone syntax-output
  machine first or allocate a work tape for the entire HTML string.

### Proof map

| Layer | Main content |
|---|---|
| [Space_Analysis](../theories/space/Space_Analysis.thy), [Block_Encoding](../theories/space/Block_Encoding.thy) | Finite alphabets, compressed brackets, delimiter runs and block stack budgets |
| [Document_Machine](../theories/space/Document_Machine.thy), [Word_Machine](../theories/space/Word_Machine.thy) | Representation invariants, progress and recovery of the typed document |
| [Linear_Tape](../theories/space/Linear_Tape.thy), [Stack_Machine](../theories/machine/Stack_Machine.thy) | One-head machine, four bit tracks, finite control and terminal configurations |
| [Tree_Programs](../theories/machine/Tree_Programs.thy) | First-order operations, iteration, compiler and workspace accounting |
| [Document_Program](../theories/machine/Document_Program.thy), [Block_Program](../theories/machine/Block_Program.thy), [Emphasis_Program](../theories/machine/Emphasis_Program.thy) | Encoding input, switching phases and reducing delimiter runs |
| [Wire](../theories/proof/Wire.thy), [Block_State](../theories/proof/Block_State.thy) | Typed codes, composition rules and live block state |
| [Block_Rules](../theories/proof/Block_Rules.thy), [Inline_Rules](../theories/proof/Inline_Rules.thy) | Concrete implementations of the two local grammar steps |
| [Classical_CommonMark](../theories/machine/Classical_CommonMark.thy) | Composition of parsing and a bounded output program |
| [HTML_Renderer](../theories/proof/HTML_Renderer.thy) | Rendering commands, reference lookup, bit emission and workspace bounds |
| [CommonMark_Classical](../theories/proof/CommonMark_Classical.thy) | Finite transition rows, streaming compiler and unconditional HTML theorem |

`unicode_table` proves the syntax result for the whole Unicode range.
`document_bitsW` characterizes the output by evaluation of the typed
grammar. Input and document symbols use fixed injections on finite alphabets.
The existence proof supplies no concrete table or JVM resource estimate.
The classical machine theory checks eight results, including the HTML theorem, for
open premises, local hypotheses and proof oracles throughout their dependencies.

SPDX-License-Identifier: GPL-3.0-or-later
