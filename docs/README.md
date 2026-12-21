# CommonMark in Isabelle/HOL

The `Fresh_CommonMark` session defines a CommonMark relation in
[CM_Spec](../theories/fresh/CM_Spec.thy), an executable converter in
[CM_Convert](../theories/fresh/CM_Convert.thy), and the local tape machine
`cm_lbt` in [CM_Tape](../theories/fresh/CM_Tape.thy).
`CM_Agreement.commonmark_three_way` proves both the relation and machine
acceptance equivalent to `convert`, using one raw-input machine for every
finite Unicode scalar sequence and K = 46000000, including endmarkers.
This machine is separate from the production JVM and JavaScript converter;
its bound does not bound their memory use. The result relates formal
definitions and does not claim they uniquely formalize the normative prose.

Isabelle exports the production converter as
[FreshCommonMark.scala](../generated/code/FreshCommonMark.scala). The handwritten
[Main.scala](../cli/Main.scala) handles the UTF-8 CLI boundary; the browser
uses the same export. Unicode data from `cli/Unicode.txt` is embedded at proof
build time, not loaded by the CLI at runtime. Both the build and the JAR are
independent of Lean. No bytecode image, Markdown library or test oracle is loaded.

## Run and rebuild

Run all commands from the repository root. Use Isabelle2025-2, its bundled
Scala 3.3.4, Java 21 and Python 3. The [ROOT](../ROOT) file defines the sessions.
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
Tree mode shows the parsed document. Batch mode uses one Base64 document per
line. `--check` validates the emitted document with an executable derivation
checker proved sound against the fresh relational stage judgments. The optional
paper target requires Typst and Isabelle/Typst.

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

The following notation and legacy proof guide describe the earlier grammar
and LBATG development, not the fresh production converter. The snippets use
Unicode display approximations of the portable Isabelle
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

In the legacy development, `grammar_result` characterizes the result of the typed flow by extraction
followed by tree construction with the extracted keys. `parse_total` shows
that evaluation of the document grammar always yields a document. The
option failure branch of `parse` is thus unreachable. The input length
bounds scanning, the delimiter width bounds reduction, and block descent
uses twice the scalar count plus one. These bounds are part of the HOL
definitions. Totality does not prove that each bound suffices for a separate
unbounded semantics. JVM resources can also limit very deep nesting.

[check.py](../test/check.py) verifies the corpus digest and compares exact
HTML bytes for all 652 inputs. [Check.scala](../test/Check.scala) compares the legacy document
machine with the direct grammar, including encoded outputs, syntax forests
and ordered definition tapes. It also checks the normalization machine.
The suite includes six extra document cases and ten long inputs.
See [results.txt](results.txt). These tests do not verify the Scala compiler
or establish equivalence to the prose specification on every input.

Run `make paper` to rebuild the [full article and appendices](../README.md#paper).
Run `make notation` to typeset [notation.typ](notation.typ) as `build/notation.pdf`.
Appendix A also presents the checked Isabelle statements beside the mathematical guide.

## Linearly bounded attributed transducer grammars

[LBATG](../theories/lbatg/core/LBATG.thy) uses finite binary trees as inherited
attributes and bit strings as synthesized outputs. An attribute expression
`expL` can project or pair trees, branch on a test and iterate a step.
The indexed evaluation relation bounds the input, result and intermediate
trees. Each pass and stream carries a closed expression and a natural coefficient.

| Production | Derivation on attribute x | Workspace factor |
|---|---|---|
| `PassG p c g` | Evaluate p within c times the size of x, then derive the output of g on the result | `max (widthL p) (widthG g) * c` |
| `StreamG p c` | Repeatedly evaluate p under one budget fixed by x. A leaf stops and a bit paired with a residual tree continues | `widthL p * c` |
| `DrainG` | Emit the prefix code of the complete inherited tree | `1` |

The size of a tree is the length of its prefix code. Both stages of a pass
reuse the same columns. The result of the first evaluation fits its budget,
which bounds the input to the continuation. A stream may emit more bits
than the number of columns. Its output is write-only.

### Conditions on inputs

Given a predicate R on output words, `requiresG g R` computes a predicate
on inherited trees by structural recursion. Each pass requires a bounded
evaluation whose result satisfies the next condition. The final stream
requires a finite trace satisfying R. Theorem `requiresG_iff` proves this
condition equivalent to existence of a successful derivation satisfying R.
For CommonMark, `commonmark_conditions` identifies it with R applied to
the encoded HTML on every input over the chosen finite alphabet.
[Evaluate_G](../theories/productions/Evaluate_G.thy) implements bounded
evaluation. The depth limit covers nested expressions and iterations.
The tree budget is checked separately at each operation. By `conditionsG_iff`,
the predicate holds exactly when some depth yields a word satisfying R.
A single `None` result leaves termination undecided.

### From a derivation to a transducer

`compileG` recursively sequences the tree compiler and the streaming loop.
`compileG_correct` proves that every finite derivation runs with the stated
capacity. `runG` supplies a one-head LBT with program `compileG g`, finite
control `stackStates (statesS (compileG g))` and tape length
`1 + scaleG S g * (n + 1)`. Determinism of halting runs gives
`derivesG_unique`. Totality on an input domain is a separate obligation.

`realizesG P A g F` requires a derivation of F x from A x for every x
satisfying P. [Composition_G](../theories/productions/Composition_G.thy)
pairs each expression with its coefficient. The predicate `implementsG`
checks its behavior on the specified domain. The rule `composeG` combines
a certified expression with a continuation when its domain is preserved.
The derived operations include pairing, sequencing, mapping, appending
lists and accumulating the fragments produced by a state transition.
[LBATG_Transducer](../theories/productions/LBATG_Transducer.thy) proves
`LBATG_to_LBT` without importing CommonMark. For any finite alphabet S
and fixed per-letter encoding e, `source_boundG` bounds the encoded word
by `(1 + letterWidthG S e) * (1 + length xs)`. Multiplying by `widthG g`
yields a single workspace coefficient for all words. The finite rows,
control set and coefficient are fixed before the input is quantified.

### Running a closed grammar

The LBATG and LBATG_Productions sessions build independently of CommonMark.
[Transition_Table](../theories/lbatg/core/Transition_Table.thy) enumerates program
positions, sweep phases and columns. `rowsG_set` proves coverage and agreement
with the local machine. [Execute_G](../theories/productions/Execute_G.thy)
evaluates a table with `runTableG` or applies each local transition on demand
with `runLocalG`. Both take a step limit and return an optional bit string.
Theorem `runLocalG_eq_table` proves equality for every grammar, input and
step limit, including unsuccessful runs. An exhausted limit with pending steps or a blocked nonfinal state gives
`None`. For every successful derivation a sufficient limit exists.
`evaluateG_to_table` transfers any successful grammar evaluation to a table
run. The depth limit and machine step limit may differ. The build compares
all three evaluators on single bits and compares the local machine with
the grammar on six line-ending inputs.

### CommonMark instance

[CommonMark_LBATG](../theories/lbatg/CommonMark_LBATG.thy) first normalizes
the input. [Attribute_Grammar](../theories/productions/Attribute_Grammar.thy)
provides literal matching, ordered dispatch and a scan with a reversed
accumulator. [Normalization_G](../theories/lbatg/Normalization_G.thy)
instantiates the scan with a one-bit state for carriage returns.
`normalizeG_closed` proves Unicode membership and idempotence.
[Lexical_G](../theories/proof/Lexical_G.thy) compiles the six forms of
`pattern` to tree expressions. The proof of `patternG_eval` covers every
input, including empty matches under repetition. Successful matches return
tagged suffixes. The failing arm of an ordered choice leaves the original
input for the next arm. `C_readP` uses this compiler in the block proofs.

[Initial_G](../theories/lbatg/Initial_G.thy) tags each normalized character
and adds a distinct end marker. Its row scan closes the final unfinished
row and initializes the block store and empty output. The input encoding
uses `binaryCodeL`. Each Unicode code point requires at most 85 tree bits.

On the normalized domain, `documentG` extracts blocks and the ordered
definition tape, then maps the inline builder with shared keys over the
blocks. The proof uses the block and scanner refinements to obtain one
word transition. The expression `accumulateG` saves the new store and
appends the syntax cells for that step. The document loop stops when
the transition returns a leaf.

[Shared_G](../theories/productions/Shared_G.thy) implements equality of
two lists and ordered lookup by a loop that retains the search key.
[Reference_G](../theories/proof/Reference_G.thy) uses nested comparison
for character codes and labels. The first definition wins. A missing key
returns an empty destination and title.
[Escaping_G](../theories/proof/Escaping_G.thy) expands each character
and concatenates the resulting lists. The output stream uses these operations
on individual fragments. The standalone grammars terminate with `DrainG`.

[Output_G](../theories/lbatg/Output_G.thy) converts the rendering plan to
literal bits and requests for shared definition fields. Prefixing a key
with 4 selects the URI and 5 selects the title. Each definition contributes
two entries in source order. The last literal emits the terminating zero.
The expression `chunkStepG` refills an empty buffer, skips empty fragments
and emits one bit from a nonempty buffer. `chunksGrammarG_correct` proves
the complete trace with a budget of 12 times the prepared tree size.

`compileCommonMarkG letters r` returns the program, workspace coefficient
and transition rows. Its input `r` contains a word transition, a plan
builder, their coefficients and a frame bound. `certifiedG_exists` proves
that such rules exist for each dictionary environment. `commonmark_LBATG`
uses the same rules for all finite source alphabets. `commonmark_finite_LBT`
then applies `LBATG_to_LBT` with the injective code `symbolL S`.
The Unicode result follows by taking S to be `{..1114111}`.
The existence proof does not extract the local programs from dictionaries.

The legacy Scala entry point uses `lbHtml_plan` to compile block events to
rendering commands and interpret them with the shared reference tape.
`lbHtml_code` proves equality to the reference HTML function. The corpus
tests compare the command plan with direct rendering. The theorem
`lbHtml_table_iff` characterizes its output by acceptance of the encoded
word in the compiled table for any certified instance. The Isabelle build
executes small closed grammars separately.

## CommonMark to HTML on a linearly bounded tape

The legacy theorem in [CommonMark_LBATG.thy](../theories/lbatg/CommonMark_LBATG.thy) has no premises.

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
3. `prepare_correctG` replaces each reference field with a tagged request.
   Each definition contributes its payload once. `piece_boundG` bounds
   each refill by the size of the remaining commands and shared tape.
4. `stream_chunksG` proves the output trace with one budget for all
   refills. `compileCommonMarkG_correct` transfers it to finite rows
   and states the size of the final work tape.

The streaming program `chunkStepG` sends one pending bit per step. When the
buffer is empty it refills it from the next command, looking up a reference
key in the shared definitions. `piece_boundG` bounds each refill by the
remaining commands and definitions, which never grow, so the work tape stays
linear while the output may be quadratic.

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
- The grammar passes the encoded document to the plan builder, then passes
  the prepared commands to `chunksGrammarG`. Only one fragment is buffered
  while the output stream advances.

### Proof map

| Layer | Main content |
|---|---|
| [Space_Analysis](../theories/space/Space_Analysis.thy), [Block_Encoding](../theories/space/Block_Encoding.thy) | Finite alphabets, compressed brackets, delimiter runs and block stack budgets |
| [Document_Machine](../theories/space/Document_Machine.thy), [Word_Machine](../theories/space/Word_Machine.thy) | Representation invariants, progress and recovery of the typed document |
| [Linear_Tape](../theories/space/Linear_Tape.thy), [Stack_Machine](../theories/lbatg/core/Stack_Machine.thy) | One-head machine, four bit tracks, finite control and terminal configurations |
| [Tree_Programs](../theories/lbatg/core/Tree_Programs.thy) | First-order operations, iteration, compiler and workspace accounting |
| [Document_Program](../theories/machine/Document_Program.thy), [Block_Program](../theories/machine/Block_Program.thy), [Emphasis_Program](../theories/machine/Emphasis_Program.thy) | Encoding input, switching phases and reducing delimiter runs |
| [Wire](../theories/proof/Wire.thy), [Block_State](../theories/proof/Block_State.thy) | Typed codes, composition rules and live block state |
| [Block_Rules](../theories/proof/Block_Rules.thy), [Inline_Rules](../theories/proof/Inline_Rules.thy) | Concrete implementations of the two local grammar steps |
| [Classical_CommonMark](../theories/machine/Classical_CommonMark.thy) | Composition of parsing and a bounded output program |
| [HTML_Renderer](../theories/proof/HTML_Renderer.thy) | Rendering commands and bounds on alternative plans |
| [Output_G](../theories/lbatg/Output_G.thy) | Shared reference fields and bounded bit emission |
| [CommonMark_Classical](../theories/proof/CommonMark_Classical.thy) | Parser closure proofs |
| [LBATG_Transducer](../theories/productions/LBATG_Transducer.thy) | General finite-table contract and reduction from grammar realizations |
| [Bounded_Stream](../theories/proof/Bounded_Stream.thy) | Specialization to the document machine's source encoding |
| [LBATG_Soundness](../theories/lbatg/LBATG_Soundness.thy), [CommonMark_LBATG](../theories/lbatg/CommonMark_LBATG.thy) | Structural compilation and unconditional HTML theorem |

`unicode_table` proves the syntax result for the whole Unicode range.
`document_bitsW` characterizes the output by evaluation of the typed
grammar. Input and document symbols use fixed injections on finite alphabets.
The existence proof supplies no concrete table or JVM resource estimate.
The classical machine and LBATG theories check their main results for
open premises, local hypotheses and proof oracles throughout their dependencies.

SPDX-License-Identifier: GPL-3.0-or-later
