# Isabelle CommonMark: proof guide

The session `CommonMark` brings together three CommonMark 0.31.2 descriptions over
finite sequences of Unicode scalar values and the proof that they agree.
Each description is built from the normative prose, shared lexical data and
syntax-tree constructors only; block and inline decisions and rendering
traversals are not shared between them.

| Description | Theory | Content |
|---|---|---|
| `commonmark x y` | [Specification](../theories/spec/Specification.thy) | Relation composed of normalization, block recognition with ordered definitions, inline recognition and HTML serialization. Rule families cite the sections of the specification. It does not call the converter. |
| `convert x` | [Converter](../theories/convert/Converter.thy) | `parse_doc` scans lines with an explicit container stack, collects first definitions and scans inlines with bracket and delimiter stacks. `emit_doc` serializes the resolved tree. `convert = emit_doc ∘ parse_doc`. |
| `cm_lbt` | [Tape](../theories/tape/Tape.thy) | Fixed finite-control machine on one tape of fixed-alphabet cells, started from the endmarked raw input. It compiles to local `stepL` instructions of [Core](../theories/base/Core.thy), each emitting at most one scalar. |

## Main theorem

[Agreement](../theories/Agreement.thy) proves, without premises:

```isabelle
theorem commonmark_three_way:
  "∃M::cm_machine. ∃K C d::nat. proper M ∧ K = 46000000 ∧ factor M = K ∧
    finite_control (controls M) UNIV UNIV (local_table M) ∧
    finite (finite_table (controls M) UNIV (local_table M)) ∧
    (∀xs t. reachL (local_table M) (initial M xs) t ⟶
       alphabet_ok (controls M) UNIV UNIV t ∧ tape_size t = K * (length xs + 1)) ∧
    (∀xs. ∃m z. m ≤ C * (length xs + 1) ^ d ∧
       stepsL (local_table M) m (initial M xs) z ∧ control z = Accept ∧
       stepL (local_table M) z = None ∧ result z = convert xs) ∧
    (∀xs. computes M xs (convert xs)) ∧
    (∀xs ys. (commonmark xs ys ⟷ convert xs = ys) ∧
             (computes M xs ys ⟷ convert xs = ys))"
```

`M`, `K`, `C` and `d` are chosen before `xs` and `ys`. The reading is:

- **Existence and uniqueness.** `computes M xs (convert xs)` holds for every
  input: the machine halts in an accepting state with exactly that output.
  Determinism excludes any other accepted output. Hence there is exactly one `y`
  with `commonmark x y`.
- **Linear bound.** Every reachable configuration has `K * (length xs + 1)`
  cells, counting both endmarkers (so the empty input is covered). The write-only
  output stream is not counted. The constant is composed from the per-pass
  budgets in [Agreement](../theories/Agreement.thy): normalization, the block pass and the
  page pass reuse the same columns.
- **Finite control.** `finite_control` and `local_table_finite` give a finite
  table of local transitions over a finite alphabet.

### Polynomial time

The `C` and `d` of `commonmark_three_way` are fixed before the input. Starting
from `initial M xs`, the machine reaches `Accept` with output `convert xs`
in at most `C * (length xs + 1)^d` local steps. Each output scalar costs a
step even though the output stream is excluded from the space bound.

- [Script](../theories/tape/Script.thy) records a progress measure
  for each loop. Whenever its guard stays true, one track shrinks, one grows,
  or the sum of two track lengths shrinks. The machine does not test these
  measures. With `n` interior columns, at most `2*n + 1` iterations are
  possible, including a last iteration that may restore a failed scan.
- [Cost](../theories/tape/Cost.thy) adds costs in sequences, takes
  the maximum over finite branches and multiplies by the iteration bound
  at each loop. [Sweeps](../theories/tape/Sweeps.thy) counts
  `stepL` transitions: a push or pop takes `2*n + 3`.
- [Time](../theories/tape/Time.thy) includes initialization,
  normalization and acceptance. Its exponent is `1 + max 1 (nesting (body M))`:
  the outer power pays for sweeps. This bound need not be tight.

Supporting results:

| Stage | Statement |
|---|---|
| Normalization | CRLF/CR to LF, NUL replaced; input stays in the scalar domain |
| Blocks | Containers, leaf blocks, lazy continuation, list tightness; ordered link reference definitions |
| Inlines | Escapes, entities, code spans, emphasis (flanking, multiple-of-three), links, images, autolinks, raw HTML |
| Rendering | Text and attribute escaping, URL encoding, image alternative text |
| Reference lookup | The first definition in document order wins, even after the use |
| Tape passes | For each pass: representation invariant, termination, uniform cell bound |

Reference text is kept once on the tape and rescanned, so repeated uses of one
definition do not multiply the work tape; the output stream is write-only.

Limitations:

- Whether the formal specification faithfully captures the normative prose
  is a question for human review.
- The formal machine's time and space bounds do not apply to the exported
  JVM and JavaScript code.
- The Scala compiler, runtimes and browser are outside the proof.

## Lower bounds

[Lower_Bounds](../theories/lower/Lower_Bounds.thy) collects results about
implementations of `convert`. It depends on the converter and imports the
local step semantics from `Tape`. It can be checked independently of the
construction in `Agreement`. The [proof map](../theories/lower/README.md)
gives the assumptions of each computational model and the input families.

## Unicode data

Space and punctuation ranges, case-fold expansions and HTML5 entities come from
[cli/Unicode.txt](../cli/Unicode.txt). The proof sources embed rows as balanced
literal lookup data checked against the digest in
[test/Unicode.sha256](../test/Unicode.sha256), so the end theorem has no
dictionary premise. The same data is embedded in the Scala export; the CLI does
not read it at runtime. To regenerate it, run
`python3 tools/unicode_data.py /path/to/ucd` with Unicode 15.1 UnicodeData.txt,
CaseFolding.txt and Python's `html.entities`; the script checks input digests.
The four sorted groups are space ranges, punctuation/symbol ranges, case-fold
mappings and HTML5 names (base-128 keys). Each row stores the group, inclusive
key bounds and zero or more result scalars.

## Run and rebuild

| Session | Parent | Entry theories |
|---|---|---|
| `Base` | `HOL` | `Vocabulary`, `Core` |
| `Spec` | `Base` | `Specification` |
| `Convert` | `Base` | `Converter` |
| `Tape` | `Base` | `Tape`, `Render_Run`, `Time` |
| `CommonMark_Lower_Bounds` | `Convert` | `Lower_Bounds` (imports `Tape.Run` and `Tape.Sweeps`) |
| `Correspondence` | `Base` | `Equivalence` (directory `theories/match`; imports `Spec` and `Convert`) |
| `HTML` | `Tape` | `Token`, `Start` (directory `theories/proof/html`) |
| `Cuts` | `Tape` | `Head`, `Closing`, `Dest`, `Probe` (directory `theories/proof/cuts`) |
| `Lexing` | `Cuts` | `Budget`, `Scanning` (imports `HTML`; directory `theories/proof/lexing`) |
| `Frames` | `Lexing` | `Turns` (directory `theories/proof/frames`) |
| `Blocks` | `Frames` | `Packing`, `Pass` (directory `theories/proof/blocks`) |
| `Inlines` | `Frames` | `Space_Bound`, `Parsing` (directory `theories/proof/inlines`) |
| `Pages` | `Blocks` | `Assembly` (imports `Inlines`; directory `theories/proof/pages`) |
| `CommonMark` | `Pages` | `Derivation` (directly in `theories/proof`), `Agreement`, `Examples`, `Scala_Export` (imports `Spec`, `Convert`, `Correspondence`) |

Run `make lower` for the lower bounds alone. Build any branch with `isabelle build -d . SESSION`, for example
`isabelle build -d . Cuts`, `isabelle build -d . Blocks` or
`isabelle build -d . Pages`. Each proof family session builds its ancestors
first. Qualified names read, for example, `Frames.Turns`. `Spec`, `Convert` and
`Tape` depend only on `Base`, not on one another. `Correspondence` joins
`Spec` and `Convert`; the final session reuses the `Tape` heap and imports
the other sessions by qualified name. For example, `Spec.Specification`
identifies the specification from outside its session. `make paper` adds
`Paper` on top.

Run all commands from the repository root. Use Isabelle2025-2, its bundled
Scala 3.3.4, Java 21 and Python 3. The [ROOT](../ROOT) file defines the
`CommonMark` session. The first command checks proofs and refreshes the tracked Scala
export. With standalone Scala 3.3.4, set `SCALA_HOME` and skip it to use the
existing export.

```sh
make proof
make jar
printf '# *Hello*\n' | java -jar build/commonmark.jar
printf '[仕様][s]\n\n[s]: /文書\n' | java -jar build/commonmark.jar --tree
make test
make bench
make paper
```

To check the proofs without Make, run
`isabelle build -o parallel_proofs=0 -e -D .`. All local binaries and
typesetting outputs go under `build/`.

The default mode reads UTF-8 Markdown from stdin and writes UTF-8 HTML. Tree
mode prints the parsed document. Batch mode takes one Base64 document per line.
`--check` additionally validates the emitted document with an executable
derivation checker. The Scala compiler uses brace syntax with `-no-indent`;
compiling directly to a JAR preserves case-sensitive class names on macOS. The
source is the unchanged Isabelle export. No Markdown library or test oracle is
loaded.

The [paper build](../README.md#paper) lists the tools for `make paper` and
`make notation`; the notation guide is [notation.typ](notation.typ). The site
build (`make site-docs`, `make site`) is described in the
[README](../README.md#documentation-site-and-browser-demo).

## Tests

[check.py](../test/check.py) verifies the corpus digest in
[spec.sha256](../test/spec.sha256) and compares exact HTML bytes for the 652
examples of [spec.json](../test/spec.json), plus regression and long inputs,
on the generated converter. `make web-test` repeats the corpus check on the
Scala.js build. These tests do not verify the Scala compiler or establish equivalence
to the prose on every input. See [results.txt](results.txt).
