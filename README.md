# Ranked Transduction Grammars for Linear-Bounded Transducers

[**Grammar**](theories/rtg/grammar/Productions.thy) · [**Interpreter**](theories/rtg/interpreter) · [**Verification**](theories/rtg/verification) · [**Compiler theorem**](theories/rtg/complexity/Grammar_Resources.thy) · [**Squaring**](theories/rtg/examples/Squaring.thy) · [**Markdown**](theories/commonmark/grammar/Markdown.thy) · [**Lower bounds**](theories/commonmark/complexity/lower/README.md) · [**Proof guide**](docs/README.md) · [**Verification results**](docs/results.txt)

The project has three parts, each a stack of Isabelle sessions that builds without the later ones:

| Part | Sessions | Content |
|---|---|---|
| **I. LBT** | `LBT_Library`, `LBT` ([theories/library](theories/library), [theories/lbt](theories/lbt)) | Local finite-alphabet bounded transducers: configurations, execution, endmarked machines, space/time/output bounds, crossing sequences, splicing and averaging lower bounds; binary-word and semilinear libraries. Depends on HOL only. |
| **II. RTG** | `RTG`, `RTG_Trace`, `RTG_Examples` ([theories/rtg](theories/rtg)) | Ranked transduction grammars, their equations, certificates, a rank-checked interpreter, optional observations, the compiler to an LBT and its resource bounds; the word repetition example. Depends on `LBT`. |
| **III. CommonMark** | `CommonMark_Grammar`, `CommonMark`, `CommonMark_Upper`, `CommonMark_Lower`, `CommonMark_Classification`, `CommonMark_Export` ([theories/commonmark](theories/commonmark)) | The CommonMark 0.31.2 grammar, its certificate, executable converter, machine, upper and lower bounds, classification and Scala export. |

This Isabelle/HOL project develops a theory of **ranked transduction
grammars** for deterministic linear-bounded transducers. A grammar is a
scoped rulebook of nonterminals over atomic stack actions, with ranked
repetition and no recursive calls. Its equations determine the meaning of
each nonterminal. A **certificate** proves that every input has a derivation
whose maximum stack height fits the linear budget. For a certified grammar
over finite lanes and stack letters, `compile_grammar` constructs a deterministic
one-tape machine computing exactly the specified transduction.

For input length `n`, let `h` and `w` be the repetition depth and weight of the
expanded start phrase, and `K` the grammar's tape multiplier.

| Resource | Bound |
|---|---|
| Work cells, including endmarkers | `K * (n + 1)` |
| Output scalars | `w * (2*K*(n + 1))^h` |
| Local machine steps | `(2 + w) * ((2*K + 3)*(n + 1))^(h + 1)` |

The output is append-only. Sweeping the work tape costs time without
increasing the output length. The theorem is a sufficient condition, not a
characterization of all linear-bounded transducers.

Two instances are included:

- **Word repetition.** [`RTG_Examples.Squaring`](theories/rtg/examples/Squaring.thy) emits
  `n` copies of its input (`abc` → `abcabcabc`) with five rules and `K = 3`.
  The proof shows its repetition depth of two is minimal.
- **CommonMark 0.31.2.** The `markdown` grammar (`theories/commonmark/grammar`) has 20 nonterminals and
  `K = 46000000`. Every certified grammar for this transduction needs
  depth at least two (`rendering_depth_spec`); no matching upper bound on its
  minimum depth is claimed.

The CommonMark case study has a single source definition, the grammar
`markdown` ([Markdown](theories/commonmark/grammar/Markdown.thy), rulebook
`Markdown.markdown_rules`), and three views of it:

| View | Theory | Role |
|---|---|---|
| `commonmark :: source ⇒ html ⇒ bool` | [Denotation](theories/commonmark/grammar/Denotation.thy) | `commonmark = generates markdown`: the grammar's translation relation is the specification |
| `convert :: source ⇒ html` | [Agreement](theories/commonmark/Agreement.thy) | `convert xs = the (execute markdown xs)`, run by the rank-checked [interpreter](theories/rtg/interpreter) |
| `cm_lbt` | [CM_Machine](theories/commonmark/CM_Machine.thy) | `compile_grammar markdown`: deterministic local tape machine over the generic model of session `LBT` in [LBT_Machine](theories/lbt/LBT_Machine.thy), compiled from the expanded start phrase `Call (start_symbol markdown)`. The compiler is unchanged. |

[Agreement](theories/commonmark/Agreement.thy) proves `commonmark_agreement`
(`commonmark` iff `convert` iff `computesL (as_lbt cm_lbt)`) and combines it with the
certification and machine. `commonmark_equivalence`, `commonmark_convert`,
`commonmark_unique` and `commonmark_three_way` are retained.
`commonmark_three_way` has no premises. It provides one machine `M` and one
constant `K = 46000000`, both chosen before any input, such that for all
`x` and `y`:

- `commonmark x y ⟷ convert x = y`;
- `computes M x y ⟷ convert x = y`;
- there are constants `C` and `d`, also chosen before any input, such that for
  every `x` the machine reaches `Accept` with output `convert x` in
  `m ≤ C * (length x + 1)^d` local `stepL` transitions;
- `M` has finite control and alphabet, and every configuration reachable from
  the raw input layout has exactly `K * (length x + 1)` work-tape cells,
  including the two endmarkers. The HTML output is write-only and not counted.

### Interpreter and verification

The [interpreter](theories/rtg/interpreter) runs a grammar directly.
[Phrase_Evaluation](theories/rtg/interpreter/Phrase_Evaluation.thy) defines `evaluate B p s`,
which runs each loop for at most `2*B + 1` iterations. Rank progress is checked
only when the guard remains true. `evaluate_sound` (1, 2) and
`evaluate_complete` relate it to derivations; [Evaluator_Correctness](theories/rtg/interpreter/Evaluator_Correctness.thy)
and [Grammar_Execution](theories/rtg/interpreter/Grammar_Execution.thy) give
`execute_correct` and `execute_total` for certified grammars, and
[Optimized_Evaluation](theories/rtg/interpreter/Optimized_Evaluation.thy) proves
`optimized_execute_correct`, the variant used for code generation.
[Grammar_Trace](theories/rtg/interpreter/observation/Grammar_Trace.thy) records selected stack changes and production visits;
the CLI `--tree` and `--check` modes use the trace of the selected grammar,
not a standalone parser. [RTG](theories/rtg/RTG.thy) adds
`interpreter_compiler_agreement`.

The [verification](theories/rtg/verification) theories
(`Phrase_Contracts`, `Contract_Rules`, `Loop_Invariants`, `Grammar_Contracts`) give contracts
with `total_within` and `valid_phrase` and composition rules for proving
properties of rules, local invariants included, without unfolding the compiler.

### Rule notation

`make grammar` collects the Isabelle productions in `build/CommonMark.bnf`.
Start with the [document rule](theories/commonmark/certification/Declarative_CommonMark.thy)
and [tree shapes](theories/commonmark/syntax/Document_Syntax.thy), then follow
the block and inline rules down to character tests and HTML templates.
The [20 ranked productions](theories/commonmark/grammar/Markdown.thy) and
their stack operations are in the implementation appendix.

```isabelle
Escape ::= Backslash c:ascii_punct => Text(c)
render Emphasis(xs) ::= "<em>" render xs "</em>"
```

`declarative_commonmark` proves that the outputs of the declarative document
rule, after hiding the intermediate tree, are exactly `commonmark`. The
[notation guide](docs/README.md#rule-notation) explains how the macros define
the types, recognizers and rendering equations used by the proofs.

### Source grammar

A grammar `Grammar multiplier raw_lane raw_code start_symbol productions` is
`well_formed` iff `3 ≤ multiplier`, `raw_code` is injective, the rulebook is
`scoped` and the start symbol is defined. The session `RTG` takes raw
words over the input alphabet ([Denotational_Grammar](theories/rtg/grammar/Denotational_Grammar.thy)); there is no
token lane, decoder or mandatory initial normalization stage. A machine
starts from `Call (start_symbol G)` expanded as `start_phrase G`.

[Markdown](theories/commonmark/grammar/Markdown.thy) defines one transducer grammar
from raw Unicode scalars to HTML as a rulebook `markdown_rules` with 20
names, rooted at `Document`. The lexical rule comes first:
`Document → Call NormalizeInput ⋅ Call Content` and
`Content → Call Blocks ⋅ Call Page`. `Line_Tokens` and the lexical normalization
(`CommonMark_Grammar.Lexical_Pass`: CRLF, NUL, closing a final line) belong to the
`CommonMark_Grammar` session, not to `RTG`. Right-hand sides combine calls,
concatenation, alternatives, observations of the visible stack heads and
ranked repetition. The terminals are atomic actions (`Epsilon`, `Save`,
`DropTop`, `EmitScalar`) on the stack stores. Local scanner
[phrases](theories/rtg/grammar/Productions.thy) in `theories/commonmark/grammar` embed as
call-free rule syntax via `inline_rhs`.
[Rulebook_Equations](theories/rtg/grammar/Rulebook_Equations.thy) proves that the rules determine
a unique translation for each defined name, independent of the chosen
dependency order.
[Denotation](theories/commonmark/grammar/Denotation.thy) defines `commonmark = generates markdown`.
[Markdown_Certification](theories/commonmark/certification/Markdown_Certification.thy) proves
`markdown_certified` without importing the tape machine or interpreter.
For each input, `document_contract` combines a bounded outline, reference table
and page derivation. It requires no preselected output word. Only the witness
proofs refine that contract to identify specific HTML.
[CM_Machine](theories/commonmark/CM_Machine.thy) defines
`cm_lbt = compile_grammar markdown`.
[`grammar_resources`](theories/rtg/complexity/Grammar_Resources.thy) gives the compiled
machine's work space and polynomial step bound for any certified grammar
over finite tracks and letters.

### Lower bounds

[`commonmark_equivalence`](theories/commonmark/CommonMark.thy) identifies
`generates markdown` and `computesL (as_lbt cm_lbt)` with `commonmark`.
The [lower bounds](theories/commonmark/complexity/lower/README.md) therefore
apply to other machines realizing the specification, too. Repeated references
force quadratic output in the worst case.
Even on inputs with linear output, a single tape takes Ω(n√n) steps in the
worst case. A deterministic one-pass stream with append-only output needs Ω(n) bits before the
last input scalar. The session also proves two nonsemilinearity results for
the length relation and the Parikh image of a restricted inverse image.

Limitations:

- The time and space bounds describe the formal machine, not the production
  JVM or JavaScript converter.
- The theorem relates the grammar, its interpreter and the machine. Their
  correspondence to the English [CommonMark specification](https://spec.commonmark.org/0.31.2/)
  rests on human review against the standard.
- Corpus agreement (the 652 examples of CommonMark 0.31.2) tests the exported
  code; it is not a proof and does not establish conformance on every input.
- The Scala compiler, JVM, JavaScript runtime and browser are not verified.

The Unicode data (space and punctuation ranges, case folding, HTML5 entities)
comes from the pinned [cli/Unicode.txt](cli/Unicode.txt) and is embedded in the
definitions; no dictionary is a premise of the theorem.

## Build and run

`make proof` checks the proof sessions. Parts I and II build without the
CommonMark sessions, each from its own ROOT:

```sh
isabelle build -d theories/library -D theories/lbt
isabelle build -d theories/library -d theories/lbt -D theories/rtg
```

`make migration` proves `migration_compatibility`
(`execute markdown xs = Some (old_convert xs)`) in
[test/migration/Migration.thy](test/migration/Migration.thy) against the revision
`b740eb27` extracted with `git archive`. To work on one CommonMark family, build it by
name, for example `isabelle build -d . Markdown` or `isabelle build -d . Frames`. See the
[session guide](docs/README.md#run-and-rebuild) for the other entry points.

Run commands from the repository root. Use Isabelle2025-2, Java 21, Scala 3.3.4
(bundled with Isabelle; set `SCALA_HOME` to use a standalone distribution with
the checked-in [export](generated/code/CommonMark.scala)) and Python 3.

```sh
make proof    # Check all sessions and refresh the Scala export
make lower    # Check just the CommonMark lower bounds and their dependencies
make jar      # Build the standalone CLI
make test     # Build the CLI and run the regression suite
make bench    # Time the CLI on the 652 specification examples
make migration # Check compatibility with the archived converter b740eb27
printf '# Hello\n' | java -jar build/commonmark.jar
```

The CLI and the browser demo use the same Isabelle export,
`generated/code/CommonMark.scala`. The proved `convert_code` equation runs
`optimized_evaluate` on the expanded grammar, with cached stack heights and
reversed output. It does not allocate the machine's padding, enumerate all
possible observations or construct a trace. The CLI reads UTF-8 from stdin and also
accepts `--batch` (one Base64 document per line), `--tree` (print the
document recovered from the selected grammar's trace) and `--check`. The last validates
the result against the source using the
[derivation checker](theories/commonmark) (`Derivation_Checker.thy`, `check_derivation_iff`).

## Paper

Install Typst 0.14.2 on PATH alongside Isabelle2025-2 and Python 3.
Run `make typst-setup` once to download and register the pinned
[Isabelle/Typst](https://github.com/tani/isabelle-typst) component in the
Isabelle user directory. Skip setup if v0.5 is already registered.

`make paper` checks the project sessions and `CommonMark_Paper`, extracts
statements in [Article.thy](paper/Article.thy) and compiles the
[article](paper/main.typ) (Part I linear-bounded transducers, Part II grammars, Part III CommonMark) and [appendices](paper/generate.py) to PDF and web
formats. The outputs are `build/paper.pdf`, `build/paper.zip` (editable Typst
project) and `build/book/output/document/index.html`. To check the source
fingerprint, run `sha256sum -c build/book/output/document/SHA256SUMS` from the
repository root. `make notation` typesets the short [notation guide](docs/notation.typ).

## Documentation site and browser demo

Use Isabelle2025-2, Python 3, Typst 0.14.2, Isabelle/Typst v0.5, Pandoc 3.1+,
JDK 21, Scala CLI 1.9.1 and Node.js 24 on a case-sensitive filesystem.
[web/site.py](web/site.py) uses Pandoc to convert the two Markdown guides to
Typst and assembles the pages with the paper.

Run `make site-docs` for the documents alone. `make site` also builds the
Scala.js demo and runs its tests (`make web-test` runs the tests alone).

    make site
    python3 -m http.server 8000 --directory build/pages

Open the documentation at `http://localhost:8000/` and choose **Demo**. The
Scala.js worker runs the same export, with the embedded Unicode data, as the
JVM driver. The test checks the corpus digest and all 652 HTML strings before
publication. The interactive demo limits input to 16,000 code points and
aborts slow requests after 12 seconds. Preview copies only inert formatting
elements. The HTML tab shows the unmodified result, which may contain untrusted
markup.

The [Pages workflow](.github/workflows/pages.yml) is restricted to public
visibility on the main branch of tani/isabelle-commonmark. It runs on pushes
to main, the transition to public visibility and manual dispatch. It rechecks
visibility and the branch tip before deployment. It never changes repository
visibility. Once public, select **Settings → Pages → Build and deployment →
Source → GitHub Actions**. If Pages was disabled at the time of the visibility
change, run **CommonMark documentation and demo** manually on main after enabling Pages.

## Source map

| Directory | Session | Contents |
|---|---|---|
| [theories/library](theories/library) | `LBT_Library` | `Binary_Words`, `Semilinear` |
| [theories/lbt](theories/lbt) | `LBT` | `LBT_Machine`, `LBT_Configuration`, `LBT_Execution`, `Transduction`, `LBT_Resources`, `Crossing_Sequences`, `Splicing`, `Crossing_Counting`, `LBT` |
| [theories/rtg](theories/rtg) | `RTG` | Entry theory `RTG` (adds `interpreter_compiler_agreement`). `grammar`: `Stack_Attributes`, `Productions`, `Rulebook_Equations`, `Translation_Uniqueness`, `Bounded_Derivations`, `Denotational_Grammar`, `Phrase_Semantics`, `Grammar_Certification`; [`interpreter`](theories/rtg/interpreter): `Phrase_Evaluation`, `Evaluator_Correctness`, `Well_Formedness_Code`, `Grammar_Execution`, `Optimized_Evaluation`; [`verification`](theories/rtg/verification): `Phrase_Contracts`, `Contract_Rules`, `Loop_Invariants`, `Grammar_Contracts`; `compiler`: compilation to tape programs and sweeps; `complexity`: `Grammar_Time_Profile`, `Script_Cost`, `Script_Time`, `Grammar_Resources` |
| [theories/rtg/interpreter/observation](theories/rtg/interpreter/observation) | `RTG_Trace` | `Grammar_Trace`: stage visits, selective logging, erasure and replay |
| [theories/rtg/examples](theories/rtg/examples) | `RTG_Examples` | `Squaring` (`K = 3`), `Interpreter_Checks` |
| [theories/commonmark/unicode](theories/commonmark/unicode), [syntax](theories/commonmark/syntax) | `CommonMark_Syntax` | Scalars, UTF-16, pinned Unicode rows, document syntax and vocabulary |
| [theories/commonmark/grammar](theories/commonmark/grammar) | `CommonMark_Grammar` | `Markdown` (rulebook), `Denotation` (`commonmark = generates markdown`) and common utilities; subfolders `lexical`, `blocks`, `inlines`, `rendering` hold the tokens, lexical normalization and scanner phrases |
| [theories/commonmark/certification](theories/commonmark/certification) | `CommonMark_Attributes`, `CommonMark_Lookahead`, `CommonMark_HTML`, `CommonMark_Cuts`, `CommonMark_Lexical`, `CommonMark_Frames`, `CommonMark_Blocks`, `CommonMark_Inlines`, `CommonMark_Rendering` | Proof-only certification (`Markdown_Certification`: `markdown_derives`, `markdown_derivation`, `markdown_certified`); families `html`, `cuts`, `lexical`, `frames`, `blocks`, `inlines`, `rendering`; local proof vocabulary in `attributes` and `lookahead` |
| [theories/commonmark](theories/commonmark) | `CommonMark` | `Declarative_CommonMark`, `Agreement`, `CM_Machine`, `Render_Run`, `CommonMark`, `Observation` (tree recovery), `Derivation_Checker` (derivation checker) |
| [theories/commonmark/complexity/upper](theories/commonmark/complexity/upper) | `CommonMark_Upper` | `Upper_Bounds` |
| [theories/commonmark/complexity/lower](theories/commonmark/complexity/lower/README.md) | `CommonMark_Lower` | Output growth, streaming space, single-tape time and nonsemilinearity (`witnesses`, `language`, `tape`) |
| [theories/commonmark/complexity/classification](theories/commonmark/complexity/classification) | `CommonMark_Classification` | `Classification`, `Dependency_Audit` |
| [theories/commonmark/export](theories/commonmark/export) | `CommonMark_Export` | `Scala_Export` |
| [cli](cli) | | UTF-8 Scala driver and pinned Unicode data |
| [test](test) | | Pinned specification examples and regression checks; [migration](test/migration) compares with archived `b740eb27` |
| [tools](tools) | | JAR packaging, benchmarking and Unicode data generation |
| [generated](generated) | | Scala export from Isabelle |
| [web](web) | | Demo, documentation site generator and browser tests |
| [paper](paper) | | Article (three parts) and appendix generator |
| [docs](docs) | | Proof guide, notation and results |

## License

[GPL-3.0-or-later](LICENSE). See [NOTICE](NOTICE) and [third-party licenses](licenses).
The initial Isabelle development came from [tani/lean-commonmark](https://github.com/tani/lean-commonmark), commit `0a7cc1a`.
