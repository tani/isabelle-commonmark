# Ranked Transduction Grammars for Linear-Bounded Transducers

[**Grammar**](theories/grammar/Productions.thy) · [**Compiler theorem**](theories/tape/Resources.thy) · [**Squaring**](theories/tape/Squaring.thy) · [**Markdown**](theories/markdown/Markdown.thy) · [**Lower bounds**](theories/lower/README.md) · [**Proof guide**](docs/README.md) · [**Verification results**](docs/results.txt)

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

- **Word repetition.** [`Tape.Squaring`](theories/tape/Squaring.thy) emits
  `n` copies of its input (`abc` → `abcabcabc`) with five rules and `K = 3`.
  The proof shows its repetition depth of two is minimal.
- **CommonMark 0.31.2.** The `markdown` grammar has 20 nonterminals and
  `K = 46000000`. Every certified grammar for this transduction needs
  depth at least two (`rendering_depth`); no matching upper bound on its
  minimum depth is claimed.

The CommonMark case study has three independent descriptions:

| Description | Theory | Role |
|---|---|---|
| `commonmark :: source ⇒ html ⇒ bool` | [Specification](theories/spec/Specification.thy) | Relational specification: normalization, blocks, inlines and HTML serialization |
| `convert :: source ⇒ html` | [Converter](theories/convert/Converter.thy) | Executable parser (`parse_doc`) and serializer (`emit_doc`) |
| `cm_lbt` | [Machine](theories/Machine.thy) | `compile_grammar markdown`: deterministic local tape machine over the generic model in [Core](theories/base/Core.thy), compiled from the expanded start phrase `Call (start_symbol markdown)` |

[Agreement](theories/Agreement.thy) combines the specification, converter,
certification and machine.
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

### Source grammar

A grammar `Grammar multiplier raw_lane raw_code start_symbol productions` is
`well_formed` iff `3 ≤ multiplier`, `raw_code` is injective, the rulebook is
`scoped` and the start symbol is defined. The session `Grammar` takes raw
scalar words as input ([Input](theories/grammar/Input.thy)); there is no
token lane, decoder or mandatory initial normalization stage. A machine
starts from `Call (start_symbol G)` expanded as `start_phrase G`.

[Markdown](theories/markdown/Markdown.thy) defines one transducer grammar
from raw Unicode scalars to HTML as a rulebook `markdown_rules` with 20
names, rooted at `Document`. The lexical rule comes first:
`Document → Call NormalizeInput ⋅ Call Content` and
`Content → Call Blocks ⋅ Call Page`. `Tokens` and the lexical normalization
(`Markdown.Lexical`: CRLF, NUL, closing a final line) belong to the
`Markdown` session, not to `Grammar`. Right-hand sides combine calls,
concatenation, alternatives, observations of the visible stack heads and
ranked repetition. The terminals are atomic actions (`Epsilon`, `Save`,
`DropTop`, `EmitScalar`) on the stack stores. Local scanner
[phrases](theories/grammar/Productions.thy) in `theories/markdown` embed as
call-free rule syntax via `inline_rhs`.
[Equations](theories/grammar/Equations.thy) proves that the rules determine
a unique translation for each defined name, independent of the chosen
dependency order. `commonmark_rules` in
[Certification](theories/Certification.thy) characterizes the specification
directly by these equations, without expanding calls.

[Certification](theories/Certification.thy) proves `commonmark_derives_iff`
without importing the tape machine:

```isabelle
commonmark xs ys ⟷ (∃t. derives (markdown_space xs) (start_phrase markdown)
    (input_attributes markdown xs) ys t)
```

`markdown_certified` proves that every input has such a derivation within
the linear budget. [Machine](theories/Machine.thy) then defines
`cm_lbt = compile_grammar markdown`, which compiles the start symbol after
expansion.
[`grammar_resources`](theories/tape/Resources.thy) gives the compiled
machine's work space and polynomial step bound for any certified grammar
over finite tracks and letters.

### Lower bounds

The [lower-bound proofs](theories/lower/README.md) study the same converter
and local steps. Repeated references force quadratic output in the worst case.
Even on inputs with linear output, a single tape takes Ω(n√n) steps in the
worst case. A deterministic one-pass stream with append-only output needs Ω(n) bits before the
last input scalar. The session also proves two nonsemilinearity results for
the length relation and the Parikh image of a restricted inverse image.

Limitations:

- The time and space bounds describe the formal machine, not the production
  JVM or JavaScript converter.
- The theorem relates three formal definitions. Their correspondence to the
  [CommonMark specification](https://spec.commonmark.org/0.31.2/) requires human review.
- Corpus agreement (the 652 examples of CommonMark 0.31.2) tests the exported
  code; it does not establish conformance on every input.
- The Scala compiler, JVM, JavaScript runtime and browser are not verified.

The Unicode data (space and punctuation ranges, case folding, HTML5 entities)
comes from the pinned [cli/Unicode.txt](cli/Unicode.txt) and is embedded in the
definitions; no dictionary is a premise of the theorem.

## Build and run

`make proof` checks the proof sessions. To work on one family, build it by
name, for example `isabelle build -d . Spec` or `isabelle build -d . Frames`. See the
[session guide](docs/README.md#run-and-rebuild) for the other entry points.

Run commands from the repository root. Use Isabelle2025-2, Java 21, Scala 3.3.4
(bundled with Isabelle; set `SCALA_HOME` to use a standalone distribution with
the checked-in [export](generated/code/CommonMark.scala)) and Python 3.

```sh
make proof    # Check all sessions and refresh the Scala export
make lower    # Check just the lower bounds and their dependencies
make jar      # Build the standalone CLI
make test     # Build the CLI and run the regression suite
make bench    # Time the CLI on the 652 specification examples
printf '# Hello\n' | java -jar build/commonmark.jar
```

The CLI and the browser demo use the same Isabelle export,
`generated/code/CommonMark.scala`. The CLI reads UTF-8 from stdin and also
accepts `--batch` (one Base64 document per line), `--tree` (print the parsed
document) and `--check`. The last validates the tree and HTML against the
source using the [derivation checker](theories/proof/Derivation.thy).

## Paper

Install Typst 0.14.2 on PATH alongside Isabelle2025-2 and Python 3.
Run `make typst-setup` once to download and register the pinned
[Isabelle/Typst](https://github.com/tani/isabelle-typst) component in the
Isabelle user directory. Skip setup if v0.5 is already registered.

`make paper` checks the project sessions and `Paper`, extracts
statements in [Article.thy](paper/Article.thy) and compiles the
[article](paper/main.typ) and [appendices](paper/generate.py) to PDF and web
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

| Directory | Contents |
|---|---|
| [theories/base](theories/base) | Shared scalar words, syntax trees, lexical data and the generic tape model |
| [theories/spec](theories/spec) | Relational specification |
| [theories/convert](theories/convert) | Executable converter |
| [theories/grammar](theories/grammar) | Session `Grammar` (parent `Base`): `Attributes`, `Productions`, `Equations`, `Functionality`, `Composition`, `Input` (raw scalar words) |
| [theories/markdown](theories/markdown) | Session `Markdown` (parent `Grammar`): `Tokens`, `Lexical`, the CommonMark rulebook `Markdown` and the scanner phrases it uses |
| [theories/tape](theories/tape) | Session `Tape` (parent `Grammar`): compilation, profile, resources, the local tape machine bounds and the general example `Squaring` (`K = 3`) |
| [theories/lower](theories/lower/README.md) | Output growth, streaming space, single-tape time and nonsemilinearity |
| [theories/match](theories/match) | Session `Correspondence`: converter-specification matching proofs and `Equivalence` |
| [theories/proof](theories/proof) | Agreement proofs between the three descriptions; `Derivation` stays here (session `CommonMark`) |
| [theories/proof/html](theories/proof/html) | Session `HTML` (parent `Markdown`): `Token`, `Start` |
| [theories/proof/cuts](theories/proof/cuts) | Session `Cuts` (parent `Markdown`): `Head`, `Closing`, `Dest`, `Probe` |
| [theories/proof/lexing](theories/proof/lexing) | Session `Lexing` (parent `Cuts`, imports `HTML`): `Budget`, `Scanning` |
| [theories/proof/frames](theories/proof/frames) | Session `Frames` (parent `Lexing`): `Turns` |
| [theories/proof/blocks](theories/proof/blocks) | Session `Blocks` (parent `Frames`): `Packing`, `Pass` |
| [theories/proof/inlines](theories/proof/inlines) | Session `Inlines` (parent `Frames`): `Space_Bound`, `Parsing` |
| [theories/proof/pages](theories/proof/pages) | Session `Pages` (parent `Blocks`, imports `Inlines`): `Assembly` |
| [theories](theories) | `Certification` (grammar derivations), `Machine` (`cm_lbt`), `Agreement` (main theorem), `Examples`, `Scala_Export` |
| [cli](cli) | UTF-8 Scala driver and pinned Unicode data |
| [test](test) | Pinned specification examples and regression checks |
| [tools](tools) | JAR packaging, benchmarking and Unicode data generation |
| [generated](generated) | Scala export from Isabelle |
| [web](web) | Demo, documentation site generator and browser tests |
| [paper](paper) | Article and appendix generator |
| [docs](docs) | Proof guide, notation and results |

## License

[GPL-3.0-or-later](LICENSE). See [NOTICE](NOTICE) and [third-party licenses](licenses).
The initial Isabelle development came from [tani/lean-commonmark](https://github.com/tani/lean-commonmark), commit `0a7cc1a`.
