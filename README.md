# Isabelle CommonMark

[**Fresh agreement theorem**](theories/fresh/CM_Agreement.thy) · [**Legacy theorem**](theories/lbatg/CommonMark_LBATG.thy) · [**Proof guide**](docs/README.md) · [**Verification results**](docs/results.txt)

The `Fresh_CommonMark` session defines the relation `commonmark` in
[CM_Spec](theories/fresh/CM_Spec.thy), the executable `convert` in
[CM_Convert](theories/fresh/CM_Convert.thy), and `cm_lbt` in
[CM_Tape](theories/fresh/CM_Tape.thy). `CM_Agreement.commonmark_three_way`
proves simultaneous relational and machine-acceptance equivalences with
`convert`: one local raw-input machine works for every finite Unicode scalar
sequence, with workspace coefficient K = 46000000, including endmarkers.
This machine is distinct from the production JVM and JavaScript converter;
the tape bound is not a memory bound for those implementations. The theorem
relates the formal definitions; it does not establish that they are the
unique possible formalization of the normative prose.

## Legacy LBATG result

For every fixed set of dictionaries, the legacy deterministic one-head linear-bounded
transducer computes the HTML output of the CommonMark grammar formalized in
Isabelle/HOL. The theorem `commonmark_to_html` has no premises.

```isabelle
theorem commonmark_to_html:
  "tableComputesW {..1114111} (λxs. htmlBitsW (html t xs))"
```

The work tape has 1 + K(n + 1) cells for n input characters. The machine
writes an injective binary encoding of HTML to a separate append-only output.
The [output stream](theories/lbatg/Output_G.thy) stores reference keys and
expands destinations and titles on demand. Repeated references can therefore
produce quadratic output within the linear workspace bound.

The legacy Scala grammar and document machine were tested against all
652 examples of CommonMark 0.31.2. These tests exercise executable HOL
definitions; the legacy proof establishes the existence of a finite transition table.
Corpus agreement alone does not establish conformance on every input.

## LBATG

The [LBATG calculus](theories/lbatg/core/LBATG.thy) passes bounded tree attributes
between productions and synthesizes a stream of bits. Its structural compiler
computes a stack program and a linear workspace coefficient. The
[CommonMark grammar](theories/lbatg/CommonMark_LBATG.thy) composes normalization,
document construction and HTML serialization. `commonmark_LBATG` proves
that one pair of local rules works for every finite source alphabet.
The [general theorem](theories/productions/LBATG_Transducer.thy)
`LBATG_to_LBT` turns such a grammar into a finite transition table.
`commonmark_finite_LBT` applies it, and `commonmark_to_html` specializes
the result to Unicode. The general theorem does not import CommonMark.
The [normalization grammar](theories/lbatg/Normalization_G.thy),
[lexical compiler](theories/proof/Lexical_G.thy),
[reference lookup](theories/proof/Reference_G.thy) and
[HTML escaping](theories/proof/Escaping_G.thy) construct tree expressions.
[Document initialization](theories/lbatg/Initial_G.thy) constructs a block
frame. The [output loop](theories/lbatg/Output_G.thy) shares encoded fields
and emits one bit at a time. The reduction proves existence of the two
local programs and their bounds. `compileCommonMarkG` generates rows given
those programs and a finite alphabet, not from dictionaries alone.

This section describes the legacy implementation, not the production Scala
entry points. See the [compilation guide](docs/README.md#linearly-bounded-attributed-transducer-grammars).

## Reading the formalization

Open the theories in Isabelle/jEdit for mathematical symbols, or use
`make browse` to build the linked HTML edition in
`build/pages/theories.html`. Start with the
[document productions](theories/grammar/CommonMark.thy) and the
[notation guide](docs/README.md#notation). For example, the lexical rule
for an HTML tag name reads as follows in display notation.

```isabelle
cm_rule tagName where
  "tagName ⟼ᵣ Test Alpha ⋄ (Test AlNum ⊕ₗ charP glyph ''-'')⁎"
```

In the [tree calculus](theories/lbatg/core/Tree_Programs.thy),
$k \vdash_E p : x \Downarrow y$ means that program `p` evaluates input `x` to `y`
within budget `k`. The same budget appears in every premise of a rule.

## Build and run

Run commands from the repository root. For proof checking use Isabelle2025-2.
For Scala use Java 21, Scala 3.3.4 and Python 3. The Makefile uses Isabelle's
bundled Scala by default. Set `SCALA_HOME` to use a standalone distribution
with the checked-in [exports](generated/code).

```sh
make proof    # Check proof sessions and refresh the exports
make test     # Build the CLI and run all regression suites
printf '# Hello\n' | java -jar build/CommonMark-HOL.jar
```

The CLI and browser use the same Isabelle export,
`generated/code/FreshCommonMark.scala`. Its Unicode data is embedded from
`cli/Unicode.txt` at proof build time, not loaded by the CLI at runtime.
The CLI also supports `--batch`, `--tree`, and `--check`: the last checks
the emitted document with an executable derivation checker proved sound
against the fresh relational stage judgments.

## Paper

Install Typst 0.14.2 on PATH alongside Isabelle2025-2 and Python 3.
Run `make typst-setup` once to download and register the pinned
[Isabelle/Typst](https://github.com/tani/isabelle-typst) component in the
Isabelle user directory. Skip setup if v0.5 is already registered.

`make paper` checks the proof sessions, extracts statements in
[Article.thy](paper/Article.thy) and compiles the [article](paper/main.typ)
and [appendices](paper/generate.py) to PDF and web formats.
The outputs are `build/paper.pdf`, `build/paper.zip` (editable Typst project)
and `build/book/output/document/index.html`. To check the source fingerprint,
run `sha256sum -c build/book/output/document/SHA256SUMS` from the repository root.
Run `make notation` for the short guide. The site also requires Pandoc 3.1+
to convert the two Markdown guides to Typst.

## Source map

| Directory | Contents |
|---|---|
| [theories/fresh](theories/fresh) | Fresh specification, converter, tape machine and agreement theorem |
| [theories/grammar](theories/grammar) | Legacy CommonMark productions, interpretation and HTML semantics |
| [theories/space](theories/space) | Bounded representations and the document machine |
| [theories/lbatg/core](theories/lbatg/core) | Tree expressions, stack programs and single-tape compilation |
| [theories/productions](theories/productions) | Grammar combinators, evaluation and finite table execution |
| [theories/machine](theories/machine) | Document machine and parser compilation proofs |
| [theories/proof](theories/proof) | Grammar refinement and main theorem |
| [theories/lbatg](theories/lbatg) | Grammar calculus, machine correspondence and CommonMark instance |
| [cli](cli) | UTF-8 Scala driver and pinned Unicode data |
| [test](test) | Pinned specification examples, machine comparisons and stress cases |
| [tools](tools) | JAR packaging, benchmarking and dictionary generation |
| [generated](generated) | Scala exports from Isabelle |
| [paper](paper) | Article and appendix generator |
| [docs](docs) | Build details, proof guide, notation and results |

## License

[GPL-3.0-or-later](LICENSE). See [NOTICE](NOTICE) and [third-party licenses](licenses).
The initial Isabelle development came from [tani/lean-commonmark](https://github.com/tani/lean-commonmark), commit `0a7cc1a`.

## Documentation site and browser demo

Use Isabelle2025-2, Python 3, Typst 0.14.2, Isabelle/Typst v0.5, Pandoc 3.1+, JDK 21, Scala CLI 1.9.1 and Node.js 24 on a case-sensitive filesystem.

Run `make site-docs` for the documents alone. The complete build also runs the Scala.js tests.

    make site
    python3 -m http.server 8000 --directory build/pages

Open the documentation at `http://localhost:8000/` and choose **Demo**. The Scala.js worker runs the same
fresh Isabelle export and embedded Unicode data as the JVM driver. The test
checks the corpus digest and all 652 HTML strings before publication. The
interactive demo limits input to 16,000 code points and aborts slow requests
after 12 seconds. Preview copies only inert formatting elements. The HTML tab
shows the unmodified result, which may contain untrusted markup.

The [Pages workflow](.github/workflows/pages.yml) is restricted to public
visibility on the main branch of tani/isabelle-commonmark. It runs on pushes
to main, the transition to public visibility and manual dispatch. It rechecks
visibility and the branch tip before deployment. It never changes repository
visibility. Once public, select **Settings → Pages → Build and deployment →
Source → GitHub Actions**. If Pages was disabled at the time of the visibility
change, run **CommonMark documentation and demo** manually on main after enabling Pages.
