# Isabelle CommonMark

[**Main theorem**](theories/proof/CommonMark_Classical.thy) · [**Executable grammar**](theories/grammar/CommonMark.thy) · [**Proof guide**](docs/README.md) · [**Verification results**](docs/results.txt)

For every fixed set of dictionaries, a deterministic one-head linear-bounded
transducer computes the HTML output of the CommonMark grammar formalized in
Isabelle/HOL. The theorem `commonmark_to_html` has no premises.

```isabelle
theorem commonmark_to_html:
  "tableComputesW {..1114111} (λxs. htmlBitsW (html t xs))"
```

The work tape has 1 + K(n + 1) cells for n input characters. The machine
writes an injective binary encoding of HTML to a separate append-only output.
The [renderer](theories/proof/HTML_Renderer.thy) stores reference keys and
expands destinations and titles on demand. Repeated references can therefore
produce quadratic output within the linear workspace bound.

The Scala grammar and document machine both produce exact HTML for all
652 examples of CommonMark 0.31.2. These tests run the executable HOL
definitions. The proof establishes the existence of a finite transition table.

## Reading the formalization

Open the theories in Isabelle/jEdit for mathematical symbols, or use
`make browse` to build the linked HTML edition in
`build/html/Unsorted/index.html`. Start with the
[document productions](theories/grammar/CommonMark.thy) and the
[notation guide](docs/README.md#notation). For example, the lexical rule
for an HTML tag name reads as follows in display notation.

```isabelle
cm_rule tagName where
  "tagName ⟼ᵣ Test Alpha ⋄ (Test AlNum ⊕ₗ charP glyph ''-'')⁎"
```

In the [tree calculus](theories/machine/Tree_Programs.thy),
$k \vdash_E p : x \Downarrow y$ means that program `p` evaluates input `x` to `y`
within budget `k`. The same budget appears in every premise of a rule.

## Build and run

Run commands from the repository root. For proof checking use Isabelle2025-2.
For Scala use Java 21, Scala 3.3.4 and Python 3. The Makefile uses Isabelle's
bundled Scala by default. Set `SCALA_HOME` to use a standalone distribution
with the checked-in [exports](generated/code).

```sh
make proof    # Check all three sessions and refresh the exports
make test     # Build the CLI and run all regression suites
printf '# Hello\n' | java -jar build/CommonMark-HOL.jar
```

## Source map

| Directory | Contents |
|---|---|
| [theories/grammar](theories/grammar) | CommonMark productions, interpretation and HTML semantics |
| [theories/space](theories/space) | Bounded representations and the document machine |
| [theories/machine](theories/machine) | Single-tape implementation and compilation proofs |
| [theories/proof](theories/proof) | Grammar refinement, streaming renderer and main theorem |
| [cli](cli) | UTF-8 Scala driver and character dictionaries |
| [test](test) | Pinned specification examples, machine comparisons and stress cases |
| [tools](tools) | JAR packaging, benchmarking and dictionary generation |
| [generated](generated) | Scala and LaTeX exports from Isabelle |
| [docs](docs) | Build details, proof guide, notation and results |

## License

[GPL-3.0-or-later](LICENSE). See [NOTICE](NOTICE) and [third-party licenses](licenses).
The initial Isabelle development came from [tani/lean-commonmark](https://github.com/tani/lean-commonmark), commit `0a7cc1a`.
