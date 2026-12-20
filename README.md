# Isabelle CommonMark

A machine-checked formalization of CommonMark 0.31.2 in Isabelle/HOL.

[CommonMark_Classical.thy](isabelle/Local/CommonMark_Classical.thy) proves that for each fixed set of dictionaries, a deterministic one-head linear-bounded transducer computes the HTML output of the executable HOL grammar. The theorem `commonmark_to_html` has no premises.

The work tape has 1 + K(n + 1) cells for n input characters. The machine writes an injective binary encoding of the HTML to a separate append-only output. [HTML_Renderer.thy](isabelle/Local/HTML_Renderer.thy) keeps reference keys in a linear sequence of commands and expands each destination and title when needed. This allows repeated references to produce quadratic output.

The Scala grammar and document machine both produce exact HTML for all 652 CommonMark examples. The tests exercise the executable HOL definitions. The finite transition table is an existential witness.

- [Build, notation and proof guide](isabelle/README.md)
- [Verification results](isabelle/results.txt)
- [Generated Scala implementation](isabelle/generated/code/CommonMark.scala)

## Build

From the repository root, with Isabelle2025-2 installed:

```sh
cd isabelle
isabelle build -o parallel_proofs=0 -v -e -D .
```

See the [full instructions](isabelle/README.md) for packaging with Scala 3.3.4 and Java 21 and running the test suites.

## License

GPL-3.0-or-later. Third-party notices and licenses are included.

This repository imports the Isabelle development from [tani/lean-commonmark](https://github.com/tani/lean-commonmark), source commit `0a7cc1a`.
