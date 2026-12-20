# Isabelle CommonMark

A machine-checked formalization of CommonMark 0.31.2 in Isabelle/HOL.

The research goal is a fixed, deterministic, one-head linear-bounded transducer from Markdown to HTML. [CommonMark_Classical.thy](isabelle/Local/CommonMark_Classical.thy) separates the proved result from the remaining obligation.

- **Proved** — `unicode_table` computes the unresolved syntax forest and ordered reference definitions on a linearly bounded tape for each fixed set of dictionaries.
- **Conditional** — `commonmark_to_html` extends the result to the exact encoded HTML if `rendererW t` holds. This requires a bounded program for reference resolution and serialization. The streaming compiler is verified. The renderer program and its bound remain open.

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
