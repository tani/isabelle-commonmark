# Isabelle CommonMark

A machine-checked formalization of CommonMark 0.31.2 in Isabelle/HOL.

The executable typed grammar parses Markdown into an unresolved syntax forest and an ordered reference-definition table. The theorems `unicode_LBT` and `unicode_table` establish its computability by a single fixed deterministic linear-bounded transducer for each fixed set of dictionaries, with a finite transition table, one tape, one head, and a linear space bound for every Unicode input.

Both local transition obligations are discharged. The final session checks for open premises and proof oracles throughout the dependencies of the main theorems.

- [Formalization and build instructions](isabelle/README.md)
- [Main theorems](isabelle/Local/CommonMark_Classical.thy)
- [Verification results](isabelle/results.txt)
- [Generated Scala implementation](isabelle/generated/code/CommonMark.scala)

The direct Scala grammar and the document tape implementation each pass all 652 official CommonMark examples. The linear-bounded transducer theorem concerns the unresolved document; reference expansion and HTML serialization are subsequent operations. The concrete finite instruction table is an existential witness, and the tests execute the Scala grammar and word-machine exports.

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
