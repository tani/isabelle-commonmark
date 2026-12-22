#import "isabelle.typ": data, formula, runs, teal

// Allow line breaks between Isabelle words, not inside symbols or subscripts.
#let statement(x) = block(breakable: false, stroke: (left: 1pt + teal), inset: (left: 9pt), {
  set par(justify: false)
  set text(size: .91em)
  text(fill: teal, weight: "bold", x.ref)
  linebreak()
  let word = ()
  for r in runs(x.tree) {
    if r.value.trim() == "" {
      if word.len() > 0 {
        formula(word)
        [ ]
        word = ()
      }
    } else {
      word.push((tag: r.role, children: (r.value,)))
    }
  }
  if word.len() > 0 { formula(word) }
})
#let thm(name) = statement(data.find(x => x.kind == "theorem" and x.ref == name))

#strong[Abstract.] A Markdown document can name a long URL once and use it in every link, so its HTML can be quadratic in the source length. We give three descriptions of CommonMark 0.31.2 over finite sequences of Unicode scalar values in Isabelle/HOL: a relational specification, an executable converter and a deterministic tape transducer. We prove that they agree on every input and that exactly one output satisfies the specification. The transducer halts in polynomially many local steps. For one fixed constant $K$, every reachable configuration occupies $K (n + 1)$ work cells for an input of length $n$. The write-only output stream is excluded from the space bound.

= Introduction
What does it mean to bound the space needed to convert Markdown? Almost any text is a document, because failed markup survives as literal text. A recognizer therefore misses the computational question. A converter that builds the right tree still leaves open the cost of producing the text a reader receives.

Reference definitions make the cost visible. The link below uses a definition that occurs later, and the first definition for a label wins.

```
[x][a]

[a]: /first
[a]: /second
```

The result is `<p><a href="/first">x</a></p>` followed by a newline. Now consider $m >= 1$ uses of `[a]` separated by single spaces, two line feeds and just one definition `[a]: ` followed by $m$ letters, without a trailing newline. The source has $5 m + 6$ scalars and the HTML has $m^2 + 17 m + 7$. Storing the uncompressed answer on the work tape would break the linear bound. Instead, the machine keeps the reference text once, rescans it for each use and streams the output.

The sessions `Spec`, `Convert` and `Grammar` build independently on the shared session `Base`. The session `Markdown` (on `Grammar`) holds the CommonMark grammar and its scanners; `Tape` (also on `Grammar`) compiles grammars to local steps. The session `Correspondence` relates the specification to the converter. The agreement proofs sit in `theories/proof` and are split into the chained sessions `HTML` and `Cuts` (on `Markdown`), `Lexing`, `Frames`, `Blocks`, `Inlines` and `Pages`, each in its own lowercase directory below it. The session `CommonMark` combines all results in the artifact [2]:
- `commonmark x y`, a relation that describes valid outputs without computing them;
- `convert x`, an executable function built from explicit stacks;
- `cm_lbt`, a finite-control machine on one tape that emits at most one scalar per step.

Each is written from the normative prose and the shared lexical data. Block and inline decisions and rendering traversals are not shared. The three agree by theorems with no premises (Section 3).

= The three descriptions
#strong[Input domain.] The input is a list of Unicode scalar values: integers from 0 through 1114111 excluding surrogates. Normalization replaces NUL by U+FFFD. The export converts UTF-16 code units to and from scalar sequences. The CLI handles UTF-8 bytes outside the proof.

#strong[Lexical data.] Whitespace and punctuation ranges, case-fold expansions and the HTML5 entity table come from `cli/Unicode.txt`. The proof sources embed them as balanced literal lookups, with inclusive ranges, full case-fold expansions and multi-scalar entity values. They are checked against the digest in `test/Unicode.sha256`, so no theorem assumes a dictionary.

#strong[Specification.] The relation `commonmark` composes four stages [1]: normalization of line endings and NUL, block recognition that yields blocks and the ordered definitions, inline recognition against those definitions, and HTML serialization. Alternatives are ordered by admissibility conditions on spans and positions, and a failed match is a lexical predicate in a lower stratum, not negation of the relation itself. Lookup picks the earliest definition in document order, even after the use. Rule families cite sections of the specification so coverage can be reviewed apart from the proofs. No rule refers to the converter, to a transition trace or to the examples.

#strong[Converter.] `parse_doc` scans normalized lines with an open-container stack, collects definitions in document order, and scans leaf text with bracket and delimiter stacks. `find_target` takes the first matching key. `emit_doc` traverses the resolved tree. The composite is `convert`. The code uses no choice operator and no relational search.

#strong[Machine.] `cm_lbt` starts from the endmarked raw input and a blank workspace. It uses a fixed number of tracks on one tape, with a fixed alphabet in every cell. It runs whole-tape sweeps that mark lines and containers, find definition spans, resolve brackets and delimiters by repeated scans, and walk the events to write HTML. It compiles to the local instructions `stepL` of `Core`.

= The theorems
The three definitions are exported from the theory context.

#for x in data.filter(x => x.kind == "thm") { statement(x) }

`computes M x y` asks for a reachable terminal configuration that is in the accepting control, has no successor and holds $y$ as its output. A step that is blocked at a tape boundary therefore never counts as acceptance.

The converter and the relation agree, and the relation is functional.

#thm("commonmark_convert")
#thm("commonmark_unique")

The proof composes stage-wise equivalences for normalization, blocks, inlines and rendering. Uniqueness is derived from them. It is not assumed.

== From productions to local transitions

`Grammar` defines a phrase language. `Markdown` uses it for every scanner and for the document as a whole. Typed HOL equations name the productions. A phrase transforms a store of stacks over fixed alphabets and yields a word and a peak stack height. Concatenation passes the store from left to right, concatenates the words and takes the larger peak. A prediction sees only stack heads. A guarded repetition has a progress measure.

`entry markdown` starts with raw scalars. The lexical production consumes CRLF in one turn, replaces NUL and adds a boundary after an unterminated line. The block production reads the resulting tokens and synthesizes an outline and reference definitions. The page production resolves inline fields and emits HTML. The peak $b$ includes the initial raw input and every push. A certificate requires a well-formed layout and, for every input, a derivation with $b + 2 <= K (n + 1)$.

`Certification` proves this bound and the following equivalence without importing the tape machine. The existential witness is the final store.

#thm("commonmark_derives_iff")

The compiler implements the lexical production with a finite-mode scan. `lexical_derives` establishes the same line-token store for the grammar, so the scan is performed only once. The compiler lowers the remaining productions to structured control. `compilation_iff` relates the bounded run to the source derivation.

#thm("grammar_resources")

For a certified grammar over finite tracks and letters this construction fixes the table, the workspace and a polynomial step bound before seeing the input. The theory `Machine` defines `cm_lbt` as `compile_grammar markdown`, the CommonMark instance of the grammar. Thus the grammar describes precisely the outputs allowed by the specification.

#thm("commonmark_grammar")

The machine computes the converter.

#thm("commonmark_machine")

The main theorem fixes the machine and the constants before the input and the output. It also gives the polynomial step bound.

#thm("commonmark_three_way")

Reading it: `proper M` and `factor M = K` tie the space constant to the machine. `finite_control` and `finite_table` give a finite control and a finite table of local transitions. Every reachable configuration lies in the declared alphabet and has exactly $K (n + 1)$ cells for an input of $n$ scalars. The tape holds both endmarkers, which is why the empty input is covered. The write-only output is not part of the tape. The machine halts accepting on every input with output `convert xs`. Since the machine is deterministic, no other output is accepted.

The constant $K = 46000000$ comes from `cm_capacity_bounds`. Two columns are reserved for endmarkers. The block pass needs at most 65536 times one plus the normalized line budget. If $w$ is the weight of the block outline, the page pass needs $8192 (140 w + 1)$ columns. The outline and the definitions together weigh at most $40 (n + 1)$. Thus the leading product for the page pass is $8192 dot 140 dot 40 = 45875200$. The passes reuse the same columns; the proof bounds each demand separately rather than adding them.

== Polynomial time

The statement of `commonmark_three_way` also contains the time bound: for constants $C$ and $d$, every input of $n$ scalars has a run of at most $C (n + 1)^d$ steps from `initial` to an accepting configuration with no successor and result `convert xs`. `stepsL` counts successful `stepL` transitions, starting at the raw input. For $b$ interior columns, a push or pop takes $2 b + 3$ steps. The bound includes initialization, normalization, all output instructions and the transition to `Accept`.

The space bound alone does not imply polynomial time. Each loop has a measure used only in the proof. Whenever another iteration follows, a track shrinks, a track gains a symbol and so has less space left, or the combined length of two tracks shrinks. For example, delimiter resolution counts both unread and pending symbols. A final iteration can restore a failed scan without decreasing the measure. Thus a loop takes at most $2 b + 1$ iterations per invocation.

`Profile` computes the weight $w$ and repetition depth $h$ of the start phrase by folding the productions it reaches. A primitive has weight one; a sequence adds the two weights plus one, a prediction adds one to the maximum branch weight, and a repetition adds two to the body weight. Only repetition increases depth. The polynomial uses $d = 1 + max(1, h)$ and $C = (1 + w) (2 K + 3)^d$: normalization also scans the input, and local sweeps contribute the outer power. This upper bound is not claimed to be tight.

= Reference reuse and the work bound
The family from the introduction is defined in the theory `Examples`.

#thm("reference_work_bound")

For $m$ uses and one definition with an $m$-letter destination, every reachable configuration has $K (5 m + 7)$ cells. The HTML is longer by a factor of order $m$. The destination is stored once on the tape. Each use rescans the candidate definitions in source order, compares normalized labels with a constant number of marked cursors, and emits the destination from the winning span. Image alternative text uses a text-only traversal. Neither the HTML nor an expanded reference tree occupies a work track.

#figure(
  table(columns: 4, align: right, inset: 6pt,
    [$m$], [source], [HTML], [tape cells / $K$],
    [2], [16], [45], [17],
    [16], [86], [535], [87],
    [64], [326], [5191], [327],
    [256], [1286], [69895], [1287],
    [1024], [5126], [1065991], [5127]),
  caption: [Lengths of the reference family. The HTML length is $m^2 + 17 m + 7$; the tape bound is $5 m + 7$ times $K$.],
)

= Checked derivations
With `--check`, the CLI validates a candidate document and its HTML against the source. The checker takes all three as arguments.

#thm("check_derivation_iff")

The checker reconstructs the normalized lines and blocks with the converter's scanners. It compares the proposed tree with these blocks, checks each inline field against its source and consumes the proposed HTML one rendering event at a time. It neither calls `convert` nor serializes the tree again. The theorem equates acceptance with the four stage judgements for the supplied document and output.

= Evidence outside the proofs
`make test` checks the digest and numbering of the 652 pinned CommonMark 0.31.2 examples, then compares exact HTML bytes on the generated converter, with regression and long inputs and CRLF, NUL, non-BMP scalars, nested images and failing link candidates. `make web-test` repeats the corpus on the Scala.js build. Raw-machine checks run examples through the low-level machine for a small padding and compare accepted output with the expected HTML, never a timeout or boundary block. The recorded results are in `docs/results.txt`.

The corpus tests exercise the Scala export. The machine tests instead execute `stepL` inside the Isabelle build. Neither test establishes agreement with the English text on every input.

= Related work
The CommonMark specification describes a two-phase strategy, with blocks and definitions before inlines [1]. Quadratic expansion is a known implementation concern; `cmark` limits reference expansion to control it [3]. The construction here keeps the specified expansion and bounds the storage used while emitting it. A service may still need an output quota.

Butcher's Lean Markdown implementation [4] reports conformance tests and proofs of escaping and output structure. The present result concerns the resources for computing a specified output and gives no sanitization guarantee. Forster, Kunze and Wuttke [5] verify programs on Turing machines in Coq, and Balbach [6] uses multitape machines in Isabelle/HOL for the Cook–Levin theorem. Here the machine is a single-tape transducer with a separate write-only output.

= Limits
- Whether the relation faithfully captures the normative prose requires human review.
- The time and space bounds are for the formal machine, not the exported JVM or JavaScript converter.
- The result is about lists of scalars. UTF-8 decoding, the Scala compiler, the runtimes, the browser and the Isabelle code generator are outside the proof.
- The machine may revisit its input and may write nothing before it has read all of it. The result says nothing about one-pass input algorithms.
- The output can be quadratic in the input, as the example shows.
- Raw HTML is passed through as the specification prescribes. No sanitization is claimed.

= Artifact and reproduction
The repository revision in [2] has source fingerprint #read("fingerprint.txt"). From its root, run

```
make proof
make test
make web-test
make paper
```

The first command checks the CommonMark session and refreshes the Scala export. The others run the regression and corpus suites and typeset the paper and its appendices. The following Python 3 program reproduces the family of Section 4 against the JAR built by `make test`.

```
import base64 as b64
import subprocess

for m in (2, 16, 64, 256, 1024):
    src = b"[a]" + b" [a]" * (m - 1) + b"\n\n[a]: " + b"a" * m
    anchor = b'<a href="' + b"a" * m + b'">a</a>'
    html = b"<p>" + b" ".join([anchor] * m) + b"</p>\n"
    wire = subprocess.check_output(
        ["java", "-jar", "build/commonmark.jar", "--batch", "--check"],
        input=b64.b64encode(src) + b"\n")
    assert b64.b64decode(wire) == html
    print(m, len(src), len(html))
```

Appendix H lists the theorems of the root theories, including `Certification` and `Machine`. Appendix I collects the lower bounds and nonsemilinearity results checked in the separate session `CommonMark_Lower_Bounds` by `make lower`. The other appendices list selected declarations with links to the theories.

#table(columns: 2, align: left, inset: 6pt,
  [Main theorem], [`theories/Agreement.thy`],
  [Specification], [`theories/spec/Specification.thy`],
  [Converter], [`theories/convert/Converter.thy`],
  [Machine], [`theories/Machine.thy`],
  [Grammar], [`theories/markdown/Markdown.thy`],
  [Certification], [`theories/Certification.thy`],
  [Work bound], [`theories/Examples.thy`],
  [Correspondence], [`theories/match/Equivalence.thy`],
  [Derivation checker], [`theories/proof/Derivation.thy`, session `CommonMark`])

= References
\[1\] John MacFarlane. #emph[CommonMark Spec], version 0.31.2, 28 January 2024. #link("https://spec.commonmark.org/0.31.2/")

\[2\] Masaya Taniguchi. #emph[Isabelle CommonMark]. Isabelle/HOL development, source fingerprint #read("fingerprint.txt"). #link("https://github.com/tani/isabelle-commonmark")

\[3\] CommonMark contributors. #emph[cmark] change log. Entry on reference link expansion, contribution by Nick Wellnhofer, \#354. #link("https://github.com/commonmark/cmark/blob/master/changelog.txt")

\[4\] Paul Butcher. #emph[lean-markdown]. Software and verification notes. #link("https://github.com/paulbutcher/lean-markdown")

\[5\] Yannick Forster, Fabian Kunze and Maximilian Wuttke. Verified programming of Turing machines in Coq. In #emph[Certified Programs and Proofs (CPP)], 2020. #link("https://doi.org/10.1145/3372885.3373816")

\[6\] Frank J. Balbach. The Cook–Levin theorem. #emph[Archive of Formal Proofs], 8 January 2023. #link("https://isa-afp.org/entries/Cook_Levin.html")
