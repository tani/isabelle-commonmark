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

#let appx(d) = json("appendix.json").chapters.find(c => c.dir == d).letter

#strong[Abstract.] We study string transductions specified by acyclic systems of production equations with ranked repetition. Each production inherits a family of stacks and synthesizes an updated family and an output word. A certificate proves that every input has a derivation of linear peak stack height. From a certified grammar of repetition depth $h$ we construct a deterministic one-tape transducer with linear workspace, output length $O((n+1)^h)$ and running time $O((n+1)^(h+1))$. The proof counts local head moves, not stack operations. We show that depth two is optimal for the function $x ↦ x^(|x|)$ and necessary for CommonMark rendering. The latter example also has a nonregular inverse image of a regular language. The compiler, a verified interpreter, the verification rules, resource bounds and both examples are formalized in Isabelle/HOL. CommonMark 0.31.2 is defined once, by such a grammar. We prove that its relation, interpreter and machine coincide; this characterizes the definition and is not a proof of conformance to the English standard.

= Introduction
A word of length $n$ can be copied $n$ times without keeping $n^2$ symbols in memory. The same distinction occurs in document processing: a single link definition can contribute a long destination to many different parts of an output document. What information about a specification lets us derive bounds on workspace, output and local running time separately?

Our answer uses two parameters with different roles. The height certificate bounds the space occupied by a single stack, independently of how often we reuse it. The nesting of ranked repetitions bounds how often the computation can revisit that space. Reading a stack head is a finite observation; changing a stack can require a full tape sweep. The output and time bounds therefore differ by one power of the input length.

The development has three parts: local linear-bounded transducers (Part I), ranked transduction grammars with their compiler (Part II) and the CommonMark case study (Part III). The compiler takes the grammar, not a document-specific algorithm or a proof script, as input. The certificate is a proof obligation, not a decision procedure. We first define the equations and the certificate, then prove the compiler theorem and derive a lower bound on the depth of any equivalent certified grammar. The small example attains this bound. The grammar also has a direct, verified interpreter and compositional verification rules. CommonMark is a second application, defined by a single grammar from which the relation, the converter and the machine are all derived, and in which a regular test on the output also separates the computed function from polyregular transductions.

= Part I. Linear-bounded transducers <lbt>
The first part is independent of grammars and of CommonMark. It fixes the machine model and the resource lower bounds that every later part uses. All theories are in the sessions `LBT_Library` (binary words and semilinear sets) and `LBT`, which build on HOL only and can be checked without the rest of the development.

== Local machines and endmarked transducers <lbt-model>
An instruction `Write q a m o` replaces the scanned cell by $a$, moves the head one cell left, not at all or one cell right, enters control $q$ and emits at most one output symbol $o$. A table maps a control and a scanned cell to an instruction or to no step; a table with finite control and finite alphabet is a finite object (`local_table_finite`). A configuration records the control, the cells left of the head, the scanned cell and those right of it, and the output written so far. The relation `reachL` is reachability by local steps and `stepsL` counts them. The tape never changes length: this is the invariant proved once for all tables.

#thm("tape_invariant")

An endmarked linear-bounded transducer has independent input and output alphabets, a left marker, the pointwise encoding of the input, blanks and a right marker; the width is a fixed multiple of the input length plus one, so neither control nor padding can hide a preprocessing pass. `computesL` requires a terminal configuration, no step possible, with an accepting control, and the result is its output. A blocked step is never accepted by itself. Determinism makes the accepted output unique.

#thm("computesL_unique")

== Space, time and output <lbt-resources>
The work space is the tape length, excluding the write-only output. The elapsed time is the number of local steps. Because one step emits at most one symbol, the output length is bounded by the time.

#thm("spaceL_cells")
#thm("output_timeL")

== Crossing sequences and splicing <lbt-crossing>
For a run of a local machine, the crossing sequence at a cut is the list of controls with which the head crosses it. If two inputs have equal sequences at a cut, the runs can be spliced there (`passes_splice`). Counting sequences of bounded length and summing over all cuts gives a lower bound on the number of steps for any machine that must distinguish many prefixes.

#thm("passes_splice")
#thm("crossing_lower_bound")

These statements concern an arbitrary local machine. The case study instantiates them with the CommonMark machine in Part III. The libraries `Binary_Words` and `Semilinear` supply the counting of words and the Parikh-image arguments that Part III uses for the nonsemilinearity results.

= Part II. Ranked transduction grammars <rtg>
This part defines the grammars and compiles a certified grammar to a machine of Part I. The sessions are `RTG` (grammar, compiler, complexity, interpreter and verification), `RTG_Trace` (observations) and `RTG_Examples`. Input and output alphabets are separate type parameters of a grammar, so the compiler theorem is not tied to Unicode symbols.

== Grammars, equations and certificates <model>
Let $I$ be a finite set of lanes, $A$ a finite stack alphabet and $Σ$ and $Δ$ finite input and output alphabets. A store $s$ assigns a word over $A$ to each lane. Its visible part $v$ consists of the first letter of each nonempty word and a distinguished empty marker for each empty word. A grammar specifies a multiplier $K >= 3$, an input lane, an injection from $Σ$ to $A$, a start name and a finite list of productions. Initially the input lane holds the encoded word in order; every other lane is empty. There is no implicit preprocessing.

A right-hand side has the following constructors. Here $i$ is a lane, $a$ a stack letter, $c$ a symbol in $Δ$, $X$ a name, $g$ a predicate of the visible part, and $f$ a function from visible parts to right-hand sides.

```
p, q ::= ε | push(i,a) | pop(i) | emit(c) | X | p · q
       | if g then p else q | observe f | many(R,g,p)
```

Each head occurs once, the start name is defined, and a production calls only names defined later in the list, including in every branch of an observation. This is the scope condition together with a defined start. It precludes mutual recursion. Repetition is expressed by `many`, not a recursive call. The observation domain is finite, so observations denote finite branch tables, even when written as HOL functions. They cannot inspect a whole stack or read the output stream.

=== Equations and derivations <equations>
Write $E(X)(s,y,t,k)$ when name $X$ transforms store $s$ to $t$, emits $y$, and the highest position written by any push is $k$ (zero if none). Each production $X := p$ imposes the equation $E(X) = I_E(p)$. The interpretation on the right is as follows:

- The empty action leaves the store unchanged. A push prepends a letter and reports the new height. A pop requires a nonempty lane and removes its first letter. Only `emit` writes output, exactly one symbol.
- A call looks up its name in $E$. Concatenation threads the intermediate store, concatenates the outputs and takes the maximum of the two heights. A conditional selects one branch; an observation interprets $f(v)$.
- Repetition has an empty derivation when the guard is false. Otherwise derive one body and then the repetition on the resulting store, composing as for concatenation. If the guard remains true after the body, the rank must progress. The possible ranks require a lane to shrink, a lane to grow, or the sum of two heights to shrink. A final iteration may restore a tentative scan without progressing if it disables the guard.

The repetition relation is inductive: only finite derivations count. Solving the equations from the last name backwards gives a solution. For uniqueness on defined names, compare two solutions on a suffix. The next right-hand side consults only names in that suffix, so the interpretations agree, including under repetition. Thus any valid ordering of the same productions gives the same meaning. Substituting the right-hand sides instead gives a call-free phrase; structural induction proves that its derivations coincide with the equation semantics (`expand_rules_correct`, `start_expansion`).

=== Certification <certification>
On input $x$ of length $n$, `translates G x y b` holds when the start equation yields $y$ with some final store and push height $k$, and $b = max(n,k)$. This maximum includes the inherited input. The relation `generates G x y` hides $b$ without imposing a capacity. Both output and peak are unique when they exist. A grammar may nevertheless fail, for instance by popping an empty lane.

A well-formed grammar is #emph[certified] if for every $x$ some translation satisfies
$ b + 2 <= K (n+1). $
The two extra cells are endmarkers. This is a bound on the maximum, not the sum, of the lane heights. For any capacity at least $n$, existence of a translation within capacity is equivalent to a bounded derivation of the expanded start phrase (`translates_within`). Certification establishes totality and supplies precisely this derivation. Neither the equations nor the certificate refer to a target machine.

== The compiler theorem <compiler>
Write $h$ for the greatest nesting of repetitions after expanding the start symbol. The weight $w$ counts one per atomic action; a sequence adds its two weights plus one, a prediction adds one to the maximum branch weight, and a repetition adds two to the body weight. Calls are charged at each use. These numbers depend on the grammar only.

#strong[Theorem (compilation).] Let $G$ be certified over finite lanes and stack letters. Then `compile_grammar G` is a deterministic finite-control transducer. Its work tape has exactly $K(n+1)$ cells throughout every run on length $n$. It accepts with precisely the output generated by $G$ in at most $C(n+1)^d$ local steps, where
$ d = h+1, quad C = (2+w)(2K+3)^d. $

`as_lbt` expresses the compiled machine in the model of Part I. In particular its initial configuration agrees with pointwise loading of the raw input. Its relation is exactly the one defined by the production equations.

#thm("certified_compilation_relation")
#thm("grammar_resources")

=== Construction and proof <outline>
#strong[Layout.] There are $b = K(n+1)-2$ interior columns. An interior cell stores one slot for each lane, so the alphabet depends on $I$ and $A$ but not on $n$. A lane occupies an initial segment with its top at the left. Slots beyond the word are blank. The initial layout encodes the raw input. The reachable-configuration invariant preserves the alphabet and the tape length, including on empty input. Output is append-only and does not occupy tape cells.

#strong[Control and correctness.] Expand calls, lower the resulting phrase to structured instructions and start with the body as the sole pending instruction. Continuations are drawn from the addresses of this fixed body. Together with the finite sweep states they give finite control. The machine chooses branches from the visible slots. It does not compute ranks. A bounded derivation gives a structured run (`compilation_iff`); each instruction is simulated by local moves (`runs_computes`). The certificate gives an accepting run on every input. Determinism excludes any different accepting output, and functionality excludes a different generated output. This proves both directions of `compile_correct` without reconstructing rank proofs from arbitrary tape traces.

#strong[Cost.] A continuing iteration strictly decreases a natural number bounded by $2b$: a height, its complement in $b$, or the sum of two heights. Thus at most $2b+1$ bodies run, allowing the last iteration. Structural induction bounds instruction work by $w(2b+1)^h$. A push or pop shifts one lane by a sweep costing at most $2b+3$ local steps. Charging this bound for each instruction and allowing for start and acceptance gives the stated polynomial. The exponent need not be optimal for running time.

=== Output growth and necessary depth <bounds>
An internal sweep does not emit a letter at each cell. Only an emission instruction contributes a symbol. Counting these instructions before charging for sweeps gives a different bound:
$ |y| <= w (2 K (n+1))^h. $

#thm("grammar_output_bound")

This gives a lower bound on #emph[all] certified descriptions of a function. Suppose for every positive $m$ there is a pair with $|x|+1 <= a m$ and $|y| >= m^2$, for a fixed $a$. If $h <= 1$, the output bound is at most $2 w K a m$, a contradiction for sufficiently large $m$.

#thm("quadratic_depth")

== Example: optimal depth for word repetition <squaring>
Consider the function sending a word $x$ to $|x|$ copies of itself, e.g. `abc` to `abcabcabc`. The five productions below use lanes $S$ (source), $M$ (mirror) and $C$ (counter). A starred body repeats while its subscript lane is nonempty, with that lane as the decreasing rank. Binding a top letter abbreviates a finite observation.

```
Square  := Tally · Rewind · Rounds
Tally   := [c = top(S); pop(S); push(M,c); push(C,c)]*S
Rounds  := [pop(C); Replay; Rewind]*C
Replay  := [c = top(S); pop(S); emit(c); push(M,c)]*S
Rewind  := [c = top(M); pop(M); push(S,c)]*M
```

After `Tally` and `Rewind`, the source is restored and the counter has length $n$. Each round emits the source in order, restores it and removes one counter symbol. No lane ever exceeds $n$; this certifies $K=3$. Empty input produces empty output. Carriage returns and NUL are copied literally.

#thm("squaring_output")
#thm("squaring_length")

For $n >= 4$ the output exceeds the entire work tape. `Rounds` contains two successive loops, not one inside the other, so the maximum depth is two. Taking an input of $m$ identical symbols gives the lower-bound family with $a=2$. Hence no equivalent certified grammar has smaller depth.

#thm("squaring_depth")
#thm("squaring_minimal")

== The reference interpreter <interpreter>
The compiler theorem fixes what the tape machine does. The interpreter gives the same grammar a direct executable semantics that needs neither a tape nor a compiled program. `evaluate B p s` runs the call-free phrase $p$ on the store $s$ with capacity $B$. A repetition is run by checking its rank before each continuing iteration. At most $2B+1$ bodies are run, which includes the final iteration that is allowed not to progress when it disables the guard. A body that fails the rank check or exceeds the capacity yields no result.

#thm("evaluate_sound_derivation")
#thm("evaluate_sound_capacity")
#thm("evaluate_complete")

Soundness says that every result of `evaluate` is a derivation of the equation semantics. Completeness says that every derivation of the same phrase within capacity $B$ is found, so the interpreter neither invents nor loses results. For a grammar $G$ the function `execute G x` evaluates the expanded start phrase on the initial store of $x$ with the capacity $K(n+1)-2$ of the compiler. It returns an output exactly when `generates G x y`, and certification makes it total.

#thm("execute_correct")
#thm("execute_total")

The optimized interpreter keeps the store in a finite representation and accumulates the output in reverse. It returns the same result as `execute` and is the function exported to Scala.

#thm("optimized_execute_correct")

Finally the interpreter and the compiler of the previous section agree on the accepting output of the compiled machine.

#thm("interpreter_compiler_agreement")

The interpreter can also record the store at stage boundaries and log pushes and removals on selected stacks. Erasing the log preserves the output, the final store and the maximum write height. Conversely, every derivation admits such a log. Replaying a selected stack's log reconstructs its final contents.

== Verification of individual grammars <verification>
`total_within B p s` requires a derivation of $p$ from $s$ with peak at most $B$. The contract `valid_phrase P p Q B` requires such a derivation from every store satisfying $P$, with a bound depending on that store and a postcondition $Q$ on the initial store, output, and final store. Sequence composes postconditions, prediction verifies the selected branch, and repetition combines an invariant with progress whenever the guard remains true. These rules lift to productions and scoped rulebooks. None executes the interpreter or inspects the compiled machine.

= Part III. CommonMark <cm>
The third part applies Parts I and II to CommonMark 0.31.2. A single rulebook, `markdown_rules`, specifies the translation. The relation `commonmark`, the function `convert` and the exported program all come from this grammar. The sessions are `CommonMark_Syntax`, `CommonMark_Grammar`, `CommonMark_Attributes`, `CommonMark_Lookahead`, the proof families `CommonMark_HTML`, `CommonMark_Cuts`, `CommonMark_Lexical`, `CommonMark_Frames`, `CommonMark_Blocks`, `CommonMark_Inlines` and `CommonMark_Rendering`, `CommonMark`, `CommonMark_Upper`, `CommonMark_Lower`, `CommonMark_Classification` and `CommonMark_Export`.

== Case study: CommonMark 0.31.2 <commonmark>
A Markdown document can name a long URL once and use it in many links. Recognition alone says little about the work required to translate it: failed markup can survive as literal text.

#strong[Input domain.] The input is a list of Unicode scalar values: integers from 0 through 1114111 excluding surrogates. The export converts UTF-16 code units to and from scalar sequences; the CLI handles UTF-8 bytes outside the proof. Lexical data comes from `cli/Unicode.txt` and is embedded as balanced literal lookups, checked against the digest in `test/Unicode.sha256`, so no theorem assumes a dictionary.

#strong[What is and is not proved.] The rulebook is the formal reading of the CommonMark text [1]: normalization of line endings and NUL, block structure with the ordered link definitions, inline structure, and HTML serialization, with the earliest definition winning even when it follows the use. The theorems below characterize this one definition: its relation, its interpreter and its machine coincide, it is functional and total, and it has the stated resource bounds. They do not prove conformance to the English standard, which is not a formal object. The 652 pinned examples are tests of the definition and no proof. Whether the rules capture the prose is a matter of human review.

=== One definition, three readings
#strong[Grammar.] `markdown_rules` is split into lexical, block, inline and rendering rules; `Markdown` assembles the start symbol. The following excerpt of its top level uses the name of a lane as a loop guard when testing for nonemptiness.

```
Document     := NormalizeInput · Content
Content      := Blocks · Page
BlockLine    := ReadLine · DispatchLine
Page         := PagePlan · [PageItem]*Plan · RenderHTML
PageItem     := if planned_event then FixedEvent else InlineField
PrintPackets := if direct_packet then DirectHTML else ReferenceHTML
```

`NormalizeInput` handles CRLF in a single iteration, replaces NUL and closes an unterminated final line. `Blocks` collects the outline and reference definitions before `Page` processes inline fields. A link can therefore precede its definition. The local scanners are call-free phrases embedded as right-hand sides by `inline_rhs`; they expand to the same atomic actions and ranked repetitions as in the small example. The target is `cm_lbt = compile_grammar markdown`.

#strong[Relation.] `commonmark x y` holds when the grammar generates $y$ from $x$.

#strong[Function.] `convert x` is the output of the interpreter, `the (execute markdown x)`. The exported Scala program is the optimized interpreter on this grammar.

#strong[Machine.] `computes M x y` requires an accepting terminal configuration of the machine $M$ started on the endmarked $x$ with output $y$; the machine is `as_lbt cm_lbt`.

The three definitions are exported from the theory context.

#for x in data.filter(x => x.kind == "thm") { statement(x) }

=== Agreement
The grammar and the machine define the same relation, the graph of the executable function.

#thm("commonmark_convert")
#thm("commonmark_agreement_lbt")
#thm("commonmark_equivalence_lbt")
#thm("commonmark_unique")

Uniqueness follows from the functionality of the grammar and from `execute_correct`; it is not assumed. The equations alone, without expanded calls or a tape, give the same relation.

#thm("commonmark_grammar")
#thm("commonmark_rules")
#thm("commonmark_derives_iff")

Specializing the compiler theorem gives a single machine and constants fixed before the choice of input and output.

#thm("commonmark_machine")
#thm("commonmark_three_way")

=== Certification by local invariants
The certificate that every input has a derivation of linear height is proved without running the grammar. The theory `Markdown_Certification` defines proof-only state and size invariants for the lexical, block and inline steps and for page derivations, and shows that each step preserves them. It never defines a parser, and it uses neither the interpreter nor the compilation. It yields the existence of a derivation, and hence a certified grammar.

#thm("markdown_derives")
#thm("markdown_derivation")
#thm("markdown_certified")

The compiler multiplier $K = 46000000$ (`cm_factor`) is a deliberately conservative value specific to this example, not a parameter required by the compiler.

=== Reference reuse
Consider $m >= 1$ uses of `[a]` separated by single spaces, two line feeds and one definition `[a]: ` followed by $m$ letters, without a trailing newline. The source has $5 m + 6$ scalars and the HTML has $m^2 + 17 m + 7$.

```
[x][a]

[a]: /first
[a]: /second
```

gives `<p><a href="/first">x</a></p>` followed by a newline: the link precedes its definition and the first definition wins.

#thm("reference_example_tape_size")

The destination is stored once on the tape. Each use rescans the candidate definitions in source order, compares normalized labels with a constant number of marked cursors, and emits the destination from the winning span. Image alternative text uses a text-only traversal. Neither the HTML nor an expanded reference tree occupies a work track.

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

=== Checked derivations
An observed run records normalization, block construction, page planning, each field pass, and rendering. Its HTML is the projection obtained by dropping the stack log.

#thm("commonmark_valid_run")

With `--check`, the CLI validates a candidate document and its HTML against the source.

#thm("check_derivation_iff")

The document is read from the grammar's outline, references and inline packets, not parsed from the HTML. Selected stack events retain structure that rendering erases, including nested image descriptions, boundaries between raw tags and the full info string of a fenced code block. The CLI additionally compares the document's serialization with the emitted HTML. Ordinary conversion does not construct these logs.

=== Evidence outside the proofs
`make test` checks the digest and numbering of the 652 pinned CommonMark 0.31.2 examples, then compares exact HTML bytes on the generated converter, with regression and long inputs and CRLF, NUL, non-BMP scalars, nested images and failing link candidates. `make web-test` repeats the corpus on the Scala.js build. Raw-machine checks run examples through the low-level machine for a small padding and compare accepted output with the expected HTML, never a timeout or boundary block. Recorded results are in `docs/results.txt`. The corpus tests exercise the Scala export, and the machine tests execute `stepL` inside the Isabelle build.

`make migration` proves `migration_compatibility`: for every input, `execute markdown xs = Some (old_convert xs)`, where `old_convert` is the converter of the earlier, separately written development, archived at revision `b740eb27` and fetched by `git archive`. This is a regression guarantee against that development. Both could differ from the English text, and the archive is not an ancestor of the endpoint session. Neither the examples nor the migration theorem establishes agreement with the English text on every input.

== Lower bounds for the case study <lower>
=== Depth and regular output tests
The repeated-reference family in `quadratic_output_spec` has input length $5m+8$ and output length at least $m^2$. For $m >= 1$ its input length plus one is at most $14m$. Applying `quadratic_depth` gives a lower bound on every certified grammar denoting `commonmark`.

#thm("rendering_depth_spec")

Output growth alone does not explain the expressive power needed by this application. Consider the regular language of outputs containing no lowercase `c` (`allowed_dfa`). Restrict inputs to `a` followed by zero or more positive runs of backticks, each followed by `a`. A matched pair of runs produces a code tag, the only possible source of `c` on this family. Thus the output passes the test exactly when the run lengths are pairwise distinct. To distinguish two prefixes encoding different finite sets of lengths, append a run whose length is in exactly one of those sets, followed by `a`. There are arbitrarily many distinguishable prefixes.

#thm("no_input_dfa_spec")

#strong[Consequence.] A certified grammar need not preserve regular languages under inverse image. Indeed, `markdown_certified` and `markdown_result` give such a grammar for `convert`, and `no_input_dfa` rules out a DFA for the inverse image above. Polyregular functions do preserve regular languages under inverse image [7]. Hence the transductions of certified grammars are not contained in the polyregular functions. This last comparison uses the published closure theorem, not a formalization of polyregularity in Isabelle. It makes no claim about the reverse inclusion.

=== Other resource and language lower bounds
The session `CommonMark_Lower` (Appendix #appx("cm-lower")) shows that the shape of the work bound is not an artifact. All lengths count scalars.
- `rectangular_output`, `quadratic_worst`: a destination of length $n$ and $k$ uses need $n + 4 k + 8$ input scalars and emit at least $k n$ scalars; for every $N >= 26$ some input of length $N$ emits at least $N^2 / 100$.
- `output_steps`, `quadratic_time`: a local step emits at most one scalar, so rendering the diagonal witness of length $5 n + 8$ takes at least $n^2$ steps.
- `streaming_states`, `stream_bits`: an append-only deterministic stream needs at least $2^n$ distinguishable configurations just before the last scalar of an input of length $n + 4$, hence at least $n$ bits.
- `single_tape_time_bound`, `transducer_time_bounds`, `rendering_time_bounds`: every sufficiently large $N$ has an input of length $N$ with output at most $14 N$ and $N^3 <= C dot "time"^2$, for a constant depending on the machine.
- `backtick_runs_observation`, `pairs_iff`, `regular_observation`, `length_nonsemilinear`, `allowed_dfa`, `no_input_dfa`, `inverse_separation`: the Parikh image of a regular restriction of the inverse image, and the set of pairs of input and output lengths, are nonsemilinear; the restricted target is recognized by a two-state DFA but no input DFA recognizes its inverse image.

The crossing-sequence results are instances of the generic theorems `passes_splice` and `crossing_lower_bound` of Part I, and the nonsemilinearity results use the `Semilinear` library. The proofs concern implementations of the displayed models. They do not infer random-access time bounds from single-tape crossing sequences. The streaming argument assumes the emitted prefix cannot be reread or changed.

The time lower bounds hold for arbitrary valid local transducers with the specified relation, without assuming they were compiled from a grammar.

#thm("commonmark_lbt_quadratic")
#thm("commonmark_lbt_linear_output")

The classification combines the certified construction with the depth and length-profile obstructions.

#thm("commonmark_classification")

= Related work <related>
Polyregular functions admit a characterization by string-to-string MSO interpretations in which output positions can be tuples of input positions [8]. Comparison-free polyregular functions also admit inductive and machine presentations [9]. Repeating a word once per input position illustrates polynomial growth, not a separation from these classes. The separation above uses a regular output test instead. Our depth parameter counts nested loops on mutable stacks, not pebbles or the arity of an interpretation.

The CommonMark specification describes a two-phase strategy, with blocks and definitions before inlines [1]. Quadratic expansion is a known implementation concern; `cmark` limits reference expansion to control it [3]. The construction here keeps the specified expansion and bounds the storage used while emitting it. A service may still need an output quota.

Butcher's Lean Markdown implementation [4] reports conformance tests and proofs of escaping and output structure. The present result concerns a single formal definition and the resources for computing its output, and gives neither a sanitization guarantee nor a conformance proof. Forster, Kunze and Wuttke [5] verify programs on Turing machines in Coq, and Balbach [6] uses multitape machines in Isabelle/HOL for the Cook–Levin theorem. Here the machine is a single-tape transducer with a separate write-only output.

= Limitations
- Certification is sufficient for the construction. We do not characterize all linear-bounded transducers.
- Space is certified separately from rank: a grammar needs both the rank on its repetitions and the semantic certificate. The certificate is a proof obligation for each grammar.
- Input and output are finite sequences over fixed finite scalar sets. The constants depend on the grammar, and the step bound is not claimed to be tight.
- For CommonMark, the grammar is the definition. No theorem relates it to the English standard or to the 652 examples, and `migration_compatibility` relates it only to an earlier development. Whether the rules capture the prose requires human review.
- The time and space bounds are for the formal machine, not the exported JVM or JavaScript converter, which runs the optimized interpreter. UTF-8 decoding, the Scala compiler, the runtimes, the browser and the Isabelle code generator are outside the proof.
- The machine may revisit its input and may write nothing before it has read all of it. The result says nothing about one-pass input algorithms.
- The output can be quadratic in the input. Raw HTML is passed through as the rulebook prescribes; no sanitization is claimed.

= Artifact and reproduction
The repository revision in [2] has source fingerprint #read("fingerprint.txt"). From its root, run

```
make proof
make migration
make test
make web-test
make paper
```

The first command checks the sessions and refreshes the Scala export. `make migration` proves the compatibility theorem against the archived earlier development. The others run the regression and corpus suites and typeset the paper and its appendices. The following Python 3 program reproduces the family of the CommonMark case study against the JAR built by `make test`.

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

Appendix #appx("cm") lists the theorems of the CommonMark endpoint theories, Appendix #appx("cm-upper") the upper bounds and Appendix #appx("cm-lower") the lower bounds. The other appendices list selected declarations with links to the theories, in the order of the theory dependencies: Part I, then Part II, then the case study.

#table(columns: 2, align: left, inset: 6pt,
  [Local machines and resources], [`theories/lbt/` (session `LBT`), `theories/library/` (session `LBT_Library`)],
  [Compiler theorem], [`theories/rtg/complexity/Grammar_Resources.thy`],
  [Squaring example], [`theories/rtg/examples/Squaring.thy`],
  [Grammar], [`theories/rtg/grammar/Productions.thy`, `Bounded_Derivations.thy`, `Denotational_Grammar.thy`],
  [Rule equations], [`theories/rtg/grammar/Rulebook_Equations.thy`],
  [Interpreter], [`theories/rtg/interpreter/Phrase_Evaluation.thy`, `Evaluator_Correctness.thy`, `Grammar_Execution.thy`, `Optimized_Evaluation.thy`, `observation/Grammar_Trace.thy`],
  [Interpreter and compiler agreement], [`theories/rtg/RTG.thy`],
  [Verification rules], [`theories/rtg/verification/Phrase_Contracts.thy`, `Contract_Rules.thy`, `Loop_Invariants.thy`, `Grammar_Contracts.thy`],
  [Rulebook], [`theories/commonmark/grammar/Markdown.thy` and the subfolders `lexical`, `blocks`, `inlines`, `rendering`],
  [Relation], [`theories/commonmark/grammar/Denotation.thy`],
  [CommonMark agreement], [`theories/commonmark/Agreement.thy`],
  [Machine], [`theories/commonmark/CM_Machine.thy`],
  [Certification], [`theories/commonmark/certification/Markdown_Certification.thy` and the proof-only families below `certification/`],
  [Migration], [`test/migration/Migration.thy` (`make migration`)],
  [Work bound], [`theories/commonmark/complexity/upper/Upper_Bounds.thy`],
  [Lower bounds], [`theories/commonmark/complexity/lower/Lower_Bounds.thy`],
  [Classification and audit], [`theories/commonmark/complexity/classification/`],
  [Derivation checker], [`theories/commonmark/Derivation_Checker.thy`])

= References
\[1\] John MacFarlane. #emph[CommonMark Spec], version 0.31.2, 28 January 2024. #link("https://spec.commonmark.org/0.31.2/")

\[2\] Masaya Taniguchi. #emph[Isabelle CommonMark]. Isabelle/HOL development, source fingerprint #read("fingerprint.txt"). #link("https://github.com/tani/isabelle-commonmark")

\[3\] CommonMark contributors. #emph[cmark] change log. Entry on reference link expansion, contribution by Nick Wellnhofer, \#354. #link("https://github.com/commonmark/cmark/blob/master/changelog.txt")

\[4\] Paul Butcher. #emph[lean-markdown]. Software and verification notes. #link("https://github.com/paulbutcher/lean-markdown")

\[5\] Yannick Forster, Fabian Kunze and Maximilian Wuttke. Verified programming of Turing machines in Coq. In #emph[Certified Programs and Proofs (CPP)], 2020. #link("https://doi.org/10.1145/3372885.3373816")

\[6\] Frank J. Balbach. The Cook–Levin theorem. #emph[Archive of Formal Proofs], 8 January 2023. #link("https://isa-afp.org/entries/Cook_Levin.html")

\[7\] Mikołaj Bojańczyk. #emph[Polyregular Functions]. 2018. #link("https://arxiv.org/abs/1810.08760")

\[8\] Mikołaj Bojańczyk, Sandra Kiefer and Nathan Lhote. String-to-String Interpretations With Polynomial-Size Output. #emph[ICALP 2019], 106:1–106:14. #link("https://doi.org/10.4230/LIPIcs.ICALP.2019.106")

\[9\] Lê Thành Dũng (Tito) Nguyễn, Camille Noûs and Cécilia Pradic. Comparison-Free Polyregular Functions. #emph[ICALP 2021], 139:1–139:20. #link("https://doi.org/10.4230/LIPIcs.ICALP.2021.139")
