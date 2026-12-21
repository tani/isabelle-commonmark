#strong[Abstract.] A Markdown document can name a long URL once and use it in every link. Its HTML rendering can consequently be quadratic in the source length. We prove in Isabelle/HOL that a deterministic one-head transducer computes the HTML of an executable CommonMark grammar using a linearly bounded work tape and a write-only output. The proof compresses suspended parser states, retains unresolved references in a linear-size document, and compiles that document into commands sharing an ordered definition table. A fixed bound on the output stream’s state permits repeated expansion of the same reference. A verified compilation argument reduces the computation to finite transition rows. Scala exports of the grammar and a document machine reproduce the expected HTML of all 652 examples of CommonMark 0.31.2. The machine theorem quantifies over all inputs to the formal grammar. Agreement with the prose specification is assessed experimentally.

= Introduction
What does it mean to bound the space needed to parse Markdown? Almost any text can be read as a document, since failed markup often survives as ordinary text. A recognizer can therefore miss the computational question entirely. Even a parser that constructs the correct tree leaves open the cost of producing the text that a reader or browser receives.

In the following example both lines of text start in column one. Its last line ends in a newline.

```
[x][r][x][r]

[r]: /aa
```

Both links use a definition that occurs later. The result is

```
<p><a href="/aa">x</a><a href="/aa">x</a></p>
```

Replace the first line by $m$ copies of `[x][r]` and the destination by a slash followed by $m$ copies of `a`. The source has $7 m + 9$ characters. Expanding every link gives $m (m + 17) + 8$ characters, including the final newline. An implementation that stores this whole result on its work tape cannot meet a linear bound.

We show how to retain just enough of the document to produce each successive output bit. The key distinction is between information that determines #emph[whether] a link exists and information that determines #emph[what] it emits. The former is needed during parsing. The latter can remain shared until the output stream reaches the link.

The proof has two independently reusable interfaces. The parser delivers an encoded document of linear size. The output stream accepts any document over the specified cell alphabet and delivers its HTML as an output stream. Their composition gives the machine theorem in Section~2.

= The machine theorem
Let $S = { 0 , dots.h , 1114111 }$, and let $t$ be a fixed tuple of dictionaries for whitespace, punctuation and symbols, case folding, and named entities. The formal input is a list over $S$. This interval includes surrogate code points. Decoding an external UTF-8 byte stream is a separate operation. Write $H_t$ for the HOL function $ H_t (x) = sans("render") (sans("resolveRefs") (sans("parse")_t (x))) . $ The following is the main result of the development \[2\].

#strong[Theorem 1 \(linear workspace)]
For each $t$ there are a finite control set, a finite deterministic table, an initial control and a constant $K$ such that, for every $x in S^(\*)$ of length $n$, the machine halts with output $cal(E) (H_t (x))$ on a tape of exactly $1 + K (n + 1)$ cells. Every reachable configuration has that size, uses the prescribed alphabets and can reach the same terminal configuration. The encoding $cal(E)$ is injective.

Isabelle supplies the following statement directly from the proof context.

#import "isabelle.typ": data, fact
#fact(data.find(x => x.kind == "theorem"))

The separate lemma `htmlBitsW_inj` gives injectivity. The quantifier order is essential. The machine and the coefficient may depend on $t$. No parameter is selected after seeing the document.

#strong[Local transitions]
A row implements a partial function $ delta : Q times Gamma harpoon.rt Q times Gamma times { - 1 , 0 , 1 } times { epsilon.alt , 0 , 1 } . $ The last component appends at most one bit. In HOL a configuration includes the output history so that results can be stated by equality. The transition receives only the control and the scanned cell. It cannot inspect that history. A move beyond a boundary has no successor. The required final control and reachability clauses preclude counting an unintended blocked computation as success.

#strong[Input and output conventions]
A binary tree is encoded by $0$ for a leaf and $1$ followed by the two subtree codes for a pair. The input is a list of trees assigned to characters by a fixed injection on $S$. Finiteness gives a uniform maximum code length. The initial tape contains this encoding followed by blank columns, with its first column marked. The function `treeCode` encodes character numbers in binary with the least significant bit first. The theorem `binary_roundtripL` verifies decoding.

For an output list of natural numbers we use the following code. $ cal(E) ([a_1 , dots.h , a_j]) = (product_(i = 1)^j 1 (10)^(a_i) 0) 0 , $ where the product denotes concatenation. A leading zero ends the list. After a leading one the decoder counts pairs $10$ until the next zero. This deliberately simple code makes the output protocol part of the proof. The Scala driver uses UTF-8 instead.

= An executable grammar with delayed resolution
CommonMark’s parsing strategy first determines blocks and collects reference definitions, then parses inline content with access to those definitions \[1\]. We split the second dependency in two. A sequence of keys controls recognition. An ordered sequence of key–value pairs determines substitution.

#strong[Document production]
Write $f gt.tri g$ for left-to-right composition and $chevron.l f \, g chevron.r$ for two applications to the same input. In a mathematical rendering of the typed productions, the document rule is $ cal(F) & = chevron.l pi_2 gt.tri sans("Presence") , pi_1 chevron.r gt.tri sans("Each") (sans("BuildTree")) ,\
cal(G) & = sans("Normalize") gt.tri sans("Extract") gt.tri chevron.l pi_2 , cal(F) chevron.r gt.tri sans("Document") . $ Here $B$ is a sequence of blocks and $D$ is the definition tape. $sans("Presence") (D) = sans("map") (pi_1 , D)$ preserves the keys in order. $sans("Each")$ supplies the same key environment to every block. If $sans("extractBlocks")_t (sans("normalize") (x)) = (B , D)$, then $ sans("parse")_t (x) = #scale(x: 120%, y: 120%)[\(] D , [thin sans("buildTree")_t (sans("Presence") (D) , b) divides b arrow.l B thin] #scale(x: 120%, y: 120%)[\)] . $ This equation follows from `grammar_result` and `parse_total`. The interpreter returns an option because its runtime values include multiple shapes. The latter theorem rules out failure for the document production on any source.

#strong[An example of the interface]
For the opening example the tape contains one binding from `r` to the destination `/aa` and an empty title. Both link nodes carry $sans("Indirect") (mono("r"))$. If the definition disappears, recognition itself can change. If a second definition for the same key follows the first, the first matching entry still supplies the value. Keeping the ordered tape accounts for this behavior without requiring a verified hash table. A direct link carries its own destination and title.

#strong[What the types establish]
The document language has a datatype of flow expressions. A production command checks the expression and proves its typing judgement. Lower rules include prioritized lexical choice, delimiter compatibility and recursive block operations. For example, $sans("tagName") arrow.r.bar_r sans("Alpha") diamond.stroked.small (sans("AlNum") xor_ell mono("-"))^(\*)$ uses ordered choice inside greedy repetition. The rules require first-order attribute types. A rule body can still use general HOL expressions. Consequently, type checking alone supplies no space bound. Section~5 describes the separate obligation that puts these operations on a finite machine.

#strong[The intermediate contract]
Let $d = sans("parse")_t (x)$ and $E (d) = sans("encodeDoc") (d)$. The theorem `output_linear` supplies a finite-alphabet interface, with finiteness given by `output_finite`: $ sans("set") (E (d)) subset.eq A_t , #h(2em) lr(|E (d)|) lt.eq P_t (lr(|x|) + 1) . $ The output stream accepts every document whose encoding uses $A_t$. It need not reconstruct the parser’s history to establish its own bound.

The alphabet condition matters independently of the length inequality. A list with one cell per block could still hide an unbounded string in a single cell. Here the cells are drawn from a fixed finite set, so the maximum cost of coding one cell is a constant for the entire run and for every other input using the same dictionaries.

= Bounding the parser’s live state
A short final document does not imply a small computation. For example, a stack of open brackets could retain a distinct source suffix at each depth. On a line of $N$ opening brackets these suffixes have quadratic aggregate length. The parser proof therefore represents the suspended work explicitly. Three choices of representation are central.

== Block continuations
Two measures account for progress through a physical line. The first charges four units for a tab because consuming part of a tab can leave several spaces. The second counts nonhorizontal characters. Opening several containers on one line can leave the number of lines unchanged, but each new marker consumes part of the second measure. The block bounds combine these charges with the cost of advancing to a new line.

Suspending a recursive call saves a return instruction and completed siblings. The active computation owns the remaining input and definition tape. A caller need not retain private copies of either. There is a further risk in the recursion bound itself. Saving a fresh unary counter of order $n$ at each of order $n$ levels would invalidate the argument. The block machine stores distances between fuel levels as spent slots. The boundary between active fuel and saved slots moves on descent and return. A return traverses the intervening slots to restore the required budget. The payload bound separately accounts for completed siblings.

== Open brackets
Let $r_0 , h_0 , e_0$ denote the current suffix length, piece-stack height and link epoch. Number the $b$ openers from newest to oldest. For opener $i$ let $r_i , h_i , e_i$ be its saved values. The scanner preserves $ r_(i - 1) lt.eq r_i lt.eq N , #h(2em) h_(i - 1) gt.eq h_i , #h(2em) e_(i - 1) gt.eq e_i . $ Each saved suffix is determined by its length and the shared source. The code writes the three differences in unary using distinct symbols, then one flag for an ordinary or image opener. Its length telescopes: $ sum_(i = 1)^b #scale(x: 120%, y: 120%)[\(] (r_i - r_(i - 1)) + (h_(i - 1) - h_i) + (e_(i - 1) - e_i) + 1 #scale(x: 120%, y: 120%)[\)] lt.eq N - r_0 + h_0 + e_0 + b . $ The lemma `bracket_chain_size` gives this inequality. Including the current position, the scanner bound is $4 N + 1$ cells under the suffix-progress invariant. A left inverse recovers the snapshots. For actual access, `read_one_bracket_correct` permits scanning to one entry and forming just its suffix.

== Emphasis
An emphasis run has an initial width and a residual width. Compatibility uses the initial width only modulo three. The quotient preserves the multiple-of-three test even after part of a run has been consumed. The residual width still determines how many delimiters remain. A run of width $k$ is charged $1 + k$, while completed pieces pay for constructors and character payloads. The reduction proof accounts for intermediate search states as well as the final nested spans.

= Compiling a bounded computation
The proof uses a small first-order language to separate two tasks. A grammar proof establishes a computation on encoded values. A compiler proof implements every such computation with local transitions. This separation matters for higher-order HOL definitions such as folds.

#strong[A resource judgement]
Values are binary trees. Write $parallel u parallel$ for the length of the prefix code of $u$, and $parallel x parallel = parallel sans("wire") (x) parallel$ for a typed value in its structural encoding. The program constructors are $ p : := sans("id") divides sans("unit") divides pi_1 divides pi_2 divides chevron.l p , p chevron.r divides p thin ; thin p divides sans("test") (p , p , p) divides sans("loop") (p) . $ The judgement $k tack.r_E p : u arrow.b.double v$ abbreviates `evalL`. The same budget is used in both premises of a composition. Pair formation also requires that the new pair fit. For example, $ frac(k tack.r_E p : u arrow.b.double v #h(2em) k tack.r_E q : u arrow.b.double w #h(2em) 1 + parallel v parallel + parallel w parallel lt.eq k, k tack.r_E sans("ForkL") med p med q : u arrow.b.double sans("PairL") med v med w) . $ A loop body returns a tagged result or a tagged next state. A finite derivation must reach the result tag. The program existence predicate is $ P tack.r_L A arrow.r.bar B med equiv med exists p , c . med forall x . med P (x) arrow.r.double c thin parallel A (x) parallel tack.r_E p : A (x) arrow.b.double B (x) . $ For example, composing witnesses with constants $a$ and $b$ gives a budget $max (a , a b) parallel A (x) parallel$. The intermediate tree fits the first budget, and its size is the basis for the second. Monotonicity of `evalL` permits both derivations to use their common upper bound. The encodings $A$ and $B$ appear explicitly. This prevents a large mathematical value from being treated implicitly as a single tape cell.

#strong[From grammar steps to a document]
For a finite alphabet $S$, let $I_S$ be the input tree and $O_t$ the list encoding of cells in $A_t$. The theorem `grammar_program` gives $ (lambda x . med sans("set") (x) subset.eq S) tack.r_L I_S arrow.r.bar (lambda x . med O_t (E (sans("parse")_t (x)))) . $ Two local obligations implement the active block operation and one inline scanner step. They are discharged by `builds_activeResultL` and `builds_frontTickL`. The document driver combines such steps with the bounded representations of Section~4. In particular, the driver can accumulate emitted document cells within the linear budget established for the unresolved syntax.

#strong[From trees to four stacks]
The compiler operates on bit stacks $W , X , Y , Z$. To traverse a prefix tree it counts outstanding subtrees in unary. A pair replaces one outstanding subtree by two, and a leaf discharges one. This locates the end of a value even when other data follow it. More precisely, `compileL_correct` turns $k tack.r_E p : u arrow.b.double v$ into a stack program replacing $sans("bits") (u) w$ by $sans("bits") (v) w$ for any suffix $w$, provided each stack has capacity at least $sans("width") (p) k + lr(|w|)$. The multiplier depends only on program syntax. Preservation of the suffix allows nested computations to reuse a stack.

= Rendering without an expanded document
The denotation $H_t$ first resolves the entire tree. Even if a machine can store its input to this phase, substituting a long value at every use may exhaust the tape. We give the output stream a different intermediate representation and prove equality to the original denotation.

== A list of commands and a shared tape
For a document $d$, write $sans("compiled") (d) = (C , D)$. A command consists of a numerical tag and a character field. Let $F_D (c)$ be its expansion. A selection of cases from `fragH` is shown below, with $D [k]$ the first matching destination–title pair, defaulting to two empty lists. $ c & F_D (c) & c & F_D (c)\
(0 , x) & x & (1 , x) & sans("escapeHTML") (x)\
(2 , x) & sans("uri") (x) & (3 , x) & sans("titleAttr") (x)\
(4 , k) & sans("uri") (pi_1 D [k]) & (5 , k) & sans("titleAttr") (pi_2 D [k]) $ Other commands handle code languages, heading levels and list starts. A reference link thus contributes two key fields to the command list. The destination and title remain in $D$. Define $sans("play")_D (C)$ by concatenating $F_D (c)$ in command order.

#strong[Lemma 2 \(command semantics)]
For $(C , D) = sans("compiled") (d)$, $ sans("play")_D (C) = sans("render") (sans("resolveRefs") (d)) . $ The proof of `compiled_correctH` recovers the definitions and block events from $E (d)$. It replaces postfix inline instructions by their plans, then applies the correctness of block rendering. Concatenating plans commutes with playback. This is the algebraic step that allows a parent constructor to wrap its children without resolving their keys.

== Two alternatives without repeated doubling
An image uses the text of its description in an attribute. A surrounding image may require that text again. Similarly, a list item may require different markup depending on tightness. A stack entry therefore retains two alternative plans $u , v$, a raw field $w$ and flags. Bounding the sum anew at each parent would charge the same child twice whenever both alternatives reuse it. The proof assigns the entry weight $ M = 20 + 2 parallel w parallel + max { parallel u parallel , parallel v parallel } . $ The factor two on $w$ covers its use as both a URL key and a title key. Let $P (Y) = 1 + sum_(y in Y) M (y)$, counting stack positions with multiplicity. The lemma `pay_boundsH` proves $parallel Y parallel lt.eq 2 P (Y)$ and $P (Y) lt.eq 20 parallel Y parallel$. Thus both alternatives fit even though only their maximum is charged.

For a fold step $f$ the obligation in `C_stackH` is $P (f (x , Y)) lt.eq P (Y) + 2 parallel x parallel + d_0$ for a fixed $d_0$, together with a bounded implementation of the step. Summing over consumed events charges each event once. The factor two for converting back to actual storage is paid at the outside of this argument, independently of nesting depth.

= A bounded continuation for output
A bound on a single rendering step is insufficient. If every step can multiply the state size by $c$, iteration might cost $c^j$ after $j$ steps. We need an invariant that survives arbitrarily many refills.

#strong[The output stream]
A live state is a triple $s = (b , C , D)$ of pending bits, unprocessed commands and shared definitions. The program `chunkStepG` inspects $b$. If a bit is pending it sends the head and keeps $C$ and $D$. Otherwise it examines the next command $c$ of $C$. A literal command refills the buffer with its bits. A reference command looks up its key in $D$, by a loop that retains the key, and refills the buffer with the bits of the stored field. With no commands remaining the step finishes. The lemma `stream_chunksG` shows that iterating this step from $([] , C , D)$ writes exactly `playBitsG` of $D$ and $C$, the bit encoding of $sans("play")_D (C)$.

#strong[Lemma 3 \(capacity)]
Let $B$ bound the code size of $(C , D)$ and suppose a tape budget $k gt.eq 2 B + 10$. Then every step of `chunkStepG` on a reachable state, drain or refill, is implemented within $k$. In particular a refill with $(c :: C prime , D)$ satisfies $parallel sans("pieceBits") (D , c) parallel lt.eq parallel (c :: C prime , D) parallel$ by `piece_boundG`, since a looked-up field is a member of $D$ or is part of $c$.

#emph[Proof.] The pending bits come from one field, which by `piece_boundG` is no larger than the remaining commands together with $D$. After a refill the command list is a suffix of the old one and $D$ is unchanged, so the bound $B$ persists through arbitrarily many refills. A field may be emitted many times, so the output can be much longer than $B$, but the state never exceeds it. This is `refillG` and `send_bufferG`, combined by induction on the command list in `stream_chunksG`. $square.stroked.tiny$

#strong[Finishing the proof of Theorem 1]
The preparation step `prepareG` and Lemma~3 bound each continuation by a constant times the document code size. Lemma~2 identifies the output of `stream_chunksG`, and `compileCommonMarkG_correct` transfers the result to finite transition rows. Applying it to the grammar result and compiling the emit loop gives the stack program.

Each tape column contains four entries from ${ upright("blank") , 0 , 1 }$ and a first-column flag. Stack tops are at the marked column. Head sweeps implement updates, with one spare column for locating a blank. The program positions and sweep phases yield finite control. Finally, `machine_table` enumerates the finite transition relation and proves that lookup simulates the local machine on reachable states. The stack capacity is bounded by $K (n + 1)$, giving the stated tape length with its spare column. $square.stroked.tiny$

== Linearly bounded attributed transducer grammars

A linearly bounded attributed transducer grammar (LBATG) inherits a tree
and synthesizes a bit string. The tree expression language provides
projections, pairing, tests and iteration. In `PassG p c g` the expression
$p$ transforms the inherited tree $x$ within $c$ times its encoded size.
Its result becomes the inherited attribute of $g$. In `StreamG p c` the
same budget applies to every step, including the last. Each step yields
a leaf or a bit and a continuation tree. The terminal production
`DrainG` emits the prefix code of its input with a workspace factor of one.

For a predicate $R$ on output words, `requiresG` propagates $R$ back
through the productions. A pass requires a bounded evaluation to a tree
satisfying the continuation condition. A stream requires a finite trace
satisfying $R$. The characterization follows by structural induction.

#fact(data.find(x => x.ref == "requiresG_iff"))

The compiler sequences the tree programs and implements the final stream
by a loop. Let $W(p)$ denote the width of the tree compiler. A stream
needs a factor $c W(p)$. A pass needs $c max(W(p), W_G(g))$, where
$W_G(g)$ is the factor of the continuation. Indeed, the two computations
reuse their columns and the intermediate tree fits the first budget.
Induction on derivations gives the stack execution theorem. The finite
control construction then gives the following implication.

#fact(data.find(x => x.ref == "LBATG_to_LBT"))

The CommonMark instance composes normalization, document construction
and streaming serialization. The first pass produces normalized Unicode
text. Block extraction yields a definition tape whose keys are inherited
by every inline traversal. The resulting document satisfies the alphabet
condition for streaming. Normalization compiles to a finite-state scan and the six lexical forms
compile by structural recursion. The initial scan tags the end of the input
so it can close an unfinished row. The document loop appends syntax
fragments. The final stream stores a tagged key for each indirect field
and encodes each definition once. Theorem `chunksGrammarG_correct` proves
the streaming construction correct with coefficient 12.

The compiler `compileCommonMarkG` takes the input alphabet and two local
programs with their bounds. The proof of `certifiedG_exists` establishes
the existence of these programs for each dictionary environment. Extracting
the word transition and plan builder as executable expressions from the
environment remains open. The generated Scala code uses `lbHtml_plan` to
interpret a command plan produced from block events.

#fact(data.find(x => x.ref == "commonmark_LBATG"))

The same local programs work for every finite source alphabet. Applying
the general reduction with the per-letter encoding `symbolL S` yields:

#fact(data.find(x => x.ref == "commonmark_finite_LBT"))

Taking the Unicode range as the alphabet proves Theorem 1.

#fact(data.find(x => x.ref == "commonmark_conditions"))

= Output growth and experimental checks
#strong[Corollary 4 \(paper argument)]
For each fixed $t$, the encoded output has length $O ((n + 1)^2)$. This consequence of the invariants is derived here outside Isabelle.

#emph[Proof.] Put $L = n + 1$. The initial state has encoded size $O (L)$, so the command list has $O (L)$ entries. Each refill consumes at least one command and introduces no commands. After a refill Lemma~3 bounds the buffer by $O (L)$ bits, since every buffered bit occupies at least one position in its structural encoding. Between refills only these bits are drained. Counting the initial bit of each fragment and one final zero gives the claim. $square.stroked.tiny$

This bound concerns output length. Looking up the same key repeatedly, moving between stack positions and skipping empty expansions all incur work that a count of emitted bits does not measure.

== Conformance and cross-checks
We built the three Isabelle2025-2 sessions and compiled the exported Scala with Scala 3.3.4 and Java 21. The test harness verifies the digest and numbering of the CommonMark 0.31.2 corpus before sending Markdown to the executables. Expected HTML stays in the harness. Comparisons use exact UTF-8 bytes, including whitespace and final newlines.

#block[
#figure(
align(center)[#table(
  columns: 2,
  align: (col, row) => (left,right,).at(col),
  inset: 6pt,
  [Check], [Passed / run],
  [Direct grammar against specification examples],
  [652 / 652],
  [Document machine followed by resolution and rendering],
  [652 / 652],
  [Additional document regressions],
  [6 / 6],
  [Normalization machine and tape invariants],
  [659 / 659],
  [Scala.js in Chromium 131 \(direct grammar)],
  [652 / 652],
  [Long inputs through the Scala CLI],
  [10 / 10],
)]
)

]
The direct driver also compares the composed function with its stages. The document driver compares the emitted code, decoded forest and ordered definitions with direct parsing. These comparisons can reveal a different intermediate document even when the HTML is identical. The two exports share HOL definitions, so agreement is a consistency check. The browser test compares the worker’s output string before preview filtering \(Scala 3.7.3, Scala.js 1.20.1).

== Repeated references
We also ran the family from Section~1 with the direct Scala export and checked the entire output against repeated anchor strings. All characters are ASCII, so the measured UTF-8 byte counts equal character counts.

#block[
#figure(
align(center)[#table(
  columns: 6,
  align: (col, row) => (right,right,right,right,right,right,).at(col),
  inset: 6pt,
  [$m$], [2], [16], [64], [256], [1,024],
  [Source bytes],
  [23],
  [121],
  [457],
  [1,801],
  [7,177],
  [HTML bytes],
  [46],
  [536],
  [5,192],
  [69,896],
  [1,065,992],
)]
)

]
These measurements follow the expansion formula in Section~1. We have not mechanized a matching asymptotic lower bound for the executable grammar. The tests measure neither the work tape nor the JVM heap.

= Related work and limits
The CommonMark specification describes a two-phase parsing strategy \[1\]. Its separation of blocks and inlines makes forward references manageable. The additional separation between keys and values here permits a space proof through HTML emission. Quadratic expansion is a known implementation concern. The `cmark` change log records a limit on reference expansion to control it \[3\]. Our construction preserves the expansion prescribed by $H_t$ and bounds the storage used while emitting it. A service may still need an output quota.

Butcher’s Lean implementation of Markdown \[4\] reports conformance tests and proofs concerning escaping and output structure. The present result concerns the resources needed to compute a specified output. It gives no sanitization guarantee. An implementation that preserves raw HTML can meet the machine theorem.

Forster, Kunze and Wuttke \[5\] verify programs over encoded data and their implementation on Turing machines in Coq. Balbach’s Isabelle/HOL development \[6\] uses deterministic multitape machines in a proof of the Cook–Levin theorem. Our construction shares the approach of reasoning above the level of individual transitions. The application here requires a separate output discipline. A compiler that leaves the complete answer on a bounded work tape would lose the desired bound even with constant-factor simulation overhead.

#strong[Which complexity question is answered?]
For this transduction, the machine may revisit the source and delay the first output bit until it has processed the whole document. Streaming applies to the output channel. The result leaves open the memory needed by a one-pass input algorithm. It also leaves open the grammar class of any particular serialization of annotated source strings. That question depends on an encoding and a recognition problem beyond the function computed here.

#strong[Scope of verification]
The classical machine theory checks six results for open premises, local hypotheses and proof oracles throughout their dependencies. The LBATG session applies the same audit to the grammar results. The grammar includes explicit recursion budgets for scanning, delimiter processing and block descent. Its totality theorem applies to those definitions. Equivalence to an independently defined unbounded semantics remains open. Likewise, passing the examples cannot establish agreement with every clause of the English specification on every input. The Scala toolchain, dictionary preparation and byte transport lie outside the machine proof.

= Conclusion
The construction separates three quantities that a direct implementation can easily conflate. These are the size of the unresolved document, the size of the live rendering state and the length of the emitted text. The first two admit linear bounds. The third can grow through repeated use of one definition. A shared tape and a nonincreasing continuation bound let the machine realize the full transformation one bit at a time.

The next verification target is an independent semantics for the priority and recursion rules. A separate engineering question is how to replace the existential symbol assignment with concrete compact codes and obtain usable constants for the resulting transition table. The current theorem establishes existence without enumerating that table in the distributed executable.

= Artifact and reproduction
The repository revision in \[2\] contains the Isabelle sources, the exported Scala modules and the pinned corpus. From its root, run

```
    make paper
    make test
```

The first command checks the sessions, refreshes the exports and typesets the article with its appendices. The second builds the Java archive and runs the regression suites. The following Python 3 program reproduces the separate measurements in Section~8 with that archive.

```
import base64 as b64
import subprocess

for m in (2, 16, 64, 256, 1024):
    src = b"[x][r]" * m + b"\n\n[r]: /" + b"a" * m + b"\n"
    anchor = b'<a href="/' + b"a" * m + b'">x</a>'
    wire = subprocess.check_output(
        ["java", "-Xmx640m", "-jar", "build/CommonMark-HOL.jar",
         "--batch", "--check"], input=b64.b64encode(src) + b"\n")
    html = b64.b64decode(wire)
    assert html == b"<p>" + anchor * m + b"</p>\n"
    print(m, len(src), len(html))
```

The following paths locate the three main interfaces.

#block[
#figure(
align(center)[#table(
  columns: 2,
  align: (col, row) => (left,left,).at(col),
  inset: 6pt,
  [Main theorem],
  [`theories/lbatg/CommonMark_LBATG.thy`],
  [Renderer invariants],
  [`theories/proof/HTML_Renderer.thy`],
  [Document production],
  [`theories/grammar/CommonMark.thy`],
)]
)

]
= References
\(1) John MacFarlane. #emph[CommonMark Spec], version 0.31.2, 28 January 2024. See the sections on reference definitions and links, and the parsing appendix. #link("https://spec.commonmark.org/0.31.2/")

\(2) Masaya Taniguchi. #emph[Isabelle CommonMark]. Isabelle/HOL development, source fingerprint #read("fingerprint.txt"). #link("https://github.com/tani/isabelle-commonmark")

\(3) CommonMark contributors. #emph[cmark] change log. Entry on reference link expansion, contribution by Nick Wellnhofer, \#354. #link("https://github.com/commonmark/cmark/blob/master/changelog.txt")

\(4) Paul Butcher. #emph[lean-markdown]. Software and verification notes. #link("https://github.com/paulbutcher/lean-markdown")

\(5) Yannick Forster, Fabian Kunze and Maximilian Wuttke. Verified programming of Turing machines in Coq. In #emph[Certified Programs and Proofs \(CPP)], 2020. #link("https://doi.org/10.1145/3372885.3373816")

\(6) Frank J. Balbach. The Cook–Levin theorem. #emph[Archive of Formal Proofs], 8 January 2023. #link("https://isa-afp.org/entries/Cook_Levin.html")
