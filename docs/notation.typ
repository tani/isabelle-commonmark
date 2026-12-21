#strong[A typed calculus for CommonMark documents]

A production $f : a arrow.r b$ describes the input and output shapes of a partial computation. The grammar constructs a syntax tree and retains an ordered tape of definitions. Reference resolution and HTML rendering follow separately.

== Composition and shared input
Read $f gt.tri g$ from left to right. Both branches of $chevron.l f \, g chevron.r$ receive the same input. The projections $pi_1$ and $pi_2$ select the first and second components of a pair. The rule for $sans("Each")$ fixes one key environment for the entire block sequence. $ frac(f : a arrow.r b #h(2em) g : b arrow.r c, f gt.tri g : a arrow.r c)\
frac(f : a arrow.r b #h(2em) g : a arrow.r c, chevron.l f \, g chevron.r : a arrow.r b times.o c)\
frac(f : sans("Keys") times.o sans("Block") arrow.r sans("Tree"), sans("Each") (f) : sans("Keys") times.o sans("Blocks") arrow.r sans("Forest")) $

== Document productions
$sans("Extract")$ returns blocks paired with the definition tape. $cal(F)$ derives the key environment from the tape and builds one tree per block. $cal(G)$ retains that same tape alongside the forest. $ cal(F) : sans("Blocks") times.o sans("Tape") arrow.r sans("Forest") & #h(2em) cal(F) = chevron.l pi_2 gt.tri sans("Presence") , pi_1 chevron.r gt.tri sans("Each") (sans("BuildTree"))\
cal(G) : sans("Source") arrow.r sans("Syntax") & #h(2em) cal(G) = sans("Normalize") gt.tri sans("Extract") gt.tri chevron.l pi_2 , cal(F) chevron.r gt.tri sans("Document") $

== Operational reading
Write $t tack.r_g f bullet x arrow.b.double y$ when evaluation with character tables $t$ returns $y$. With $t$ fixed, abbreviate this judgement by $f (x) arrow.b.double y$. $ frac(f (x) arrow.b.double y #h(2em) g (y) arrow.b.double z, (f gt.tri g) (x) arrow.b.double z) #h(2em) quad frac(f (x) arrow.b.double y #h(2em) g (x) arrow.b.double z, chevron.l f \, g chevron.r (x) arrow.b.double (y , z)) $ The pair denotes the value $sans("PairD") #h(0em) y #h(0em) z$. The two rules hold in both directions. Sharing a computation preserves its result, including failure. $ f gt.tri chevron.l g , h chevron.r med tilde.eq med chevron.l f gt.tri g , f gt.tri h chevron.r $ Here $tilde.eq$ denotes equality of evaluation results for every $t , x$. This law makes no claim about equal execution cost.


Provenance. The typing rules and document equations are generated from Isabelle theorems by `Paper.thy`. The operational rules summarize the definition of `evaluate` in `CommonMark.thy`. Theorem `parse_total` shows that the document grammar produces a syntax result for every input. ISABELLE/HOL COMMONMARK / LOWER PRODUCTIONS


#strong[Reading the lower grammar]

The source alphabet is the interval from 0 through 1114111. A lexical judgement $x tack.r p arrow.b.double y$ means that $p$ consumed a prefix of $x$ and left $y$. The judgement $x tack.r p arrow.t.double$ means failure. In the executable semantics these cases are $sans("Some") #h(0em) y$ and $sans("None")$.

== Concatenation and ordered choice
$ frac(x tack.r p arrow.b.double y quad y tack.r q arrow.b.double z, x tack.r p diamond.stroked.small q arrow.b.double z) quad frac(x tack.r p arrow.b.double y, x tack.r p xor_ell q arrow.b.double y) quad frac(x tack.r p arrow.t.double quad x tack.r q arrow.b.double z, x tack.r p xor_ell q arrow.b.double z) $ An opening tag illustrates how these expressions compose. Here $p^(\*)$ is greedy repetition, $p^(?) = p xor_ell epsilon.alt$, and juxtaposition abbreviates $diamond.stroked.small$. $ sans("TagName") & = sans("Alpha") #h(0em) (sans("AlNum") xor_ell mono("-"))^(\*)\
sans("Attr") & = sans("Gap")_1 #h(0em) sans("AttrName") #h(0em) (sans("Gap") #h(0em) mono("=") #h(0em) sans("Gap") #h(0em) sans("AttrValue"))^(?)\
sans("OpenTag") & = mono("<") #h(0em) sans("TagName") #h(0em) sans("Attr")^(\*) #h(0em) sans("Gap") #h(0em) mono("/")^(?) #h(0em) mono(">") $

== Block context
An open path is a sequence of quote or list-item frames. Each frame consumes a prefix of the current line. Indentation uses the absolute column $i$ with tab width $4 - (i med mod med 4)$. A partially consumed tab leaves spaces. A missing prefix can still allow lazy continuation of a paragraph. The ordered definition tape is collected before inline parsing.

== Delimiter compatibility
For a run $a$, write $w_a$ for its original width, $m_a$ for its marker, and $L_a , R_a$ for its eligibility to open and close. The nearest compatible opener must satisfy $ a tilde.op_d b med arrow.l.r.double med & L_a and R_b and m_a = m_b\
 &  and #scale(x: 120%, y: 120%)[\(] not (R_a or L_b) or 3 divides.not (w_a + w_b) or (3 divides w_a and 3 divides w_b) #scale(x: 120%, y: 120%)[\)] . $ Each match consumes two markers on each side when both residual widths permit it, and one otherwise. Only the residual widths change. A successful bracket pair resolves its own delimiter stack before rejoining the enclosing scope. The resulting link records either a direct target or a reference key.


Provenance. This page restates the executable definitions in `Markup`, `Openings`, `Emphasis` and `Inlines`. The notation is condensed by hand. The HTML comparison against 652 examples is an empirical test of the exported program. ISABELLE/HOL COMMONMARK / MACHINE JUDGEMENTS


#strong[From a tree program to a local transducer]

The subscript selects the machine. A turnstile separates the parameters of a run from its changing data. In particular, $k$ bounds the live representation along the run, while $w$ records the emitted word.

== One budget for every premise
Write $parallel x parallel$ for the number of bits in the prefix code of a tree. The pairing rule in `Tree_Programs` uses the same budget in both branches. A new pair needs one bit for the node itself. $ frac(k tack.r_E p : x arrow.b.double y #h(2em) k tack.r_E q : x arrow.b.double z #h(2em) parallel sans("PairL") #h(0em) y #h(0em) z parallel lt.eq k, k tack.r_E sans("ForkL") #h(0em) p #h(0em) q : x arrow.b.double sans("PairL") #h(0em) y #h(0em) z) $ The next judgement asserts the existence of a single program $p$ and a single factor $c$ for the entire domain $P$. Both $A$ and $B$ encode values as trees. $ P tack.r_L A arrow.r.bar B quad arrow.l.r.double quad exists p , c . med forall x . med P (x) med arrow.r.double med c parallel A (x) parallel tack.r_E p : A (x) arrow.b.double B (x) . $ In `Wire`, $A tack.r_C f$ specializes this judgement to the universal domain and $B (x) = sans("wire") (f (x))$.

== A bounded stream of output bits
The following rules describe `streamW`. A leaf signals termination. A pair supplies the next bit and the continuation $r$. $ frac(k tack.r_E p : s arrow.b.double sans("NilL"), k tack.r_H p : s arrow.b.double []) #h(2em) frac(k tack.r_E p : s arrow.b.double sans("PairL") #h(0em) (sans("wire") #h(0em) b) #h(0em) r #h(2em) k tack.r_H p : r arrow.b.double w, k tack.r_H p : s arrow.b.double b \# w) $ The continuation belongs to the bounded state. The emitted prefix is write-only. This distinction permits a reference to expand repeatedly.

== Reading the other relations
#figure(
align(center)[#table(
  columns: 2,
  align: (col, row) => (left,left,).at(col),
  inset: 6pt,
  [$t tack.r_B s arrow.r^(\*) u$],
  [Block transitions with dictionaries $t$],
  [$k tack.r_R s arrow.r^(\*) u$],
  [Delimiter reduction within mass $k$],
  [$t tack.r_D k : s arrow.b.double w$],
  [Document execution with output $w$],
  [$t tack.r_W k : s arrow.b.double w$],
  [Execution on encoded document states],
  [$k tack.r_A p : x arrow.b.double y$],
  [Silent stack action on the first stack],
  [$k tack.r_S p : m - w arrow.r n$],
  [Stack program with initial bank $m$ and final bank $n$],
  [$delta tack.r_T s arrow.r^(\*) u$],
  [Reachability under local table $delta$],
)]
)


Provenance. These formulas restate the Isabelle declarations `evalL`, `builds`, `C` and `streamW`. The main theorem is `commonmark_to_html`.
