#strong[Notation for Ranked Transduction Grammars for Linear-Bounded Transducers]

The statements in the paper use the names of the Isabelle theories. This page gives the mathematical reading of those names and the shape of each judgement. The grammar theory is the main subject; `RTG_Examples.Squaring` (multiplier $K = 3$) is a small general example and CommonMark, with $K = 46000000$, the larger case study.

== Data
A scalar is a natural number in $0 .. 1114111$ outside the surrogate range. The source $x$ and output $y$ are lists of scalars. Write $|x|$ for the length of $x$. The lexical data (space and punctuation ranges, case folding, entities) come from `cli/Unicode.txt`.

== The specification and the converter
There is one source definition, the grammar `markdown` (rulebook `Markdown.markdown_rules`, described below). The specification is its translation relation and the converter runs it:
$ "commonmark"(x, y) <==> "generates"("markdown", x, y) quad ("grammar/Denotation.thy") \
  "convert"(x) = "the"("execute"("markdown", x)) . $
The interpreter `execute` evaluates the expanded start phrase with a rank-checked loop bound of $2B + 1$ iterations per repetition (`evaluate B p s`). `commonmark_agreement` in `Agreement` states
$ "commonmark"(x, y) <==> "convert"(x) = y <==> "computes"(M, x, y) , $
where $M$ is the compiled machine `cm_lbt`. No separate specification, parser or serializer exists. `Markdown_Certification` proves existentially that every input has a derivation (`markdown_derives`, `markdown_derivation`, `markdown_certified`) from proof-only state and size invariants, without executing or compiling. The correspondence of the grammar with the prose of CommonMark 0.31.2 rests on human review, not on proof.

== The transducer grammar
A grammar is `Grammar` multiplier, raw lane, raw code, start symbol and rulebook; it is well formed iff $3 <= K$, the raw code is injective, the rulebook is scoped and the start symbol is defined. A terminal is an atomic action on the stack store. A nonterminal is a name $X$ of the grammar's symbol type. A rulebook is a list of rules $X := p$, start-first, where the right-hand side $p$ is an atomic terminal action (`Epsilon`, `Save`, `DropTop`, `EmitScalar`), a call $X'$ to a later name, a concatenation, an alternative, an observation that selects a right-hand side by the visible stack heads, or a ranked repetition. The rules are read as simultaneous equations: with $E$ the meaning of each name and $I_E (p)$ the translation of $p$ in which every call $X'$ means $E(X')$,
$ E(X) = I_E (p) quad "for every rule" X := p . $
In Isabelle $E$ is `rule_meaning rs` and $I_E (p)$ is `interpret_rhs E p`. Every equation is read against the same $E$; the order of the list only fixes scoping, because a rule calls only later names. `expand_rules` inlines the calls to give the terminal phrase `start_phrase G`, the syntactic counterpart that the compiler uses.

`translates G x y b` interprets `start_phrase G` (the expansion of `Call (start_symbol G)`) on the raw scalar word $x$ with peak stack height $b$. The height includes the raw input and every push. There is no separate initial normalization stage; for Markdown it is the first rule, `NormalizeInput`, of `Document`, followed by `Content`. `generates` forgets the peak:
$ "generates"(G,x,y) <==> exists b. "translates"(G,x,y,b) . $
For a certified grammar, every input admits such a derivation with $b + 2 <= K (|x| + 1)$. Its compiled machine accepts exactly the generated outputs. `derives n p s y t` means that phrase $p$ takes store $s$ to $t$, writes $y$ and makes no push above height $n$.

== The machine
The generic model is the session `LBT` (Part I of the paper); `computes` below is its acceptance relation `computesL` specialized by the CommonMark machine.

A local table $delta$ of `stepL` instructions maps a control and a scanned cell to a control, a cell, a head move and at most one output scalar. `reachL`$(delta, c, c')$ is reachability by those steps. For a machine $M$ the start configuration $c_0 (M, x)$ is `initial M x`, with the endmarked raw input and a blank workspace. Machine acceptance is
$ "computes"(M, x, y) <==> exists t. & c_0 (M, x) arrow.r^* t and "control"(t) = "Accept" \
  & and "no step from" t and "result"(t) = y . $
A blocked move alone is not success: the control must be `Accept`. The size `tape_size t` excludes the output, so the bound concerns workspace only.

== Quantifier order
In `commonmark_three_way` the machine $M$ and the constants $K$, $C$, $d$ come before $x$ and $y$:
$ exists M, K, C, d. med forall x. & exists m, z. med m <= C (|x| + 1)^d and c_0 (M, x) arrow.r^m z and "control"(z) = "Accept" and "no step from" z and "result"(z) = "convert"(x) \
  & and "computes"(M, x, "convert"(x)) \
  & and (forall t. med c_0 (M, x) arrow.r^* t ==> "tape_size"(t) = K (|x| + 1)) $
This is the time, totality and workspace part of the theorem. The space bound includes both endmarkers even for empty input. The natural numbers $C$ and $d$ are fixed before the input; the $m$ local steps count work-tape sweeps and output. For a general grammar $d = 1 + h$ and $C = (2 + w)(2K + 3)^d$.

#table(columns: 2, align: left, inset: 6pt,
  [$x arrow.r^* y$], [Reachability by local steps, `reachL`],
  [$x arrow.r^m y$], [Exactly $m$ local steps, `stepsL`],
  [$c_0 (M, x)$], [Initial configuration, `initial M x`],
  [$K (|x| + 1)$], [Tape size, both endmarkers included],
  [`computes`], [Accepting terminal configuration with the given result],
  [`finite_control`], [Finite control, finite alphabet and finite table],
  [`alphabet_ok`], [A configuration uses only the declared alphabet],
)

Provenance. The relations restate `Denotation`, `Productions`, `Rulebook_Equations`, `Bounded_Derivations`, `Phrase_Evaluation`, `Grammar_Execution`, `Sweep_Simulation` (sessions `RTG` and `CommonMark_Grammar`), `LBT_Execution`, `Transduction` (session `LBT`) and the statements of `Markdown_Certification`, `CM_Machine` and `Agreement`; the verification rules are in `theories/rtg/verification`. The abbreviations of the stages are shortened for display.
