#strong[Notation for the CommonMark proofs]

The statements in the paper use the names of the Isabelle theories. This page gives the mathematical reading of those names and the shape of each judgement.

== Data
A scalar is a natural number in $0 .. 1114111$ outside the surrogate range. The source $x$ and output $y$ are lists of scalars. Write $|x|$ for the length of $x$. The block and inline syntax trees form a document $d$. The three descriptions share the constructors and the lexical data of `cli/Unicode.txt`.

== The specification
The relation `commonmark x y` is a composition of four stage judgements. The witnesses are syntax and normalized content, never execution histories.
$ "commonmark"(x, y) <==> exists l, b, r, d. & "normalize"(x, l) and "blocks"(l, b, r) \
  & and "resolve"(r, b, d) and "render"(d, y) $
Here $l$ are the normalized lines, $b$ the blocks, $r$ the ordered reference definitions and $d$ the document with inlines. These correspond to `spec_normalize`, `spec_blocks`, `spec_resolve` and `spec_render`. The block stage orders its alternatives by side conditions on spans and positions. A failed match is a predicate on lower strata, which keeps the rules from being negatively self-recursive. Reference lookup uses the first matching normalized label in $r$, including a definition after the use.

== The converter
The converter is a function and has no witnesses.
$ (b, r) &= "read_blocks"("normalize"(x)) \
  "parse_doc"(x) &= "map"("map_block"("parse_inlines"(r)), b) \
  "convert"(x) &= "emit_doc"("parse_doc"(x)) . $
`read_blocks` scans lines with a stack of open containers. `parse_inlines` $r$ scans leaf text with bracket and delimiter stacks. `emit_doc` serializes the resolved tree in order. The stage lemmas `normalize_agreement`, `read_blocks_iff`, `parse_inlines_iff` and `render_agreement` give the stage-wise equivalences, and `pipeline_composition` combines them into
$ "commonmark"(x, y) <==> "convert"(x) = y . $

== The transducer grammar
`translates G x y b` describes a derivation of `entry G` with peak stack height $b$. The number includes the raw scalar input and every push, including those used to normalize line endings. `generates` forgets the peak:
$ "generates"(G,x,y) <==> exists b. "translates"(G,x,y,b) . $
For a certified grammar, every input admits such a derivation with $b + 2 <= K (|x| + 1)$. Its compiled machine accepts exactly the generated outputs. `derives n p s y t` means that phrase $p$ takes store $s$ to $t$, writes $y$ and makes no push above height $n$.

== The machine
A local table $delta$ of `stepL` instructions maps a control and a scanned cell to a control, a cell, a head move and at most one output scalar. `reachL`$(delta, c, c')$ is reachability by those steps. For a machine $M$ the start configuration $c_0 (M, x)$ is `initial M x`, with the endmarked raw input and a blank workspace. Machine acceptance is
$ "computes"(M, x, y) <==> exists t. & c_0 (M, x) arrow.r^* t and "control"(t) = "Accept" \
  & and "no step from" t and "result"(t) = y . $
A blocked move alone is not success: the control must be `Accept`. The size `tape_size t` excludes the output, so the bound concerns workspace only.

== Quantifier order
In `commonmark_three_way` the machine $M$ and the constants $K$, $C$, $d$ come before $x$ and $y$:
$ exists M, K, C, d. med forall x. & exists m, z. med m <= C (|x| + 1)^d and c_0 (M, x) arrow.r^m z and "control"(z) = "Accept" and "no step from" z and "result"(z) = "convert"(x) \
  & and "computes"(M, x, "convert"(x)) \
  & and (forall t. med c_0 (M, x) arrow.r^* t ==> "tape_size"(t) = K (|x| + 1)) $
This is the time, totality and workspace part of the theorem. The space bound includes both endmarkers even for empty input. The natural numbers $C$ and $d$ are fixed before the input; the $m$ local steps count normalization, work-tape sweeps and output.

#table(columns: 2, align: left, inset: 6pt,
  [$x arrow.r^* y$], [Reachability by local steps, `reachL`],
  [$x arrow.r^m y$], [Exactly $m$ local steps, `stepsL`],
  [$c_0 (M, x)$], [Initial configuration, `initial M x`],
  [$K (|x| + 1)$], [Tape size, both endmarkers included],
  [`computes`], [Accepting terminal configuration with the given result],
  [`finite_control`], [Finite control, finite alphabet and finite table],
  [`alphabet_ok`], [A configuration uses only the declared alphabet],
)

Provenance. The relations restate `Specification`, `Converter`, `Productions`, `Composition`, `Run`, `Sweeps` and the statements of `Certification`, `Machine` and `Agreement`. The abbreviations of the stages are shortened for display.
