# Depth, inverse images and CommonMark

Run `isabelle build -j 1 -d . -D research` from the repository root with Isabelle2025-2. The sessions use the existing RTG compiler, LBT model and CommonMark parser. They are optional so that the ordinary parser and export builds do not depend on the research theories.

* CommonMark_Emphasis. In Paragraph.thy, commonmark_quadratic proves a worst-case lower bound for every sufficiently large input length N, even with at most 3N output symbols. For a valid single-tape LBT implementing commonmark, put A = 6(number of states + 1) + 1. At N ≥ 26 + 2A there is a document taking t steps with N² ≤ 8A²t. The bridge to convert holds for the entire witness family.
* RTG_Clockwork. See clockwork/README.md for the two stack-program simulations, the restoration of the clock lanes and the explicit grammar compiler.
* RTG_Tapes. Boot.rtg_to_tape and Tape_Grammar.tape_to_rtg simulate two-way local tape heads. Input is preloaded to the right of one head using an injective alphabet map. The tape may be overwritten. The space accounting counts cells on both sides of each head, excluding its current cell. The separate read-only input convention and packing to multiplier 3 are outside these statements.
* RTG_Arithmetic. Minimize studies finite support, exact powers and minimization under a reporting assumption. Inversion encodes unary automata, proves the quantifier forms of regular reflection and effective selection, and recovers enumeration membership from selectors. Size_Inverse converts bounds to selectors and conversely. Marker and Marker_Oracle treat length-preserving binary outputs. These theorems about matrices and signal streams do not by themselves assert completeness for finite RTG descriptions.

## Arithmetic hierarchy results and their scope

RTG_Indices develops two constructions. Injury and Diagonal use movable markers to encode an existential-universal-existential matrix by cofiniteness, decidability and effective inverse selection. Stages and Search construct the evaluator for the last reduction by recursion on earlier stages. Counter and Reporter implement bounded runs of a deterministic counter machine in RTG instructions.

RTG_Reductions connects these constructions to numerical indices and to execution. See Indices.thy and Audit_Indices.thy for the summary statements. The latter checks the listed theorem dependencies for oracles and residual hypotheses during the build. Explicit premises such as freshness and the depth inequality remain part of the statements.

| Theorem | Equivalence checked |
| --- | --- |
| nonhalting_to_certification | A depth-one trap grammar is certified iff the numbered four-counter program never halts on zero. |
| paired_second | The paired existential-universal source predicate is equivalent both to minimization of the event model and to regularity of its unary test. |
| paired_reductions | The paired existential-universal-existential source predicate is equivalent to cofiniteness, decidability in the mask evaluator, and inverse selection in the staged evaluator. The last map always reflects unary regularity. A separate map reflects unary regularity iff the predicate is false. |
| counter_second | For a coded program and finite report mask, eventual silence is equivalent both to minimization of a certified depth h pulse grammar to k < h and to regularity of the true preimage of a certified depth-one one-bit grammar. The minimization predicate fixes the competitor types. |
| counter_third | A certified depth-one grammar reflects unary regularity iff every positive integer eventually divides all reported increments. In the toolsC evaluator, inverse selection is equivalent to a total coded bound for divisibility of the delayed increments. |

The two groups of equivalences use different intermediate objects. The paired maps produce mathematical streams. The counter theorems consume finite programs. A uniform compiler scheduling the matrix searches and their signals as counter reports is still needed to compose them. The finite postprocessing language toolsC takes the increment function as a parameter. No equivalence of all these evaluators to one standard acceptable numbering, computability of every grammar-code map in that numbering, or full oracle-degree classification is asserted here. In particular these results alone do not establish arithmetic completeness for unrestricted finite RTG indices.
