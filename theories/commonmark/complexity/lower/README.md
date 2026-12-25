# Lower bounds for CommonMark rendering

The public bounds concern the relation `commonmark` on lists of Unicode scalars. The witness theories derive `commonmark x y` for explicit pairs by composing local contracts, namely a chain of `bc_step` steps (`bc_run`) ending in `bc_result` and a chain of `cvi_move` steps (`cvi_runs`, `cvi_field`), through `commonmark_paragraph`; they never unfold `convert`. `commonmark_convert` (`convert xs = the (execute markdown xs)`) then only transfers the stated outputs to the functional form of the same theorems. The machine model comes from `LBT`. All input and output lengths count scalars.

## Checking the proofs

Run `make lower` from the project root with Isabelle2025-2. The equivalent
Isabelle command is `isabelle build -o parallel_proofs=0 -d . CommonMark_Lower`.
The project [ROOT](../../../../ROOT) also includes the session in `make proof`.

[Lower_Bounds](Lower_Bounds.thy) imports the four branches below, proves
`commonmark_lbt_lower` and `rendering_depth_spec`, and checks the listed theorems for oracle dependencies
and local hypotheses. The build disables `quick_and_dirty` and `skip_proofs`.

## Reading order

Start with [Paragraph_Rendering](witnesses/Paragraph_Rendering.thy) for the paragraph and inline
lemmas. The reference family and the backtick family share those lemmas.
[Binary words](../../../library/Binary_Words.thy) supplies the counting lemmas for
both the DFA and tape arguments. [Semilinear](../../../library/Semilinear.thy)
provides a common definition for the two nonsemilinearity proofs.
Both theories import only Isabelle/HOL Main.

| Result | Theories |
| --- | --- |
| Output growth and length pairs | [Reference growth](witnesses/Reference_Growth.thy), [semilinear relations](../../../library/Semilinear.thy), [length profile](language/Length_Profile.thy) |
| Regular observations | [Backtick runs](witnesses/Backtick_Runs.thy), [Parikh](language/Parikh.thy), [equality encoding](witnesses/Equality_Grid.thy), [inverse images](language/Inverse_Image.thy) |
| One-pass space | [Backtick runs](witnesses/Backtick_Runs.thy), [streaming](Streaming.thy) |
| Single-tape time | [Crossings](../../../lbt/Crossing_Sequences.thy), [splicing](../../../lbt/Splicing.thy), [averaging](../../../lbt/Crossing_Counting.thy), [hard inputs](tape/Hard_Inputs.thy), [rates](tape/Grid_Size_Growth.thy), [machine bounds](tape/Tape_Lower.thy) |

## Statements

| Theorem | Result |
| --- | --- |
| `rectangular_output`, `quadratic_worst` | A destination of length n and k uses need n + 4k + 8 input scalars and emit at least kn scalars. For every N ≥ 26 some input of length exactly N emits at least N²/100 scalars. |
| `rendering_depth_spec` | By `quadratic_depth` from [RTG.Grammar_Resources](../../../rtg/complexity/Grammar_Resources.thy), every certified grammar over finite lanes and stack letters denoting `commonmark` has repetition depth at least two. |
| `output_steps`, `quadratic_time` | A local step emits at most one scalar. A computation from empty output rendering the diagonal witness of length 5n + 8 takes at least n² steps. |
| `streaming_states`, `stream_bits` | At length N = n + 4, an append-only deterministic stream needs at least 2ⁿ distinguishable configurations just before the last scalar, hence at least n bits of capacity. |
| `single_tape_time_bound_spec`, `commonmark_lbt_lower` | Every sufficiently large N has an input of length N with output length at most 14N and N³ ≤ C·time². The constants depend only on the machine. The same machine also satisfies the unrestricted quadratic lower bound, generally on different inputs. |
| `backtick_runs_observation`, `pairs_iff`, `regular_observation` | For explicit regular D and R, the two-letter Parikh image of D ∩ commonmark⁻¹(R) is nonsemilinear. |
| `allowed_dfa`, `no_input_dfa`, `inverse_separation` | R is recognized by a two-state DFA. No input DFA recognizes its full inverse image. The inverse image is outside any class closed under regular intersection with semilinear two-letter Parikh projections. |
| `fibre_bound`, `length_nonsemilinear` | The unrestricted set of pairs (input length, output length) is nonsemilinear. |

## Proof ideas

### Output growth and length relation

[Reference_Growth](witnesses/Reference_Growth.thy) proves `reference_derivation`, `commonmark (documentN n k) (reference_html n k)`, by exhibiting the block-step chain that collects one definition and the inline-step chain that resolves each shortcut; the printed events keep the unary destination, and `reference_unique` identifies the only output. The witness consists of the line `[a]:<` followed by n copies of `a` and `>`, a line feed, then `a` followed by k copies of `[a]a`. For a prescribed N use k = floor((N − 8)/5) and n = N − 8 − 4k.

For each fixed input length the finite input alphabet permits only finitely many output lengths. In a semilinear relation with that property, a period with zero first coordinate must have zero second coordinate. Finitely many bases and remaining periods yield a common affine bound. The reference family contradicts that bound.

### The regular observation

Write a for the letter U+0061 and b for a backtick. Let D = a(b⁺a)* and let R contain the outputs with no lowercase U+0063. On D the only source of this letter is a generated code tag. The proof follows the actual inline scanner. It shows that the output belongs to R exactly when the positive backtick run lengths are pairwise distinct. Zero-length runs are allowed separately in the machine proof to pad the input.

Consequently the projected pairs are exactly (1 + length(ns), sum(ns)) for lists ns of distinct positive integers. Every pair (k,m) satisfies k² ≤ 2m + 3k, so no linear subset can have a period increasing k. The first coordinate is unbounded. This rules out a finite union of linear sets. This statement concerns a regular restriction of the inverse image. The unrestricted inverse image is treated separately by `no_input_dfa` and `inverse_separation`.

### Streaming and single-tape time

For the streaming lower bound take prefixes aba followed by a length-n word over letters a and d. The last scalar is either a or b. The two possible outputs first differ immediately after `<p>a`. At most four scalars can have been emitted at the cut. If two prefixes led to the same state, the identical continuation on a and the equal total output lengths would force the two words to coincide. The proof permits knowledge of the total length. It counts all private information accessible after the cut and assumes the emitted prefix cannot be reread or changed.

For single-tape time, bit i selects the pair of run lengths (4i+1,4i+4) or (4i+2,4i+3). Both choices occupy the same width. The left part encodes a bit string and the right part encodes the complement of a second string. The output avoids U+0063 precisely when the strings agree. On the diagonal, equal crossing sequences at any cut in the separating gap would splice two runs into a successful off-diagonal run. The splicing argument uses the local semantics of `stepL`, including output, and records only the arriving control state.

`crossing_lower_bound` counts short sequences and sums over the same diagonal family at every cut. For a fixed machine, order k bits and at least k² gap cells force some run of at least k³/2 steps on an input of order k². Extra gap cells permit every sufficiently large exact length. `raw_layout` instantiates the layout with the original `initial M`. `commonmark_lbt_lower` assumes `validL M` and `computesL M x y ⟷ commonmark x y` for every x and y, not a particular compiler or program format. The time bounds refer to its actual local transition count from raw input to halt.

### Scope

The development proves lower bounds for implementations satisfying the displayed models. It does not infer random-access time bounds from single-tape crossing sequences. Class-specific closure results for external grammar and transducer models are left outside this session. The class exclusion in `inverse_separation` states its two closure and semilinearity premises explicitly.
