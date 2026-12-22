# Lower bounds for CommonMark rendering

This Isabelle/HOL session studies the function `convert` on lists of Unicode scalars. It imports the renderer from `Convert.Converter` and the local machine semantics through `Tape.Run` and `Tape.Sweeps`. All input and output lengths count scalars.

## Reproduction

Use Isabelle2025-2. Run the following commands from the repository root. The verified dependencies are pinned to [b01a483](https://github.com/tani/isabelle-commonmark/tree/b01a483e0e1573f0021dfff3aeb1eba1bf13e0d8).

```sh
sha256sum -c theories/lower/UPSTREAM.sha256
(cd theories/lower && sha256sum -c SHA256SUMS)
isabelle build -v -d . -d theories/lower CommonMark_Lower_Bounds
```

Only the directory `theories/lower/` is added. Its own `ROOT` declares `Convert` as the parent and makes the `Tape` theories available for import. The command checks the imported machine theories with their transitive dependencies. It does not require building the whole upper-bound development or running the example suite.

The session disables both `quick_and_dirty` and `skip_proofs`. The final ML command in `Verified.thy` fails the build if a listed theorem has any transitive oracle dependencies or any undischarged local hypotheses. Explicit semantic premises in universal lower bounds are part of the theorem statements. See `verification.txt` for the successful run.

## Statements

| Theorem | Result |
| --- | --- |
| `rectangular_output`, `quadratic_worst` | A destination of length n and k uses need n + 4k + 8 input scalars and emit at least kn scalars. For every N ≥ 26 some input of length exactly N emits at least N²/100 scalars. |
| `output_steps`, `quadratic_time` | A local step emits at most one scalar. A computation from empty output rendering the diagonal witness of length 5n + 8 takes at least n² steps. |
| `streaming_states`, `stream_bits` | At length N = n + 4, an append-only deterministic stream needs at least 2ⁿ distinguishable configurations just before the last scalar, hence at least n bits of capacity. |
| `single_tape`, `tape_rates`, `rendering_costs` | Every sufficiently large N has an input of length N with output length at most 14N and N³ ≤ C·time². The constants depend only on the machine. The same machine also satisfies the unrestricted quadratic lower bound, generally on different inputs. |
| `run_observation`, `pairs_iff`, `regular_observation` | For explicit regular D and R, the two-letter Parikh image of D ∩ convert⁻¹(R) is nonsemilinear. |
| `allowed_dfa`, `no_input_dfa`, `inverse_separation` | R is recognized by a two-state DFA. No input DFA recognizes its full inverse image. The inverse image is outside any class closed under regular intersection with semilinear two-letter Parikh projections. |
| `fibre_bound`, `length_nonsemilinear` | The unrestricted set of pairs (input length, output length) is nonsemilinear. |

## Proof ideas

### Output growth and length relation

`Links.thy` proves that the existing block reader collects a single reference definition, that each shortcut references it, and that the URL printer preserves the unary destination. The witness consists of the line `[a]:<` followed by n copies of `a` and `>`, a line feed, then `a` followed by k copies of `[a]a`. For a prescribed N use k = floor((N − 8)/5) and n = N − 8 − 4k.

For each fixed input length the finite input alphabet permits only finitely many output lengths. In a semilinear relation with that property, a period with zero first coordinate must have zero second coordinate. Finitely many bases and remaining periods yield a common affine bound. The reference family contradicts that bound.

### The regular observation

Write a for the letter U+0061 and b for a backtick. Let D = a(b⁺a)* and let R contain the outputs with no lowercase U+0063. On D the only source of this letter is a generated code tag. The proof follows the actual inline scanner. It shows that the output belongs to R exactly when the positive backtick run lengths are pairwise distinct. Zero-length runs are allowed separately in the machine proof to pad the input.

Consequently the projected pairs are exactly (1 + length(ns), sum(ns)) for lists ns of distinct positive integers. Every pair (k,m) satisfies k² ≤ 2m + 3k, so no linear subset can have a period increasing k. The first coordinate is unbounded. This rules out a finite union of linear sets. This statement concerns a regular restriction of the inverse image. The unrestricted inverse image is treated separately by `no_input_dfa` and `inverse_separation`.

### Streaming and single-tape time

For the streaming lower bound take prefixes aba followed by a length-n word over letters a and d. The last scalar is either a or b. The two possible outputs first differ immediately after `<p>a`. At most four scalars can have been emitted at the cut. If two prefixes led to the same state, the identical continuation on a and the equal total output lengths would force the two words to coincide. The proof permits knowledge of the total length. It counts all private information accessible after the cut and assumes the emitted prefix cannot be reread or changed.

For single-tape time, bit i selects the pair of run lengths (4i+1,4i+4) or (4i+2,4i+3). Both choices occupy the same width. The left part encodes a bit string and the right part encodes the complement of a second string. The output avoids U+0063 precisely when the strings agree. On the diagonal, equal crossing sequences at any cut in the separating gap would splice two runs into a successful off-diagonal run. The splicing argument uses the local semantics of `stepL`, including output, and records only the arriving control state.

`sum_cuts` counts short sequences and sums over the same diagonal family at every cut. For a fixed machine, order k bits and at least k² gap cells force some run of at least k³/2 steps on an input of order k². Extra gap cells permit every sufficiently large exact length. `raw_layout` instantiates the layout with the original `initial M`. `rendering_costs` assumes a proper machine with finite index and symbol types satisfying `computes M x (convert x)` for every x. The time bounds refer to its actual local transition count from raw input to halt.

### Scope

The development proves lower bounds for implementations satisfying the displayed models. It does not infer random-access time bounds from single-tape crossing sequences. Class-specific closure results for external grammar and transducer models are left outside this session. The class exclusion in `inverse_separation` states its two closure and semilinearity premises explicitly.
