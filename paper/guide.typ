== How to follow a computation
Take the input `[x][a]` followed by a blank line and the two definitions `[a]: /first` and `[a]: /second`. The three descriptions treat it as follows.

=== Specification
`spec_normalize` leaves the lines unchanged. `spec_blocks` gives one paragraph and the ordered definitions, with `/first` before `/second`. `spec_resolve` turns the bracket text into a link with the destination of the earliest definition for the normalized label `a`. `spec_render` writes `<p><a href="/first">x</a></p>` and a newline. The relation has no other output.

=== Converter
`normalize` splits the input into lines and `read_blocks` scans them with an explicit container stack. `parse_inlines` receives the definitions in document order and `find_target` selects the first match. `emit_doc` serializes the document. Follow `convert_def`, then `commonmark_convert` for the equivalence with the specification and `commonmark_unique` for the unique output.

=== Transducer grammar
`markdown` names the stages of the block scan and document walk as typed HOL productions. A use can precede its definition: the scan collects definitions before the walk resolves the link. `commonmark_grammar` in `Certification` relates the grammar's source derivations to the specification, with no machine involved. `Machine` then sets `cm_lbt` to `compile_grammar markdown`.

=== Machine
`initial` lays out the endmarked input. The sweeps mark lines and containers, identify the definition spans, resolve the bracket event by comparing labels with marked cursors and then walk the events to write the output. `computes_def` requires an accepting terminal configuration with no successor, and `commonmark_machine` identifies its result with `convert`. The space bound is `reachable_bounds` and the polynomial step bound counts `stepsL`; both are stated in `commonmark_three_way`. For `reference_work_bound` the destination is kept once, and each use rescans the definitions.

=== Derivation checker
`check_derivation_iff` equates the executable check with the stage judgements. It reads the same source and document that the converter returns, and checks the output against the specification in the order `spec_blocks`, `spec_resolve`, `spec_render`.

=== What the listings contain
Appendix B lists the vocabulary and the tape model, Appendix C the specification, D the converter, E the tape compilation and bounds, F the converter correspondence, G the agreement proofs, H the root theories (`Agreement`, `Certification`, `Machine`, `Examples`, `Scala_Export`), I the lower bounds and nonsemilinearity results, J the source grammars (`Grammar`: attributes, tokens, productions, derivations) and K the CommonMark grammar and its scanners (`Markdown`). The listings show types, relations and selected declarations, followed by links to the theories, whose full sources are in the theory browser. Proof scripts and the Unicode data are not listed. A theorem records a proof obligation discharged in the artifact. It does not add a transition to the machine.
