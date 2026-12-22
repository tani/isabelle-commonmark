== How to follow a computation
Take the input `[x][a]` followed by a blank line and the two definitions `[a]: /first` and `[a]: /second`. The three descriptions treat it as follows.

=== Specification
`spec_normalize` leaves the lines unchanged. `spec_blocks` gives one paragraph and the ordered definitions, with `/first` before `/second`. `spec_resolve` turns the bracket text into a link with the destination of the earliest definition for the normalized label `a`. `spec_render` writes `<p><a href="/first">x</a></p>` and a newline. The relation has no other output.

=== Converter
`normalize` splits the input into lines and `read_blocks` scans them with an explicit container stack. `parse_inlines` receives the definitions in document order and `find_target` selects the first match. `emit_doc` serializes the document. Follow `convert_def`, then `commonmark_convert` for the equivalence with the specification and `commonmark_unique` for the unique output.

=== Transducer grammar
The start symbol `Document` is `Call NormalizeInput ⋅ Call Content`, and `Content` is `Call Blocks ⋅ Call Page`. `NormalizeInput` (in `Markdown.Lexical`) turns the raw scalars into line tokens. A link can precede its definition in the input because `Blocks` collects all definitions before `Page` processes the first inline field. `PageItem` chooses `InlineField` for the paragraph text. When printing the link, `PrintPackets` chooses `ReferenceHTML` to retrieve the stored destination. `commonmark_rules` in `Certification` relates the specification to a solution of the production equations, with `E Document` as the meaning of the start symbol. `CM_Machine` compiles the expanded start phrase to `cm_lbt` by the generic `compile_grammar`.

=== A smaller grammar
`Squaring` (session `RTG_Examples`) applies the same compiler theorem, `grammar_resources`, to a grammar with $K = 3$ that has nothing to do with Markdown. Read it first to see the construction without the CommonMark rulebook.

=== Machine
The generic model is `LBT` (Part I): `initialL` lays out the endmarked input and `computesL` accepts. For the case study `initial` lays out the endmarked input. The sweeps mark lines and containers, identify the definition spans, resolve the bracket event by comparing labels with marked cursors and then walk the events to write the output. `computes_def` requires an accepting terminal configuration with no successor, and `commonmark_machine` identifies its result with `convert`. The space bound is `reachable_bounds` and the polynomial step bound counts `stepsL`; both are stated in `commonmark_three_way`. For `reference_work_bound` the destination is kept once, and each use rescans the definitions.

=== Derivation checker
`check_derivation_iff` equates the executable check with the stage judgements. It reads the same source and document that the converter returns, and checks the output against the specification in the order `spec_blocks`, `spec_resolve`, `spec_render`.

=== What the listings contain
#let appx(d) = json("appendix.json").chapters.find(c => c.dir == d).letter
The appendices follow the three parts. Part I: Appendix #appx("library") lists the libraries `Binary_Words` and `Semilinear` and Appendix #appx("lbt") the local machine model, execution, resource bounds and crossing-sequence lower bounds (`LBT`). Part II: Appendix #appx("rtg-grammar") lists the ranked grammars (input attributes, rulebooks, equations, composition, derivations), #appx("rtg-compiler") the tape compilation, #appx("rtg-complexity") the resource bounds, #appx("rtg-examples") the example `Squaring` and #appx("rtg") the endpoint theory `RTG`. Part III: Appendix #appx("cm-syntax") lists scalars, Unicode data and document syntax, #appx("cm-grammar") the CommonMark rulebook with its tokens and lexical normalization (`Markdown`), #appx("cm-spec") the specification, #appx("cm-impl") the converter, #appx("cm-correctness") the correctness proofs, #appx("cm") the endpoint theories (`Agreement`, `Certification`, `CM_Machine`, `Render_Run`, `CommonMark`), #appx("cm-upper") the upper bounds, #appx("cm-lower") the lower bounds and nonsemilinearity results, #appx("cm-classification") the classification and audit and #appx("cm-export") the Scala export. The listings show types, relations and selected declarations, followed by links to the theories, whose full sources are in the theory browser. Proof scripts and the Unicode data are not listed. A theorem records a proof obligation discharged in the artifact. It does not add a transition to the machine.
