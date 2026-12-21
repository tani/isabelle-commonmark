== How to follow a computation
Consider the reference in Section~1. There are two routes from the
source to its output. The denotational route specifies the required
answer. The machine route explains which data must be live at each step.

=== Recognition
"extractBlocks" collects the definition in the last
line. "Presence" projects its key. On the first
opening bracket "openBracket" records the suffix,
piece height, image flag and epoch. At the matching closer,
"linkEnd" gives a direct target priority. The reference alternative
checks membership of the normalized label in the keys. Success leaves
an indirect address in the inline tree. The epoch update controls which
earlier brackets can still open a link.

=== Denotation
"resolveRefs" traverses the forest, using
"addressOf" on each indirect address. The HTML functions in the same
theory determine the attribute quoting, body and paragraph boundary.
This route defines the output even when complete substitution would
exceed the available workspace.

=== Representation
"store_chain" represents the saved bracket
positions by differences. "encodeDoc"
serializes definitions and syntax. Follow
"word_step" for transitions on words and
"driverL" for the driver over coded values.
The local block and inline interfaces are in
D.5. Their implementations use the structural
codes and auxiliary operations in Appendices E.1--E.4.

=== Emission
In E.5, "linkH" assembles a plan and
"fragH" interprets each command. An indirect URL issues a tag 4
lookup. Its tag 5 title command contributes no characters for an empty
title. The next step can skip this empty result. Follow "chunkStepG",
"playBitsG" and "piece_boundG" to separate the operational state,
the mathematical suffix it denotes and the bound on its storage.

=== Locality
"streamCodeW" runs the send loop.
"compileL" implements tree operations on stacks.
"stackDelta" implements stack operations by
local steps of "stepL". The finite table is an
existential witness. Appendix E gives its lookup semantics and
the exact contract, including the initial layout and terminal condition.

=== Grammar correspondence
Appendix F defines the five production constructors, the resource judgement,
the forward and reverse translations and the CommonMark instance.

=== Coverage
The listings include every project-level datatype, type synonym,
abbreviation, function, defining equation, inductive relation and
production declaration, with the concrete syntax and coding instances.
They also include nine list code equations and selected theorem
statements. Proof scripts, ML command implementations, theory boilerplate,
library definitions, dictionary data and generated Scala are outside
the listings. A theorem statement records a proof obligation discharged
in the artifact. It does not add a transition to the machine.
