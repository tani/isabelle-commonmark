# Ranked Transduction Grammars for Linear-Bounded Transducers: proof guide

The project has three parts: Part I (sessions `LBT_Library`, `LBT`) defines local bounded transducers, their execution and resource lower bounds over HOL only; Part II (`RTG`, `RTG_Examples`) builds grammars and their compiler on `LBT`; Part III is CommonMark. The primary contribution is the grammar theory below: scoped rulebooks with
ranked repetition, their equational meaning, expansion, and compilation of a
certified start phrase to a finite-control machine with a linear work tape and a
polynomial step bound. It does not assert that every linear-bounded transducer
has such a grammar. [`RTG_Examples.Squaring`](../theories/rtg/examples/Squaring.thy) is a
small general example (`K = 3`). CommonMark is the larger case study (only
there `K = 46000000`), described in this guide's remaining sections.

The session `CommonMark` relates three views of one CommonMark 0.31.2
definition over finite sequences of Unicode scalar values. The grammar
`markdown` (rulebook `Markdown.markdown_rules`) is the only source definition;
there are no separate specification, converter or correspondence sessions.

| View | Theory | Content |
|---|---|---|
| `commonmark x y` | [Denotation](../theories/commonmark/grammar/Denotation.thy) | `commonmark = generates markdown`: the translation relation of the grammar over raw scalars. |
| `convert x` | [Agreement](../theories/commonmark/Agreement.thy) | `convert xs = the (execute markdown xs)`, evaluated by the interpreter described below. |
| `cm_lbt` | [CM_Machine](../theories/commonmark/CM_Machine.thy) | `compile_grammar markdown`: fixed finite-control machine on one tape of fixed-alphabet cells, started from the endmarked raw input. It compiles the expanded start phrase of the grammar to local `stepL` instructions of [Core](../theories/lbt/LBT_Machine.thy), each emitting at most one scalar. The compiler is unchanged. |

`commonmark_agreement` in [Agreement](../theories/commonmark/Agreement.thy) states
that `commonmark`, `convert` and `computesL (as_lbt cm_lbt)` coincide.
`commonmark_equivalence`, `commonmark_convert`, `commonmark_unique`,
`commonmark_three_way` and the upper and lower bounds are retained.

## Rule notation

`make grammar` writes `build/CommonMark.bnf` from the theory sources. This is
a reading edition, not an extra grammar to maintain. Start at
[Declarative_CommonMark](../theories/commonmark/certification/Declarative_CommonMark.thy):

```isabelle
rtg_relation markdown_document :: "source ⇒ document ⇒ html ⇒ bool" where ‹
  document_rule(input, tree, output) ::=
    bc_result (normalize input) outline refs;
    list_all2 (rel_block (cvi_field refs)) outline tree;
    output = walk True (block_stream (inline_stream False) False tree)
›
```

The semicolons separate premises. The same `refs` annotates every paragraph
and heading, so a definition later in the document can resolve an earlier
link. `declarative_commonmark` proves `commonmark xs ys ⟷ (∃tree.
markdown_document xs tree ys)` in both directions, for all inputs. This is
a characterization of the grammar's output, not a second exported converter.

### Declarative productions

- `rtg_structure` creates datatypes and type synonyms from alternatives.
  `Block(a)` is parameterized by the type of a text field; `*` and `?`
  form lists and options. `Outline ::= Block(source)*` and
  `Document ::= Block(Inline*)*` share the same block constructors.
- `rtg_relation` declares an inductive relation. Each left-hand name is
  an introduction rule; arguments are the conclusion's parameters. `empty`
  requires no premises. The usual cases and induction rules are generated.
- `rtg_attribute` binds a production to a HOL name and type. For example
  `AtxHeadingStart(xs)` defines `bc_atx xs` and names its equation
  `AtxHeadingStart_rule`. `choose` tests guards in order, ending in `_`;
  `match` selects a pattern. Branch labels describe the alternatives.
  `try (e) as (p) { … } otherwise { … }` binds the payload of `Some`;
  `from` binds a single pattern. `run` captures a maximal prefix's length
  and remainder, not just a prefix short enough to pass a later bound.
  `span_run` uses `dropWhile` for the remainder. `let`, `test`, `exists`
  and `result` express local attributes, conditions, witnesses and outputs.
  Leaf expressions and predicates are typed Isabelle terms.
- `rtg_cases`, `rtg_primitive` and `rtg_recursive` give pattern equations
  to `fun`, `primrec` and `function` respectively. Recursive rules such as
  `bc_chain` retain their explicit termination proofs. `rtg_terminals`
  defines a table of symbols of one type.
- `rtg_lexemes` compiles ordered prefix alternatives into a decision on
  the input. In [Short_Lexemes](../theories/commonmark/grammar/inlines/Short_Lexemes.thy),
  `Escape ::= Backslash c:ascii_punct => Text(c)` binds the punctuation
  character and consumes two symbols. `Literal` handles unmatched input.
- `rtg_template` defines mutually recursive event streams; `rtg_output`
  defines supporting attributes. `rtg_emission` binds the output vocabulary.
  Quoted HTML is looked up in the `rtg_literals` table. `render` preserves
  the current mode; `plain` requests image-description text.

```isabelle
render Emphasis(xs) ::= "<em>" render xs "</em>"
plain  Emphasis(xs) ::= render xs
```

### Ranked implementation

`RTG.RTG_Syntax` (`theories/rtg/syntax`, imports `Productions`) defines the
underlying machine-oriented notation. `rtg_end` terminates a
rulebook or fragment (it is not a semicolon). The words `push`, `pop`, `while` etc.
are recognised by the parser as identifiers, not global keywords.

```isabelle
rtg_rules pair_rules :: "(bool,unit,unit,unit) rulebook" where
    False ::= True
  and True ::= emit "()"
rtg_end
```

[Markdown.thy](../theories/commonmark/grammar/Markdown.thy) declares a complete
grammar. A smaller example that copies its input from a single stack:

```isabelle
rtg_grammar copier :: "(copy_nt,unit,bool,bool,bool) grammar"
  nonterminals copy_nt rules copy_rules :: "(copy_nt,unit,bool,bool) rulebook"
  start CopyWord capacity "2" input "()" encode "id" where
      CopyWord ::= CopyBit* [decreases "()"]
  and CopyBit  ::= inspect "v" (emit "the (v ())" pop "()")
rtg_end
```

- `rtg_rules name :: "type" where` introduces a whole rulebook: production lines
  `Name ::= BODY` separated by `and`, with one `rtg_end` for the rulebook. A bare
  uppercase name in a body is a `Call` of that nonterminal; adjacent atoms are a
  right-associated concatenation; an embedded `‹HOL›` cartouche is a native rhs.
- `rtg_grammar name :: "type" nonterminals T rules R :: "type" start S capacity "c" input "i" encode "e" where`
  generates the nonterminal datatype `T`, the rulebook `R` and the grammar.
  The command checks calls against declaration order and proves `name_scoped`
  in HOL, including calls embedded in native expressions.
- In a production body, `X* [decreases "Inl PgPlan"]` abbreviates a guarded loop over
  nonterminal `X` whose progress is the stated lane measure (e.g. `PageItem* [decreases "Inl PgPlan"]`).
  `A when "guard" | B otherwise` as a body selects a branch by a native guard, e.g.
  `FixedEvent when "λv. planned_event (page_heads v PgPlan) ≠ None" | InlineField otherwise`
  is an `Alternative` that calls `FixedEvent` if the guard holds on the visible heads and
  `InlineField` otherwise.
- `rtg_fragment name :: "type" where "name args" ::= BODY rtg_end` defines a scanner
  phrase. Adjacent atoms are `Follow` (`;;`), parentheses keep the original grouping.
  Atoms: a nullary phrase name or `‹HOL phrase›`; `push "lane" "value"`,
  `pop "lane"`, `emit "term"`, `empty`;
  `while "guard" decreases "lane" (BODY)` (also `increases`, `decreases2 "i" "j"`);
  `if_top "guard" (BODY) else_top (BODY)` (a `Predict` on the visible heads);
  `inspect "v" (BODY)` (`Predict (λv. BODY)`);
  `when_top "bool" (BODY) otherwise_top (BODY)` (an `if` on a Boolean term);
  `case_top "term" on "pattern" (BODY) on "pattern" (BODY)` (a `case` on a term);
  `bind_top "window lane n" "w" (BODY)` (`window lane n` applied to `λw. BODY`);
  `let_top "x" "expr" (BODY)` (`let x = expr in BODY`).
- `rtg_token`, `rtg_predicate` and `rtg_render name :: "type" where "name args" ::= "HOL rhs" rtg_end`
  define pure HOL functions (lexical tokens, predicates, rendering). The right-hand side may also be
  nested conditionals `"rhs1" when "guard1" | "rhs2" otherwise`.
- `rtg_class` compares a numeric projection to ASCII ranges or decimal code points,
  e.g. `"ascii_digit c" ::= "point c" in ["0" - "9"]`. `rtg_literals` defines
  a constructor table via a HOL encoding, e.g. `EmOpen ::= "<em>"` via `ascii`.
  For the generated equations see `ascii_digit_def` and `tag_bytes.simps`.

The ATX heading scanner in `blocks/Fence.thy` applies this token to a seven-cell
window. It returns the length of the maximal run, not just the longest allowed
prefix. Seven hashes, or a nonblank character immediately after the hashes, fail.

```isabelle
rtg_token atx_result :: "scalar list ⇒ nat option" where
  "atx_result xs" ::=
    prefix_run "xs" via "point" "#" [1,6] followed_by "horizontal"
rtg_end
```

`switch_top "c" via "scalar_of"` selects the first matching `on` branch from a
character table (see `inlines/Lexeme_Dispatch.thy`). It tests a bound character without an
extra machine observation. In quoted HOL expressions, `ASCII ''#''` expands to
the natural number 35. A `prefix_run` operates on a list value; it does not
grant the machine unbounded lookahead.

## From a source grammar to a machine

A source grammar combines atomic terminals and named nonterminals.
Scanner phrases provide a way to write the call-free parts of a rule.

**Scanner phrases.** [Productions](../theories/rtg/grammar/Productions.thy)
defines the phrase language `phrase`, the typed scanner actions on the
stack store: `Silent`, `Store`, `Discard`, `Yield`, `Follow` (`;;`),
`Predict` and `Repeat`. A phrase mentions no names. `Follow` threads the
store and concatenates output; `Predict` chooses a branch from the visible
stack heads; `Repeat` is guarded recursion with a progress measure on each
continuing iteration. `Yield` writes a scalar without pushing it on a work
stack. Local scanner phrases in `theories/commonmark/grammar` are still written with
these combinators; `inline_rhs` embeds such a phrase as rule syntax
(`Predict` becomes `Observe`, `Repeat` becomes `Many`, `Follow` becomes
`Cat`) with no calls and only atomic terminals, and `expand_inline` proves
that expansion recovers the phrase.

**Nonterminals and rules.** The symbol type `'v` of a grammar names its
nonterminals. A right-hand side `rhs` is one of

- `Terminal a`, an atomic action `a`: `Epsilon`, `Save i a`, `DropTop i` or
  `EmitScalar c`;
- `Observe f`, a choice of right-hand side by the visible stack heads, for
  data-dependent choices;
- `Call X`, a use of the nonterminal `X`;
- `Cat p q`, concatenation;
- `Alternative t p q`, a choice by the predicate `t` on the stack heads (`tops`);
- `Many r t p`, repetition of `p` while `t` holds, with the `loop_rank` `r`
  as the progress measure.

A rulebook is a list of pairs `(X, p)` of a nonterminal and its right-hand
side, written start-first: a rule calls only names defined later in the list.
`mentions p` is the set of nonterminals called in `p`, and `scoped rs`
requires that each rule's name is fresh for the rules after it and that its
calls lie among their names. Calls cannot be recursive. Repetition is
ranked in `Many`.

**Meaning as simultaneous equations.** `interpret_rhs E p` is the
translation of `p` when `E X` is the translation of each called `X`.
`rule_meaning rs` assigns a translation to each name. For every rule
`(X, p)` of a scoped rulebook it satisfies the equation
`rule_meaning rs X = interpret_rhs (rule_meaning rs) p`. These equations
form one simultaneous system: every right-hand side is read against the
same assignment, and the order of the list only fixes the scoping.
[Rulebook_Equations](../theories/rtg/grammar/Rulebook_Equations.thy) proves existence
(`rule_meaning_satisfies`), uniqueness on defined names
(`rule_meaning_unique`) and invariance under any reordering that preserves
scope (`rule_order_independent`).

**Expansion.** `expand_rhs` and `expand_rules` are the syntactic
counterparts: they replace each `Call` by the expansion of its rule and
produce a call-free phrase. `start_phrase G` is
`expand_rules (productions G) (start_symbol G)`. The expansion preserves
output, store and peak, so the derivations of `start_phrase G` are those of
the rulebook's meaning.

A grammar is `Grammar multiplier raw_lane raw_code start_symbol productions`.
`well_formed G` holds iff `3 ≤ multiplier G`, `inj (raw_code G)`,
`scoped (productions G)` and ``start_symbol G ∈ fst ` set (productions G)``.
There is no token lane, decoder or prefix.

[Stack_Attributes](../theories/rtg/grammar/Stack_Attributes.thy) holds the stack stores and
their lemmas: `peek`, `fits`, `loop_rank`, `decreases` and `transfer_store`.
## Interpreter

[Phrase_Evaluation](../theories/rtg/interpreter/Phrase_Evaluation.thy) defines
`evaluate B p s`, an executable evaluator of a phrase `p` in store `s`. Each
`Repeat` loop runs at most `2*B + 1` iterations. After each body that leaves
the guard true, the rank must decrease. The terminating body need not decrease it.
`evaluate_sound` (parts 1 and 2) shows that a result is a derivation and
`evaluate_complete` that every derivation within the budget is found.
[Evaluator_Correctness](../theories/rtg/interpreter/Evaluator_Correctness.thy) and
[Grammar_Execution](../theories/rtg/interpreter/Grammar_Execution.thy) lift this to
grammars: `execute_correct` identifies `execute G xs` with `generates G`, and
`execute_total` gives a result for every input of a certified grammar.
[Optimized_Evaluation](../theories/rtg/interpreter/Optimized_Evaluation.thy) proves
`optimized_execute_correct` for the finite-store, reversed-output variant that the
Scala export runs. [Grammar_Trace](../theories/rtg/interpreter/observation/Grammar_Trace.thy)
records the selected stages and lane updates only in observed runs. This
preserves information the renderer drops, such as nested markup in image descriptions.
[RTG](../theories/rtg/RTG.thy) states `interpreter_compiler_agreement`:
interpreter and compiled machine produce the same output.

## Verification rules

The theories in [verification](../theories/rtg/verification) support proving
rule-level properties directly on the grammar.
[Phrase_Contracts](../theories/rtg/verification/Phrase_Contracts.thy) defines contracts
including `total_within` (the rule terminates within a size budget) and
`valid_phrase`; [Contract_Rules](../theories/rtg/verification/Contract_Rules.thy)
combines phrase contracts through `Follow`, `Predict` and `Repeat`.
[Loop_Invariants](../theories/rtg/verification/Loop_Invariants.thy) handles loop invariants.
[Grammar_Contracts](../theories/rtg/verification/Grammar_Contracts.thy) lifts these rules to
`Cat`, `Alternative`, `Observe`, `Many` and `Call` and gives whole-grammar statements.

The run starts as follows. There is no entry phrase: a run starts from the raw scalar words
([Denotational_Grammar](../theories/rtg/grammar/Denotational_Grammar.thy)) and `Call (start_symbol G)`, whose
expansion is `start_phrase G`. Any normalization is an ordinary rule of the
grammar. For Markdown, `Line_Tokens` and `Lexical_Pass` (CRLF in one turn, NUL
replacement, closing a nonempty final line) live in the `CommonMark_Grammar` session.
`translates G xs ys b` describes a derivation of `start_phrase G`.
The peak `b` is the maximum of the raw input length and every height reached
by a push, not a sum over tracks. [Translation_Uniqueness](../theories/rtg/grammar/Translation_Uniqueness.thy)
proves that both `ys` and `b` are unique; `generates` hides the peak.
[Bounded_Derivations](../theories/rtg/grammar/Bounded_Derivations.thy) defines the inductive
`derives` on source phrases, the bounded form of the same semantics, with the
theorem `derives_iff`: `derives n p s ys t` holds exactly when some `k ≤ n`
gives an unbounded derivation. Well-formed syntax alone does not guarantee
termination or prevent underflow. `certified G` also requires a derivation
with `b + 2 ≤ K * (length xs + 1)` for every `xs`, where `K = multiplier G`.

[Markdown](../theories/commonmark/grammar/Markdown.thy) is the grammar of CommonMark.
Its rulebook `markdown_rules` has 20 names and is rooted at `Document`,
with `Document → Call NormalizeInput ⋅ Call Content` (the lexical rule
first) and `Content → Call Blocks ⋅ Call Page`. `Blocks` repeats `BlockLine` while the feed is nonempty.
`PageItem` selects `FixedEvent` or `InlineField`; `PrintPackets` selects
`DirectHTML` or `ReferenceHTML`. Each [local scanner](../theories/commonmark/grammar)
contributes an expression whose terminal leaves are single actions.
[Denotation](../theories/commonmark/grammar/Denotation.thy) defines
`commonmark = generates markdown`. [Certification](../theories/commonmark/certification)
proves existentially, independently of execution and compilation,
`markdown_derives`, `markdown_derivation` and `markdown_certified`, with local
proof-only state and size invariants, block and inline steps and page
derivations. It contains no full parser. Its families (`html`, `cuts`,
`lexical`, `frames`, `blocks`, `inlines`, `rendering`) keep their proof vocabulary in
`attributes` and `local`.

[Grammar_Compilation](../theories/rtg/compiler/Grammar_Compilation.thy) lowers `start_phrase G`, the
expanded start symbol, to structured control, dispatching from `[body M]`;
the control states are `lift_states (addresses (body M))` and the machine
tracks a pc, not a location. `compilation_iff` proves that a bounded
script run exists exactly when a derivation fits the budget; under
`certified` the lemma `compile_correct` gives
`computes (compile_grammar G) xs ys ⟷ generates G xs ys`.
[Grammar_Time_Profile](../theories/rtg/complexity/Grammar_Time_Profile.thy) computes weight `w` and repetition
depth `h` of the expanded start phrase. For finite
track and letter types,
[`grammar_resources`](../theories/rtg/complexity/Grammar_Resources.thy) gives one fixed finite
table, `K * (n + 1)` work cells and at most `C * (n + 1)^d` local steps, with
`d = 1 + h` and `C = (2 + w) * (2*K + 3)^d`.
`grammar_output_bound` counts emitting dispatches before charging for
sweeps. It bounds the output length by `w * (2*K*(n+1))^h`.
`quadratic_depth` therefore rules out depth zero or one whenever a
linear-size family of inputs produces at least quadratic output.

[Squaring](../theories/rtg/examples/Squaring.thy) gives a complete example:
`Tally` and `Rewind` restore the source while counting its symbols, and
`Rounds` runs `Replay` and `Rewind` once per counter symbol. The output is
`n` copies of the input, and `squaring_minimal` proves the depth optimal.
For CommonMark, [rendering_depth_spec](../theories/commonmark/complexity/lower/Lower_Bounds.thy)
applies the same lower bound using repeated reference links.

[CM_Machine](../theories/commonmark/CM_Machine.thy) defines `cm_lbt = compile_grammar markdown`.
[Agreement](../theories/commonmark/Agreement.thy) specializes the compiler theorem to
this grammar to prove `commonmark_three_way` and combines it with the
interpreter for `commonmark_agreement`.
[Dependency_Audit](../theories/commonmark/complexity/classification/Dependency_Audit.thy) checks the dependency boundaries of both
examples and rejects oracles or local hypotheses in the selected theorems.

## Main theorem

[Agreement](../theories/commonmark/Agreement.thy) proves, without premises:

```isabelle
theorem commonmark_three_way:
  "∃M::cm_machine. ∃K C d::nat. proper M ∧ K = 46000000 ∧ factor M = K ∧
    finite_control (controls M) UNIV UNIV (local_table M) ∧
    finite (finite_table (controls M) UNIV (local_table M)) ∧
    (∀xs t. reachL (local_table M) (initial M xs) t ⟶
       alphabet_ok (controls M) UNIV UNIV t ∧ tape_size t = K * (length xs + 1)) ∧
    (∀xs. ∃m z. m ≤ C * (length xs + 1) ^ d ∧
       stepsL (local_table M) m (initial M xs) z ∧ control z = Accept ∧
       stepL (local_table M) z = None ∧ result z = convert xs) ∧
    (∀xs. computes M xs (convert xs)) ∧
    (∀xs ys. (commonmark xs ys ⟷ convert xs = ys) ∧
             (computes M xs ys ⟷ convert xs = ys))"
```

`M`, `K`, `C` and `d` are chosen before `xs` and `ys`. The reading is:

- **Existence and uniqueness.** `computes M xs (convert xs)` holds for every
  input: the machine halts in an accepting state with exactly that output.
  Determinism excludes any other accepted output. Hence there is exactly one `y`
  with `commonmark x y`.
- **Linear bound.** Every reachable configuration has `K * (length xs + 1)`
  cells, counting both endmarkers (so the empty input is covered). The write-only
  output stream is not counted. The constant is composed from the per-pass
  budgets in [Certification](../theories/commonmark/certification): the lexical
  rule, the block pass and the page pass reuse the same columns.
- **Finite control.** `finite_control` and `local_table_finite` give a finite
  table of local transitions over a finite alphabet.

### Polynomial time

The `C` and `d` of `commonmark_three_way` are fixed before the input. Starting
from `initial M xs`, the machine reaches `Accept` with output `convert xs`
in at most `C * (length xs + 1)^d` local steps. Each output scalar costs a
step even though the output stream is excluded from the space bound.

- [Structured_Scripts](../theories/rtg/compiler/Structured_Scripts.thy) records a progress measure
  for each loop. Whenever its guard stays true, one track shrinks, one grows,
  or the sum of two track lengths shrinks. The machine does not test these
  measures. With `n` interior columns, at most `2*n + 1` iterations are
  possible, including a last iteration that may restore a failed scan.
- [Script_Cost](../theories/rtg/complexity/Script_Cost.thy) adds costs in sequences, takes
  the maximum over finite branches and multiplies by the iteration bound
  at each loop. [Sweep_Simulation](../theories/rtg/compiler/Sweep_Simulation.thy) counts
  `stepL` transitions: a push or pop takes at most `2*n + 3`.
- [Script_Time](../theories/rtg/complexity/Script_Time.thy) includes initialization and acceptance.
  Its exponent is `1 + h` with `h` the nesting of the expanded start phrase:
  the outer power pays for sweeps. This bound need not be tight.

Supporting results:

| Stage | Statement |
|---|---|
| Normalization | CRLF/CR to LF, NUL replaced; input stays in the scalar domain |
| Blocks | Containers, leaf blocks, lazy continuation, list tightness; ordered link reference definitions |
| Inlines | Escapes, entities, code spans, emphasis (flanking, multiple-of-three), links, images, autolinks, raw HTML |
| Rendering | Text and attribute escaping, URL encoding, image alternative text |
| Reference lookup | The first definition in document order wins, even after the use |
| Tape passes | For each pass: representation invariant, termination, uniform cell bound |

Reference text is kept once on the tape and rescanned, so repeated uses of one
definition do not multiply the work tape; the output stream is write-only.

Limitations:

- Whether the grammar faithfully captures the normative prose is a question
  for human review against the English standard and the 652 examples; neither
  review nor example agreement is a proof.
- The formal machine's time and space bounds do not apply to the exported
  JVM and JavaScript code.
- The Scala compiler, runtimes and browser are outside the proof.

## Lower bounds

[Lower_Bounds](../theories/commonmark/complexity/lower/Lower_Bounds.thy) collects results about
implementations of `commonmark`. `commonmark_lbt_lower` only requires
the general LBT model and agreement with the specification. The proofs
use `commonmark_convert` internally. The [proof map](../theories/commonmark/complexity/lower/README.md)
gives the assumptions of each computational model and the input families.

## Unicode data

Space and punctuation ranges, case-fold expansions and HTML5 entities come from
[cli/Unicode.txt](../cli/Unicode.txt). The proof sources embed rows as balanced
literal lookup data checked against the digest in
[test/Unicode.sha256](../test/Unicode.sha256), so the end theorem has no
dictionary premise. The same data is embedded in the Scala export; the CLI does
not read it at runtime. To regenerate it, run
`python3 tools/unicode_data.py /path/to/ucd` with Unicode 15.1 UnicodeData.txt,
CaseFolding.txt and Python's `html.entities`; the script checks input digests.
The four sorted groups are space ranges, punctuation/symbol ranges, case-fold
mappings and HTML5 names (base-128 keys). Each row stores the group, inclusive
key bounds and zero or more result scalars.

## Run and rebuild

| Session | Parent | Directory | Entry theories |
|---|---|---|---|
| `LBT_Library` | `HOL` | `theories/library` | `Binary_Words`, `Semilinear` |
| `LBT` | `LBT_Library` | `theories/lbt` | `LBT_Machine`, `LBT_Configuration`, `LBT_Execution`, `Transduction`, `LBT_Resources`, `Crossing_Sequences`, `Splicing`, `Crossing_Counting`, `LBT` |
| `RTG` | `LBT` | `theories/rtg` | `RTG`; `grammar` (`Stack_Attributes`, `Productions`, `Rulebook_Equations`, `Translation_Uniqueness`, `Bounded_Derivations`, `Denotational_Grammar`, `Phrase_Semantics`, `Grammar_Certification`), `compiler` (`Grammar_Compilation`, `Structured_Scripts`, `Sweep_Simulation`, ...), `complexity` (`Grammar_Time_Profile`, `Script_Cost`, `Script_Time`, `Grammar_Resources`) |
| `RTG_Trace` | `RTG` | `theories/rtg/interpreter/observation` | `Grammar_Trace` |
| `RTG_Examples` | `RTG` | `theories/rtg/examples` | `Squaring`, `Interpreter_Checks` |
| `CommonMark_Syntax` | `RTG` | `theories/commonmark/unicode`, `syntax` | Scalars, UTF-16, Unicode rows, `Document_Syntax`, `Character_Attributes` |
| `CommonMark_Grammar` | `CommonMark_Syntax` | `theories/commonmark/grammar` | `Markdown`, `Denotation` (`commonmark_def`) and common utilities; subfolders `lexical`, `blocks`, `inlines`, `rendering` |
| `CommonMark_Attributes` | `CommonMark_Grammar` | `theories/commonmark/certification/attributes` | Local proof vocabulary |
| `CommonMark_Lookahead` | `CommonMark_Attributes` | `theories/commonmark/certification/lookahead` | Entity, label, and reference invariants |
| `CommonMark_HTML`, `CommonMark_Cuts`, `CommonMark_Lexical`, `CommonMark_Frames`, `CommonMark_Blocks`, `CommonMark_Inlines`, `CommonMark_Rendering` | chain on `CommonMark_Lookahead` | `theories/commonmark/certification/` | `html`, `cuts`, `lexical`, `frames`, `blocks`, `inlines`, `rendering` |
| `CommonMark` | `CommonMark_Rendering`, `RTG_Trace` | `theories/commonmark` | `Markdown_Certification`, `Declarative_CommonMark`, `Agreement`, `CM_Machine`, `Render_Run`, `Observation`, `Derivation_Checker` (`check_derivation_iff`), `CommonMark` |
| `CommonMark_Upper` | `CommonMark` | `theories/commonmark/complexity/upper` | `Upper_Bounds` |
| `CommonMark_Lower` | `CommonMark` | `theories/commonmark/complexity/lower` | `Lower_Bounds` (`witnesses`, `language`, `tape`) |
| `CommonMark_Classification` | `CommonMark_Lower`, `CommonMark_Upper`, `RTG_Examples` | `theories/commonmark/complexity/classification` | `Classification`, `Dependency_Audit` |
| `CommonMark_Export` | `CommonMark` | `theories/commonmark/export` | `Scala_Export` |

The parents above are the intended dependencies; the [ROOT](../ROOT) files are authoritative.
Parts I and II have their own ROOT files in `theories/library`, `theories/lbt` and
`theories/rtg`, so they build without the CommonMark sessions:
`isabelle build -d theories/library -D theories/lbt` and
`isabelle build -d theories/library -d theories/lbt -D theories/rtg`.

Run `make lower` for the CommonMark lower bounds alone. Build any branch with `isabelle build -d . SESSION`, for example
`isabelle build -d . Cuts`, `isabelle build -d . Blocks` or
`isabelle build -d . CommonMark_Rendering`. Each proof family session builds its ancestors
first. Qualified names read, for example, `CommonMark_Frames.Block_Frame_Operations_Correct` or `RTG.Grammar_Resources`; `LBT.LBT_Resources` is the generic space and time theory. The final session reuses the `CommonMark_Rendering` heap.
`make paper` adds `CommonMark_Paper` on top. `make migration` proves
`migration_compatibility` (`execute markdown xs = Some (old_convert xs)`) in
[test/migration/Migration.thy](../test/migration/Migration.thy) against the revision
`b740eb27` extracted with `git archive`.

Run all commands from the repository root. Use Isabelle2025-2, its bundled
Scala 3.3.4, Java 21 and Python 3. The [ROOT](../ROOT) file defines the
`CommonMark` session. The first command checks proofs and refreshes the tracked Scala
export. With standalone Scala 3.3.4, set `SCALA_HOME` and skip it to use the
existing export.

```sh
make proof
make jar
printf '# *Hello*\n' | java -jar build/commonmark.jar
printf '[仕様][s]\n\n[s]: /文書\n' | java -jar build/commonmark.jar --tree
make test
make bench
make migration
make paper
```

To check the proofs without Make, run
`isabelle build -o parallel_proofs=0 -e -D .`. All local binaries and
typesetting outputs go under `build/`.

The default mode reads UTF-8 Markdown from stdin and writes UTF-8 HTML.
Batch mode takes one Base64 document per line. `--check` validates the
document and output against an observed run (`Derivation_Checker.thy`,
`check_derivation_iff`). `--tree` shows the document reconstructed from
that run. The log records image descriptions before their markup is flattened
and fence info before only the language is retained. Each raw HTML lexeme
occupies one batch of stack writes, so adjacent tags and soft breaks remain
distinct nodes even though they are all rendered as verbatim characters.
The Scala compiler uses brace syntax with `-no-indent`;
compiling directly to a JAR preserves case-sensitive class names on macOS. The
source is the Isabelle export. No Markdown library or test oracle is
loaded.

The [paper build](../README.md#paper) lists the tools for `make paper` and
`make notation`; the notation guide is [notation.typ](notation.typ). The site
build (`make site-docs`, `make site`) is described in the
[README](../README.md#documentation-site-and-browser-demo).

## Tests

[check.py](../test/check.py) verifies the corpus digest in
[spec.sha256](../test/spec.sha256) and compares exact HTML bytes for the 652
examples of [spec.json](../test/spec.json), plus regression and long inputs,
on the generated converter. `make web-test` repeats the corpus check on the
Scala.js build. These tests do not verify the Scala compiler or establish equivalence
to the prose on every input. Correspondence between the grammar and the English
standard still requires human review. See [results.txt](results.txt).
