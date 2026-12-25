# Clocked stack machines and RTGs

The forward target here is a finite-control machine with one independently addressed stack per lane. A transition reads just the current stack tops. It performs a jump, push, pop or single-symbol emission. The proof counts one such operation per step. A terminal Finish has cost zero. The time and height indices on budget constrain the run, and the transition program cannot read those indices.

## Forward translation

In Budgeted_Stack_Machine.thy, direct_dispatch uses the repository's own compiler control graph and shows that all runs of a certified grammar have a finite table of reachable control addresses closed under dispatch. Dispatch_Correct.thy proves dispatch_iff by evaluating the finite-budget program with a deterministic function. The preloaded input occupies a single lane. The maximum height per lane is K (n + 1) − 2. The number of operations is bounded by grammar_work G times (2 K (n + 1)) raised to grammar_nesting G. This upper bound uses one fewer power of the input length than the compiler which simulates all lanes by sweeps of a single tape.

## Restoring clocks

In Nested_Clocks.thy, clock_trace.nested_clock takes an arbitrary work-store trajectory W and output-prefix history Y, with a depth-zero RTG phrase implementing one step in the presence of untouched clock lanes. The grammar uses h disjoint pairs of lanes initially containing N and zero marks. A forward pass consumes one mark per iteration and runs a nested body. A reverse pass restores the pair without executing that body. For any c the resulting phrase of depth h follows c times N^h steps, including idle steps if supplied after halting. The derivation is bounded by the same B provided B is at least N.

## Reverse translation

Table_Simulation.thy proves clocked_table for arbitrary bounded executions of a stack program. A depth-zero Predict reads the saved state and lane heads, then executes the selected operation. The mark used for counting is a fixed arbitrary stack symbol. Its value is never inspected. The transition after Finish is silent. Clock_Loading.thy proves that two sequential traversals of the input establish the required clock lengths, restore the input in its original order, and put the control state in the temporary lane.

Theorem bounded_table_compiler in Stack_Compiler.thy starts with a table, an input lane, an initial state, a multiplier K at least 3, a number c of steps per innermost invocation and a list of h distinct pairs of fresh names. If the program outputs f(xs) within the stated limits on every input, the explicit single-rule grammar clock_grammar is certified and generates exactly f. Its depth is max(1,h). For h at least 1 this is exactly h, even if the program could also be simulated more cheaply by a different grammar.

Lanes.thy proves stack_program_to_grammar by choosing h pairs from an arbitrary finite index type of cardinality at least h. All data, output and state alphabets in that corollary are finite types. The RTG in the reverse direction uses K unchanged. Input characters are the symbols of the stack table. The height bound is K times (length xs + 1) minus 2 on each stack, and the time budget is c times (length xs + 1)^h. An appropriately larger K can cover any fixed linear bound.

## Scope

A conventional multitape Turing machine with a separate read-only input, two-way movement, and a write-only output has not been defined in these theories. In particular the HOL statements do not assert a simulation theorem for that exact model. They concern stack heads, finite dispatch, and the actual RTG derivation relation.
