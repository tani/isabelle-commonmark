theory Bracket_Space
imports Inlines
begin

text \<open>Observe the scanner before delimiter resolution. Intermediate states expose the
  positions and heights needed to bound the chain of opening brackets.\<close>

section \<open>Inline scan with observable intermediate states\<close>
text \<open>The production scan previously returned only the piece stack. Expose
the state at every iteration for the space analysis. This is a conservative
refactoring of the original evaluator.\<close>

text \<open>Expose intermediate inline states after a bounded number of steps so bracket
  invariants can be proved by induction.\<close>
primrec scanState :: "nat \<Rightarrow> tables \<Rightarrow> keys \<Rightarrow> scanner \<Rightarrow> scanner" where
 "scanState 0 t ks s = s"
| "scanState (Suc n) t ks s =
   (case suffixI s of [] \<Rightarrow> s
     | c#cs \<Rightarrow> scanState n t ks (nextInline t ks s c cs))"

text \<open>Recover the production scanner result by projecting intermediate states. This
  transfers the state invariants back to the grammar. Used in scan_run.\<close>
lemma scan_state_projection:
 "pieces (scanState n t ks s) = scan n t ks s"
 by (induction n arbitrary: s) (auto split: list.splits)

end
