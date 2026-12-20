theory Bracket_Space
imports Inlines
begin

section \<open>Inline scan with observable intermediate states\<close>
text \<open>The production scan previously returned only the piece stack. Expose
the state at every iteration for the space analysis. This is a conservative
refactoring of the original evaluator.\<close>

primrec scanState :: "nat \<Rightarrow> tables \<Rightarrow> keys \<Rightarrow> scanner \<Rightarrow> scanner" where
 "scanState 0 t ks s = s"
| "scanState (Suc n) t ks s =
   (case suffixI s of [] \<Rightarrow> s
     | c#cs \<Rightarrow> scanState n t ks (nextInline t ks s c cs))"

lemma scan_state_projection:
 "pieces (scanState n t ks s) = scan n t ks s"
 by (induction n arbitrary: s) (auto split: list.splits)


end
