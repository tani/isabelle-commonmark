theory Dispatch_Correct imports Budgeted_Stack_Machine begin

section \<open>Determinism and complete coincidence of the output relation\<close>

fun observe :: "nat \<Rightarrow> ('q,'i,'a,'o) program \<Rightarrow> 'q \<Rightarrow> ('i,'a) store \<Rightarrow> 'o list" where
  "observe 0 p q s = []"
| "observe (Suc k) p q s =
     (case p q (peek s) of
       Finish \<Rightarrow> []
     | Jump r \<Rightarrow> observe k p r s
     | Push r i a \<Rightarrow> observe k p r (s(i:=a#s i))
     | Pop r i \<Rightarrow> observe k p r (s(i:=tl (s i)))
     | Emit r c \<Rightarrow> c # observe k p r s)"

lemma budget_observe:
  "budget n m p q s ys \<Longrightarrow> observe m p q s = ys"
proof (induction rule: budget.induct)
  case (finish p q s k) then show ?case by (cases k) simp_all
next
  case jump then show ?case by simp
next
  case push then show ?case by (simp only: observe.simps action.case)
next
  case pop then show ?case by (simp only: observe.simps action.case list.sel)
next
  case emit then show ?case by simp
qed

lemma budget_unique:
  "budget n m p q s ys \<Longrightarrow> budget n m p q s zs \<Longrightarrow> ys=zs"
  using budget_observe by metis

theorem dispatch_iff:
  fixes G :: "('v,'i::finite,'a::finite,'inp,'out::finite) grammar"
  assumes cert: "certified G"
  defines "M \<equiv> compile_grammar G"
  shows "budget (capacity M xs) (grammar_work G * (2 * multiplier G * (length xs + 1)) ^ grammar_nesting G)
       dispatch [body M] (raw_store M xs) ys \<longleftrightarrow> generates G xs ys"
proof -
  obtain zs where zs: "generates G xs zs" using cert unfolding certified_def generates_def by blast
  note run = direct_dispatch(5)[OF cert zs, folded M_def]
  show ?thesis using run zs budget_unique[OF run] generates_unique[OF zs] by blast
qed

end
