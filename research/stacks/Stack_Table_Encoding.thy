theory Stack_Table_Encoding imports RTG.Grammar_Resources begin

section \<open>A clocked grammar for a transition table with stack heads\<close>

type_synonym ('q,'i,'a) work_store = "('i option,'a+'q) store"
type_synonym ('q,'i,'a,'k,'o) command_phrase = "('i option+'k,'a+'q,'o) phrase"
definition repr :: "'q \<Rightarrow> ('i,'a) store \<Rightarrow> ('q,'i,'a) work_store" where
  "repr q s = case_option [Inr q] (\<lambda>i. map Inl (s i))"

definition attach :: "('q,'i,'a) work_store \<Rightarrow> ('k \<Rightarrow> nat) \<Rightarrow> ('i option+'k,'a+'q) store" where
  "attach W C = case_sum W (\<lambda>i. replicate (C i) (Inl undefined))"

end
