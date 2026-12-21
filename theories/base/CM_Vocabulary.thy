theory CM_Vocabulary
  imports CM_Syntax CM_UTF16 CM_Rows
begin

text \<open>Groups 0 and 1 are inclusive UCD Zs and P/S intervals, respectively.
  The remaining groups store complete expansions, not just their heads.\<close>

definition unicode_space :: "scalar \<Rightarrow> bool" where
  "unicode_space c = (point c \<in> {9, 10, 12, 13} \<or> row_lookup 0 (point c) \<noteq> None)"

definition unicode_punct :: "scalar \<Rightarrow> bool" where
  "unicode_punct c = (row_lookup 1 (point c) \<noteq> None)"

definition full_fold :: "scalar \<Rightarrow> source" where
  "full_fold c = (case row_lookup 2 (point c) of
     None \<Rightarrow> [c] | Some ns \<Rightarrow> map scalar_of ns)"

text \<open>Section 2.5. Only ASCII alphanumerics participate in base-128 name
  encoding. Reject other inputs before lookup to avoid key collisions.\<close>

definition entity_name :: "source \<Rightarrow> source option" where
  "entity_name cs = (if list_all ascii_alnum cs then
     map_option (map scalar_of) (row_lookup 3 (name_key cs))
   else None)"

end
