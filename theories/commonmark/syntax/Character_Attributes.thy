theory Character_Attributes
  imports Document_Syntax UTF16 Unicode_Entity_Tables
begin

text \<open>Groups 0 and 1 are inclusive UCD Zs and P/S intervals, respectively.
  The remaining groups store complete expansions, not just their heads.\<close>

rtg_attribute unicode_space :: "scalar \<Rightarrow> bool" where \<open>
  UnicodeSpace(c) ::=
    point c \<in> {9, 10, 12, 13} \<or> row_lookup 0 (point c) \<noteq> None
\<close>

rtg_attribute unicode_punct :: "scalar \<Rightarrow> bool" where \<open>
  UnicodePunctuation(c) ::= row_lookup 1 (point c) \<noteq> None
\<close>

rtg_attribute full_fold :: "scalar \<Rightarrow> source" where \<open>
  FullFold(c) ::=
    match(row_lookup 2 (point c)) {
      None => [c]
    | Some ns => map scalar_of ns
    }
\<close>

text \<open>Section 2.5. Only ASCII alphanumerics participate in base-128 name
  encoding. Reject other inputs before lookup to avoid key collisions.\<close>

rtg_attribute entity_name :: "source \<Rightarrow> source option" where \<open>
  EntityName(cs) ::=
    choose {
      list_all ascii_alnum cs => map_option (map scalar_of) (row_lookup 3 (name_key cs))
    | _ => None
    }
\<close>

end
