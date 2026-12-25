theory Scala_Export
  imports CommonMark.Derivation_Checker Traversals
begin

section \<open>Derivation checker regression\<close>

definition check_witnesses :: "unit \<Rightarrow> bool" where
  "check_witnesses u = (let xs = ascii ''*a*''; d = the (parse_tree xs); y = convert xs in
    check_document (run_observed xs) d y \<and> check_derivation xs d y \<and> \<not> check_derivation xs [] y \<and>
    \<not> check_derivation xs (the (parse_tree (ascii ''a''))) y \<and>
    \<not> check_derivation xs d (tl y) \<and> \<not> check_derivation xs d (y @ [scalar_of 10]))"

ML_val \<open>if @{code check_witnesses} () then () else error "derivation checker regression"\<close>

section \<open>Shared JVM and Scala.js boundary\<close>

export_code convert run_observed tree_of_trace parse_tree check_document check_derivation
  decode_utf16 encode_utf16
  nat_of_integer integer_of_nat in Scala module_name CommonMark file_prefix CommonMark

end
