theory Scala_Export
  imports CommonMark.Derivation
begin

section \<open>Derivation checker regression\<close>

code_reserved (SML) before

definition check_witnesses :: "unit \<Rightarrow> bool" where
  "check_witnesses u = (let xs = ascii ''*a*''; d = parse_doc xs; y = convert xs in
    check_derivation xs d y \<and> \<not> check_derivation xs [] y \<and>
    \<not> check_derivation xs (parse_doc (ascii ''a'')) y \<and>
    \<not> check_derivation xs d (tl y) \<and> \<not> check_derivation xs d (y @ [scalar_of 10]))"

ML_val \<open>if @{code check_witnesses} () then () else error "derivation checker regression"\<close>

section \<open>Shared JVM and Scala.js boundary\<close>

export_code convert parse_doc emit_doc check_derivation decode_utf16 encode_utf16
  nat_of_integer integer_of_nat in Scala module_name CommonMark file_prefix CommonMark

end
