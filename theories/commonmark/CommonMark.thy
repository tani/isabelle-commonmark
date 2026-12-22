theory CommonMark
  imports Agreement Derivation
begin

section \<open>CommonMark as a relation\<close>

text \<open>The denotational grammar and the machine with pointwise input
  loading realize the specification. The executable renderer is identified
  separately by @{thm commonmark_convert}.\<close>

theorem commonmark_equivalence:
  "generates markdown = commonmark"
  "computes cm_lbt = commonmark"
  "computesL (as_lbt cm_lbt) = commonmark"
proof -
  show grammar: "generates markdown = commonmark"
    by (intro ext) (simp only: commonmark_grammar)
  show "computes cm_lbt = commonmark"
    by (intro ext) (simp only: commonmark_machine commonmark_convert)
  show "computesL (as_lbt cm_lbt) = commonmark"
    by (simp only: cm_lbt_def certified_compilation(2)[OF markdown_certified] grammar)
qed

end
