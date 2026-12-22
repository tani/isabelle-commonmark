theory Audit
  imports Agreement Tape.Squaring
begin

section \<open>Independence of the compiler and its applications\<close>

ML \<open>
  local
    val ancestors = Theory.ancestors_of @{theory}
    fun independent name forbidden =
      let
        val thy = the (find_first (fn t => Context.theory_long_name t = name) ancestors)
        val deps = map Context.theory_long_name (Theory.ancestors_of thy)
        fun forbidden_name dep = exists (fn prefix => String.isPrefix prefix dep) forbidden
      in
        (case find_first forbidden_name deps of
          NONE => writeln (name ^ ": dependency audit passed")
        | SOME dep => error (name ^ " depends on " ^ dep))
      end
    val domain = ["Markdown.", "CommonMark.", "Spec.", "Convert.", "Correspondence.",
      "Base.Document_Syntax", "Base.Vocabulary"]
    val agreement = @{thms commonmark_machine cm_total commonmark_three_way}
    val endpoints = agreement @ @{thms
      expand_inline mentions_inline rule_meaning_satisfies rule_meaning_unique
      rule_order_independent translates_rules expand_rules_correct start_expansion
      derives_iff bounded_rules lower_iff compilation_iff compile_correct grammar_resources
      grammar_output_bound quadratic_depth squaring_certified squaring_output squaring_length
      squaring_machine squaring_resources squaring_depth squaring_minimal markdown_scoped
      markdown_expansion lexical_derives markdown_derives markdown_derivation
      markdown_certified commonmark_grammar commonmark_derives_iff commonmark_rules}
  in
    val _ = List.app (fn thy => independent thy domain)
      ["Grammar.Input", "Tape.Resources", "Tape.Squaring"]
    val _ = independent "Markdown.Markdown" ["Tape.", "Spec.", "Convert.", "Correspondence."]
    val _ = independent "CommonMark.Certification" ["Tape."]
    val _ = if forall (fn th => Thm.nprems_of th = 0) agreement andalso
              forall (null o Thm.hyps_of) endpoints andalso null (Thm_Deps.all_oracles endpoints)
            then writeln (string_of_int (length endpoints) ^ " theorems: no oracles or local hypotheses")
            else error "Open agreement premise or untrusted proof dependency"
  end
\<close>

end
