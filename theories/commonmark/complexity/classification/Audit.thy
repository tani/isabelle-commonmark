theory Audit
  imports Classification LBT.LBT RTG_Examples.Squaring
begin

section \<open>Import closure and trusted endpoints\<close>

text \<open>Check actual theory ancestry, not the contents of a parent heap.
  In particular the equations and the certificate may not depend even
  indirectly on a machine theory. The specification may use the shared
  syntax but neither the executable parser nor the grammar.\<close>

ML \<open>
  local
    val ancestors = Theory.ancestors_of @{theory}
    val name = Context.theory_long_name
    fun session s = hd (Long_Name.explode s)
    val hol = Symtab.make_set (map name (@{theory Main} :: Theory.ancestors_of @{theory Main}))
    fun library s = Symtab.defined hol s orelse session s = "HOL-Library"
    fun check allowed thy =
      let
        fun bad dep = not (library dep orelse allowed dep)
      in
        (case find_first bad (map name (Theory.ancestors_of thy)) of
          NONE => ()
        | SOME dep => error (name thy ^ " depends on " ^ dep))
      end
    fun layers xs = check (member (op =) xs o session)
    val grammar = map (fn s => "RTG." ^ s)
      ["Input", "Grammar_Certification", "Attributes", "Semantics", "Productions",
       "Composition", "Equations", "Functionality"]
    fun audit thy =
      (case session (name thy) of
        "Lib" => layers ["Lib"] thy
      | "LBT" => layers ["Lib", "LBT"] thy
      | "RTG" => if member (op =) grammar (name thy)
          then check (fn s => session s = "Lib" orelse member (op =) grammar s) thy
          else layers ["Lib", "LBT", "RTG"] thy
      | "RTG_Examples" => layers ["Lib", "LBT", "RTG", "RTG_Examples"] thy
      | "CM_Syntax" => layers ["Lib", "CM_Syntax"] thy
      | "Spec" => layers ["Lib", "CM_Syntax", "Spec"] thy
      | "Convert" => layers ["Lib", "CM_Syntax", "Convert"] thy
      | "Markdown" => check (fn s => member (op =) grammar s orelse
          member (op =) ["Lib", "CM_Syntax", "Markdown"] (session s)) thy
      | _ => ())
    val closed = @{thms commonmark_machine cm_total commonmark_three_way commonmark_equivalence
      commonmark_convert commonmark_unique commonmark_grammar commonmark_classification}
    val endpoints = closed @ @{thms tape_invariant local_alphabet_invariant local_table_finite
      computesL_unique computesL_time spaceL output_timeL splice sum_cuts as_lbt_valid as_lbt_computes
      certified_compilation commonmark_space commonmark_time commonmark_output check_derivation_iff
      commonmark_lbt_lower rendering_costs_spec rendering_depth_spec length_nonsemilinear_spec
      regular_observation_spec inverse_separation_spec stream_bits_spec
      expand_inline mentions_inline rule_meaning_satisfies rule_meaning_unique
      rule_order_independent translates_rules expand_rules_correct start_expansion
      derives_iff bounded_rules lower_iff compilation_iff compile_correct grammar_resources
      grammar_output_bound quadratic_depth squaring_certified squaring_output squaring_length
      squaring_machine squaring_resources squaring_depth squaring_minimal markdown_scoped
      markdown_expansion lexical_derives markdown_derives markdown_derivation
      markdown_certified commonmark_derives_iff commonmark_rules}
  in
    val _ = List.app audit ancestors
    val _ = check (fn s => session s <> "LBT" andalso
      (session s <> "RTG" orelse member (op =) grammar s))
      (the (find_first (fn thy => name thy = "CommonMark.Certification") ancestors))
    val _ = if forall (fn th => Thm.nprems_of th = 0) closed andalso
              forall (null o Thm.hyps_of) endpoints andalso null (Thm_Deps.all_oracles endpoints)
            then writeln (string_of_int (length endpoints) ^ " theorems: clean dependencies and proofs")
            else error "Open endpoint, local hypothesis or untrusted proof dependency"
  end
\<close>

end
