theory Dependency_Audit
  imports Classification LBT.LBT RTG_Examples.Squaring
begin

section \<open>Import closure and trusted endpoints\<close>

text \<open>The rulebook and its contract are upstream of execution and
  compilation. Check actual import ancestry, independently of which heaps
  carry the theories. Only the application may choose the Unicode alphabet.\<close>

lemma single_source:
  "commonmark = generates markdown"
  "convert xs = the (execute markdown xs)"
  "cm_lbt = compile_grammar markdown"
  by (rule commonmark_def | rule convert_def | rule cm_lbt_def)+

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
      ["Denotational_Grammar", "Grammar_Certification", "Stack_Attributes", "Phrase_Semantics",
       "Productions", "RTG_Syntax",
       "RTG_Structure", "RTG_Attributes", "RTG_Lexemes", "RTG_Templates",
       "Bounded_Derivations", "Rulebook_Equations", "Translation_Uniqueness"]
    val verification = map (fn s => "RTG." ^ s)
      ["Phrase_Contracts", "Loop_Invariants", "Contract_Rules", "Grammar_Contracts"]
    val interpreter = map (fn s => "RTG." ^ s)
      ["Phrase_Evaluation", "Evaluator_Correctness", "Grammar_Execution",
       "Well_Formedness_Code", "Optimized_Evaluation"]
    val obligations = ["CommonMark_Attributes", "CommonMark_Lookahead", "CommonMark_HTML",
      "CommonMark_Cuts", "CommonMark_Lexical", "CommonMark_Frames", "CommonMark_Blocks",
      "CommonMark_Inlines", "CommonMark_Rendering"]
    fun source s = session s = "LBT_Library" orelse member (op =) grammar s
    fun verify s = source s orelse member (op =) verification s
    fun run s = source s orelse member (op =) interpreter s
    fun certificate s = verify s orelse
      member (op =) ("CommonMark_Syntax" :: "CommonMark_Grammar" :: obligations) (session s)
    fun audit thy =
      (case session (name thy) of
        "LBT_Library" => layers ["LBT_Library"] thy
      | "LBT" => layers ["LBT_Library", "LBT"] thy
      | "RTG" => if source (name thy) then check source thy
          else if verify (name thy) then check verify thy
          else if run (name thy) then check run thy
          else layers ["LBT_Library", "LBT", "RTG"] thy
      | "RTG_Trace" => check (fn s => run s orelse session s = "RTG_Trace") thy
      | "RTG_Examples" => layers ["LBT_Library", "LBT", "RTG", "RTG_Examples"] thy
      | "CommonMark_Syntax" => check (fn s => source s orelse session s = "CommonMark_Syntax") thy
      | "CommonMark_Grammar" => check (fn s => source s orelse
          member (op =) ["CommonMark_Syntax", "CommonMark_Grammar"] (session s)) thy
      | s => if member (op =) obligations s orelse name thy = "CommonMark.Markdown_Certification"
          then check certificate thy else ())

    (* Apart from HOL and its library, every new kernel axiom must be a
       definition, type definition or HOL type arity. *)
    val thy = @{theory}
    val definitions = Theory.defs_of thy |> Defs.all_specifications_of
      |> maps snd |> map_filter #def |> Symtab.make_set
    val typedefs = Sign.logical_types thy |> maps (Typedef.get_info_global thy)
      |> map (#axiom_name o fst) |> Symtab.make_set
    fun type_arity prop =
      (case try Logic.dest_arity (Logic.strip_imp_concl prop) of
        SOME (_, _, c) => c = @{class "type"}
      | NONE => false)
    fun check_axiom (a, prop) =
      if library (Name_Space.theory_name {long = true} (Theory.axiom_space thy) a)
        orelse Symtab.defined definitions a orelse Symtab.defined typedefs a orelse type_arity prop then ()
      else error ("Unregistered axiom: " ^ a)
    (* Inspect the code equations, too. A certificate may justify the
       executable equation but no proof-only attribute may implement it. *)
    fun check_program roots observation =
      let
        val consts = Code_Thingol.consts_program @{context} roots
          |> Code_Symbol.Graph.keys |> map_filter (fn Code_Symbol.Constant c => SOME c | _ => NONE)
        fun check_const c =
          let val owner = Name_Space.theory_name {long = true} (Sign.const_space thy) c
          in
            if member (op =) obligations (session owner) orelse
                (not observation andalso (session owner = "RTG_Trace" orelse
                  member (op =) ["CommonMark.Observation", "CommonMark.Derivation"] owner))
            then error ("Forbidden executable dependency: " ^ c ^ " from " ^ owner)
            else ()
          end
      in
        List.app check_const consts;
        if member (op =) consts @{const_name optimized_evaluate} then ()
        else error "Code no longer runs the RTG evaluator"
      end
    val closed = @{thms single_source commonmark_agreement execute_markdown
      markdown_certified commonmark_machine cm_total commonmark_three_way commonmark_equivalence
      commonmark_convert commonmark_unique commonmark_grammar declarative_commonmark commonmark_classification}
    val endpoints = closed @ @{thms evaluate_sound evaluate_complete execute_correct execute_total
      interpreter_compiler_agreement optimized_execute_correct optimized_evaluate_sound
      optimized_evaluate_complete valid_silent valid_store valid_discard valid_yield
      valid_follow valid_predict valid_repeat rulebook_contracts certify_by_contract
      document_contract block_certificate page_certificate convert_code
      reference_derivation reference_growth backtick_runs_derives stream_derivations
      tape_invariant local_alphabet_invariant local_table_finite
      computesL_unique computesL_time reachL_space output_timeL passes_splice crossing_lower_bound as_lbt_valid as_lbt_computes
      certified_compilation commonmark_space commonmark_time commonmark_output check_derivation_iff
      check_complete check_document_sound check_derivation_unique checked_output
      commonmark_lbt_lower rendering_time_bounds_spec rendering_depth_spec length_nonsemilinear_spec
      regular_observation_spec inverse_separation_spec stream_bits_spec
      expand_inline mentions_inline rule_meaning_satisfies rule_meaning_unique
      rule_order_independent translates_iff_solution expand_rules_correct start_expansion
      derives_iff derives_start_iff_solution lower_iff compilation_iff compile_correct grammar_resources
      grammar_output_bound quadratic_depth squaring_certified squaring_output squaring_length
      squaring_machine squaring_resources squaring_depth squaring_minimal markdown_scoped
      markdown_expansion lexical_derives markdown_derives markdown_derivation
      instrument_sound instrument_complete instrument_faithful logged_pipeline_replay
      run_observed_iff commonmark_valid_run valid_run_unique valid_run_replay
      commonmark_derives_iff commonmark_rules}
  in
    val _ = List.app audit ancestors
    val _ = List.app check_axiom (Theory.all_axioms_of thy)
    val _ = check_program [@{const_name convert}] false
    val _ = check_program [@{const_name parse_tree}, @{const_name check_derivation}, @{const_name check_document}] true
    val _ = if forall (fn th => Thm.nprems_of th = 0) closed andalso
              forall (null o Thm.hyps_of) endpoints andalso null (Thm_Deps.all_oracles endpoints)
            then writeln (string_of_int (length endpoints) ^ " theorems: clean dependencies and proofs")
            else error "Open endpoint, local hypothesis or untrusted proof dependency"
  end
\<close>

end
