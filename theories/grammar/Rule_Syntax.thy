theory Rule_Syntax
imports "HOL-Library.Code_Target_Numeral" "HOL-Library.Monad_Syntax"
keywords "cm_rule" :: thy_defn
begin

section \<open>Equational productions with inherited and synthesized attributes\<close>

named_theorems cm_rules "defining equations of CommonMark nonterminals"

text \<open>Each declaration installs one executable HOL equation. Nonterminal
  signatures exclude function-valued inputs. Structural recursion and
  finite folds are defined separately with the HOL datatype packages.\<close>

ML \<open>
local
  fun declare (decl, eqn) interactive lthy =
    let
      val ((c, (_, th)), lthy') =
        Specification.definition_cmd (SOME decl) [] [] (Binding.empty_atts, eqn) interactive lthy
      fun first_order (Type (n, args)) =
            n <> @{type_name "fun"} andalso forall first_order args
        | first_order _ = false
      val _ = if forall first_order (binder_types (fastype_of c)) andalso
                 first_order (body_type (fastype_of c)) then ()
              else error "Nonterminal attributes must have concrete first-order types"
      val attr = Attrib.internal @{here} (K (Named_Theorems.add @{named_theorems cm_rules}))
    in Local_Theory.note ((Binding.empty, [attr]), [th]) lthy' |> snd end
in
  val _ = Outer_Syntax.local_theory' @{command_keyword cm_rule}
    "declare a first-order CommonMark production"
    (Parse_Spec.constdecl -- Parse.prop >> declare)
end
\<close>

syntax "_cm_equation" :: "logic \<Rightarrow> logic \<Rightarrow> logic" ("_ \<longmapsto>\<^sub>r _" [51,0] 10)
translations "x \<longmapsto>\<^sub>r y" \<rightharpoonup> "x = y"


text \<open>Guarded alternatives associate to the right and short-circuit.\<close>
syntax "_cm_cases" :: "logic \<Rightarrow> logic \<Rightarrow> logic \<Rightarrow> logic"
  ("(_ \<leadsto> _/ \<box> _)" [55,55,54] 54)
translations "b \<leadsto> x \<box> y" \<rightharpoonup> "if b then x else y"
end
