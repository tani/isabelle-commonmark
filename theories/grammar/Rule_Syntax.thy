theory Rule_Syntax
imports "HOL-Library.Code_Target_Numeral" "HOL-Library.Monad_Syntax"
keywords "cm_rule" :: thy_defn
begin

text \<open>Define the surface language of grammar rules. Each attributed production introduces
  a HOL equation, and literal notation expands before code generation.\<close>

section \<open>Equational productions with inherited and synthesized attributes\<close>

text \<open>Collect defining equations so a proof can unfold the attributed grammar as a group.\<close>
named_theorems cm_rules "defining equations of CommonMark nonterminals"

text \<open>Each declaration installs one executable HOL equation. Nonterminal
  signatures exclude function-valued inputs. Structural recursion and
  finite folds are defined separately with the HOL datatype packages.\<close>

text \<open>Install cm_rule as a checked definition command. It rejects function-valued
  attributes and records each defining theorem in cm_rules.\<close>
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

text \<open>Introduce the production arrow for a rule with explicit arguments and a synthesized
  result.\<close>
syntax "_cm_equation" :: "logic \<Rightarrow> logic \<Rightarrow> logic" ("_ \<longmapsto>\<^sub>r _" [51,0] 10)

text \<open>Expand a production into HOL equality so the definition package can check its
  equation.\<close>
translations "x \<longmapsto>\<^sub>r y" \<rightharpoonup> "x = y"


text \<open>Guarded alternatives associate to the right and short-circuit.\<close>

text \<open>Give guarded alternatives a right-associative syntax for ordered dispatch.\<close>
syntax "_cm_cases" :: "logic \<Rightarrow> logic \<Rightarrow> logic \<Rightarrow> logic"
  ("(_ \<leadsto> _/ \<box> _)" [55,55,54] 54)

text \<open>Translate a guarded alternative to a conditional so only the selected branch is
  evaluated.\<close>
translations "b \<leadsto> x \<box> y" \<rightharpoonup> "if b then x else y"

section \<open>Literal terminals\<close>

text \<open>Read printable ASCII at grammar-writing time. A glyph denotes one
  natural number and codes denotes a list of them. In particular, neither
  form adds a conversion to the generated parser.\<close>

text \<open>Accept glyph and codes literals in grammar terms to make punctuation readable at
  the point of use.\<close>
syntax
  "_cm_glyph" :: "str_position \<Rightarrow> nat" ("glyph _")
  "_cm_codes" :: "str_position \<Rightarrow> nat list" ("codes _")

text \<open>Expand printable literals into numerals or lists during parsing and reject
  malformed one-character terminals.\<close>
parse_translation \<open>
  let
    fun numeral c =
      if Symbol.is_ascii c andalso Symbol.is_printable c
      then HOLogic.mk_number HOLogic.natT (ord c)
      else error "Expected a printable ASCII terminal"
    fun literal pack [(c as Const (\<^syntax_const>\<open>_constrain\<close>, _)) $ t $ u] =
          c $ literal pack [t] $ u
      | literal pack [Free (s, _)] =
          pack (map (numeral o fst) (Lexicon.explode_str (s, Position.none)))
      | literal _ ts = raise TERM ("Malformed terminal", ts)
    fun one [c] = c
      | one _ = error "Expected exactly one glyph"
  in
    [(\<^syntax_const>\<open>_cm_glyph\<close>, K (literal one)),
     (\<^syntax_const>\<open>_cm_codes\<close>, K (literal (HOLogic.mk_list HOLogic.natT)))]
  end
\<close>

text \<open>Name the double quote used by attribute and title parsers.\<close>
abbreviation dquote :: nat where "dquote \<equiv> 34"

text \<open>Name the single quote used by attribute and title parsers.\<close>
abbreviation squote :: nat where "squote \<equiv> 39"

text \<open>Check the literal expansion on a marker, a bracket pair and the empty word. These
  examples test the boundary between syntax and code points.\<close>
lemma terminal_examples:
  "glyph ''*'' = 42"
  "codes ''[]'' = [91, 93]"
  "codes '''' = []"
  by simp_all

end
