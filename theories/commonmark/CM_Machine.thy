theory CM_Machine
  imports CommonMark_Grammar.Markdown RTG.RTG
begin

section \<open>The CommonMark machine\<close>

text \<open>The machine is the generic compilation of the native Markdown
  grammar; the layout constants are those of the grammar.\<close>

type_synonym cm_machine = "(cm_lane,cm_cell,scalar,scalar) transducer"

definition cm_lbt :: cm_machine where "cm_lbt = compile_grammar markdown"

lemma cm_proper: "proper cm_lbt"
  unfolding cm_lbt_def by (rule proper_compilation[OF markdown_well_formed])

lemma cm_lbt_factor: "factor cm_lbt = 46000000"
  by (simp add: cm_lbt_def compilation_factor markdown_multiplier)

end
