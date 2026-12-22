theory Specification
  imports Line_Endings Containers_And_Leaves Inline_Syntax HTML_Output
begin

section \<open>CommonMark 0.31.2: document judgment\<close>

text \<open>Sections 3 and 6. Only paragraph and heading fields carry inline
  source. The datatype relator requires identical block structure, including
  list grouping, tightness and indentation-sensitive literal content. All
  leaves see the same ordered definitions, including those following them.\<close>

definition spec_resolve :: "references \<Rightarrow> outline \<Rightarrow> document \<Rightarrow> bool" where
  "spec_resolve defs bs doc \<longleftrightarrow> list_all2 (rel_block (spec_inlines defs)) bs doc"

lemma spec_resolve_empty [simp]: "spec_resolve defs [] doc \<longleftrightarrow> doc = []"
  by (simp add: spec_resolve_def)

lemma spec_resolve_length:
  "spec_resolve defs bs doc \<Longrightarrow> length doc = length bs"
  unfolding spec_resolve_def by (metis list_all2_lengthD)

text \<open>Section 1.3 fixes the rendering convention to that of the examples.
  The witnesses are syntax and normalized content, not execution histories.\<close>

definition commonmark :: "source \<Rightarrow> html \<Rightarrow> bool" where
  "commonmark xs ys \<longleftrightarrow> (\<exists>ls bs defs doc.
    spec_normalize xs ls \<and> spec_blocks ls bs defs \<and>
    spec_resolve defs bs doc \<and> spec_render doc ys)"

lemma spec_blocks_empty [simp]:
  "spec_blocks [] bs defs \<longleftrightarrow> bs = [] \<and> defs = []"
proof -
  have eof: "blk_close_to (Suc 0) (Cfg [FDoc []] LNone []) c \<longleftrightarrow> c = Cfg [FDoc []] LNone []" for c
    by (auto elim: blk_close_to.cases intro: blk_close_to.to_done)
  have init: "blk_run c [] d \<longleftrightarrow> d = c" for c d
    by (auto elim: blk_run.cases intro: blk_run.run_nil)
  show ?thesis by (simp add: spec_blocks_def init eof)
qed

theorem commonmark_empty [simp]: "commonmark [] ys \<longleftrightarrow> ys = []"
  by (simp add: commonmark_def)

end
