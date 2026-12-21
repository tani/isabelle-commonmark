theory CM_Match_Blocks_Frames
  imports CM_Match_Blocks_Lex CM_Convert_Stack
begin

section \<open>Restoring document order in the open-container stack\<close>

text \<open>Both stacks have the innermost frame first. Only the completed
  siblings, lines in the active leaf, and discovered definitions use
  reverse order in the scanner. Children of a closed item already have
  document order. The list of items itself is reversed.\<close>

fun mb_leaf :: "bc_leaf \<Rightarrow> blk_leaf" where
  "mb_leaf BLNone = LNone"
| "mb_leaf (BLPara ls) = LPara (rev ls)"
| "mb_leaf (BLFence c n i info ls) = LFence c n i info (rev ls)"
| "mb_leaf (BLIndent ls) = LIndent (rev ls)"
| "mb_leaf (BLHtml ty ls) = LHtml ty (rev ls)"

fun mb_frame :: "bc_frame \<Rightarrow> blk_frame" where
  "mb_frame (BFDoc ks) = FDoc (rev ks)"
| "mb_frame (BFQuote ks) = FQuote (rev ks)"
| "mb_frame (BFList k s its g) = FList (mb_key k) s (rev its) g"
| "mb_frame (BFItem n ks g) = FItem n (rev ks) g"

primrec mb_cfg :: "bc_cfg \<Rightarrow> blk_cfg" where
  "mb_cfg (BCfg fs lf rf) = Cfg (map mb_frame fs) (mb_leaf lf) (rev rf)"

lemma mb_add: "mb_frame (bc_add b f) = blk_add b (mb_frame f)"
  by (cases f) simp_all

lemma mb_setgap: "mb_frame (bc_setgap b f) = blk_setgap b (mb_frame f)"
  by (cases f) simp_all

lemma mb_flag: "mb_cfg (bc_flag b c) = blk_flag b (mb_cfg c)"
  by (cases c) (simp add: bc_flag_def blk_flag_def comp_def mb_setgap)

lemma mb_mark: "mb_frame (bc_mark f) = blk_mark (mb_frame f)"
  by (cases f) (auto split: list.splits prod.splits if_splits)

lemma mb_tight: "bc_tight its = blk_tight (rev its)"
  by (cases its) (auto simp: bc_tight_def blk_tight_def list_all_iff)

lemma mb_pop: "map mb_frame (bc_pop fs) = blk_pop (map mb_frame fs)"
  by (cases fs rule: bc_pop.cases)
     (simp_all add: mb_add mb_tight rev_map list_ex_iff)

lemma mb_leaf_none [simp]: "mb_leaf lf = LNone \<longleftrightarrow> lf = BLNone"
  by (cases lf) simp_all

end
