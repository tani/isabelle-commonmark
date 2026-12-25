theory Block_Bank_Representation
  imports CommonMark_Grammar.Block_Bank Record_Chain_Correct Config_Validity CommonMark_Cuts.Leaf_Lines_Correct
    Leaf_Continuation_Correct Reference_Definitions_Correct
begin

section \<open>Representation of a suspended line pass\<close>

fun bk_kind :: "bc_leaf \<Rightarrow> bk_cell list" where
  "bk_kind BLNone = []"
| "bk_kind (BLPara ls) = [BkLeaf PlainLine]"
| "bk_kind (BLFence c m a info ls) = [BkLeaf (FenceLine c (scalar_of a))]"
| "bk_kind (BLHtml ty ls) = [BkLeaf (HtmlLine (scalar_of ty))]"
| "bk_kind (BLIndent ls) = [BkLeaf IndentLine]"

fun bk_body :: "bc_leaf \<Rightarrow> source" where
  "bk_body BLNone = []"
| "bk_body (BLPara ls) = rev (bc_lines ls)"
| "bk_body (BLFence c m a info ls) = rev (bc_lines ls)"
| "bk_body (BLHtml ty ls) = rev (bc_lines ls)"
| "bk_body (BLIndent ls) = rev (bc_lines (dropWhile bc_blank ls))"
fun bk_wait :: "bc_leaf \<Rightarrow> source" where
  "bk_wait (BLIndent ls) = rev (bc_lines (takeWhile bc_blank ls))" | "bk_wait _ = []"
fun bk_run :: "bc_leaf \<Rightarrow> source" where
  "bk_run (BLFence c m a info ls) = replicate m c" | "bk_run _ = []"
fun bk_info :: "bc_leaf \<Rightarrow> source" where
  "bk_info (BLFence c m a info ls) = info" | "bk_info _ = []"

abbreviation bk_ink where "bk_ink xs \<equiv> map BkChar xs"
abbreviation bk_tape where "bk_tape rf \<equiv> map BkRef (rev (ref_tape (rev rf)))"
abbreviation bk_tree where "bk_tree fs \<equiv> map BkBeam (frame_beams fs)"
abbreviation bk_sums where "bk_sums fs \<equiv> map BkFr (fr_sums fs)"
abbreviation bk_starts where "bk_starts os \<equiv> map (\<lambda>x. bk_open x) (map open_view os)"

definition bk_leaf :: "bk_store \<Rightarrow> bc_leaf \<Rightarrow> bk_store" where
  "bk_leaf s lf = s(BkKind := bk_kind lf, BkBody := bk_ink (bk_body lf), BkWait := bk_ink (bk_wait lf),
    BkRun := bk_ink (bk_run lf), BkInfo := bk_ink (bk_info lf))"

definition bk_base :: "bk_store \<Rightarrow> bc_frame list \<Rightarrow> references \<Rightarrow> bk_store" where
  "bk_base s fs rf = s(BkFrames := bk_sums fs, BkTree := bk_tree fs, BkDefs := bk_tape rf)"

definition bk_cfg :: "bk_store \<Rightarrow> bc_cfg \<Rightarrow> bk_store" where
  "bk_cfg s c = bk_leaf (bk_base s (bfs c) (brf c)) (blf c)"

definition bk_clean :: "bk_store \<Rightarrow> bool" where
  "bk_clean s \<longleftrightarrow> (\<forall>i\<in>set [BkText,BkA,BkB,BkC,BkD,BkE,BkF,BkG,BkH,BkI,BkJ,BkK]. s i = [])"

lemma bk_clean_rows:
  "bk_clean s \<Longrightarrow> s BkText = []"
  "bk_clean s \<Longrightarrow> s BkA = []"
  "bk_clean s \<Longrightarrow> s BkB = []"
  "bk_clean s \<Longrightarrow> s BkC = []"
  "bk_clean s \<Longrightarrow> s BkD = []"
  "bk_clean s \<Longrightarrow> s BkE = []"
  "bk_clean s \<Longrightarrow> s BkF = []"
  "bk_clean s \<Longrightarrow> s BkG = []"
  "bk_clean s \<Longrightarrow> s BkH = []"
  "bk_clean s \<Longrightarrow> s BkI = []"
  "bk_clean s \<Longrightarrow> s BkJ = []"
  "bk_clean s \<Longrightarrow> s BkK = []"
  by (simp_all add: bk_clean_def)

lemma bk_cfg_simps:
  "bk_cfg s (BCfg fs lf rf) = bk_leaf (bk_base s fs rf) lf"
  by (simp add: bk_cfg_def)

lemma bk_clean_cfg [simp]: "bk_clean (bk_cfg s c) = bk_clean s"
  by (simp add: bk_clean_def bk_cfg_def bk_leaf_def bk_base_def)

lemma bk_frame_count: "length (bk_sums fs) = length fs" by (simp add: fr_sums_def)

end
