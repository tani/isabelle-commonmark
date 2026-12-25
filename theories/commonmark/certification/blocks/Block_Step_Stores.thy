theory Block_Step_Stores
  imports CommonMark_Grammar.Block_Step CommonMark_Frames.Block_Bank_Representation
begin

abbreviation bk_idle :: "line_token list \<Rightarrow> bk_store" where
  "bk_idle ts \<equiv> (\<lambda>_. [])(BkFeed := map BkToken ts)"

definition bk_free :: "bk_store \<Rightarrow> bool" where
  "bk_free s \<longleftrightarrow> bk_clean s \<and> s BkLine=[] \<and> s BkTag=[] \<and> s BkCursor=[] \<and> s BkOuter=[] \<and>
     s BkDebt=[] \<and> s BkOpens=[] \<and> s BkStarts=[]"

lemma bk_idle_free [simp]: "bk_free (bk_idle ts)" by (simp add: bk_free_def bk_clean_def)

definition bk_split :: "bk_store \<Rightarrow> bc_cfg \<Rightarrow> nat \<Rightarrow> bk_store" where
  "bk_split s c k = (bk_cfg s c)(BkFrames := bk_sums (drop (length (bfs c)-k) (bfs c)),
     BkOuter := bk_sums (drop k (rev (bfs c))))"

definition bk_new :: "bk_store \<Rightarrow> bc_open list \<Rightarrow> bc_term \<Rightarrow> bc_ln \<Rightarrow> bk_store" where
  "bk_new s os t l = s(BkLine:=bk_ink (leaf_payload t l), BkTag:=bk_ink (rev (leaf_run t)), BkOpens:=bk_starts os)"

definition bk_debt :: "bk_store \<Rightarrow> bc_cfg \<Rightarrow> nat \<Rightarrow> bk_store" where
  "bk_debt s c k = (bk_cfg s c)(BkDebt := replicate (length (bfs c)-k) bk_tick)"

lemma bk_free_cfg [simp]: "bk_free (bk_cfg s c) = bk_free s"
  by (simp add: bk_free_def bk_cfg_def bk_leaf_def bk_base_def bk_clean_def)

lemma bk_split_full:
  "bk_free s \<Longrightarrow> bk_split s c (length (bfs c)) = bk_cfg s c"
  by (rule ext; simp add: bk_free_def bk_split_def bk_cfg_def bk_leaf_def bk_base_def fr_sums_def)

end
