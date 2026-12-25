theory Row_Budget
  imports CommonMark_Syntax.Character_Attributes
begin

section \<open>Uniform bounds on scalar expansions\<close>

fun rt_short :: "nat \<Rightarrow> rtree \<Rightarrow> bool" where
  "rt_short n RLeaf = True"
| "rt_short n (RNode l lo hi vs r) =
    (length vs \<le> n \<and> rt_short n l \<and> rt_short n r)"

lemma rt_short_lookup:
  "rt_short n t \<Longrightarrow> rt_lookup t k = Some vs \<Longrightarrow> length vs \<le> n"
  by (induction t) (auto split: if_splits)

text \<open>Check the literal trees with rewriting, without evaluating keys
  or expanding any of the numeric character values.\<close>

lemma short_nodes:
  "rt_short 3 (RNode l lo hi [x] r) = (rt_short 3 l \<and> rt_short 3 r)"
  "rt_short 3 (RNode l lo hi [x,y] r) = (rt_short 3 l \<and> rt_short 3 r)"
  "rt_short 3 (RNode l lo hi [x,y,z] r) = (rt_short 3 l \<and> rt_short 3 r)"
  "rt_short 2 (RNode l lo hi [x] r) = (rt_short 2 l \<and> rt_short 2 r)"
  "rt_short 2 (RNode l lo hi [x,y] r) = (rt_short 2 l \<and> rt_short 2 r)"
  by simp_all

lemma short_2: "rt_short 3 rows_2"
  by (simp only: rows_2_def short_nodes rt_short.simps(1) simp_thms
      rows_2_chunk_0_def rows_2_chunk_1_def rows_2_chunk_2_def rows_2_chunk_3_def
      rows_2_chunk_4_def rows_2_chunk_5_def rows_2_chunk_6_def rows_2_chunk_7_def
      rows_2_chunk_8_def rows_2_chunk_9_def rows_2_chunk_10_def rows_2_chunk_11_def
      rows_2_chunk_12_def rows_2_chunk_13_def rows_2_chunk_14_def rows_2_chunk_15_def
      rows_2_chunk_16_def rows_2_chunk_17_def rows_2_chunk_18_def rows_2_chunk_19_def
      rows_2_chunk_20_def rows_2_chunk_21_def rows_2_chunk_22_def rows_2_chunk_23_def
      rows_2_chunk_24_def rows_2_chunk_25_def rows_2_chunk_26_def rows_2_chunk_27_def
      rows_2_chunk_28_def rows_2_chunk_29_def rows_2_chunk_30_def rows_2_chunk_31_def
    )

lemma short_3: "rt_short 2 rows_3"
  by (simp only: rows_3_def short_nodes rt_short.simps(1) simp_thms
      rows_3_chunk_0_def rows_3_chunk_1_def rows_3_chunk_2_def rows_3_chunk_3_def
      rows_3_chunk_4_def rows_3_chunk_5_def rows_3_chunk_6_def rows_3_chunk_7_def
      rows_3_chunk_8_def rows_3_chunk_9_def rows_3_chunk_10_def rows_3_chunk_11_def
      rows_3_chunk_12_def rows_3_chunk_13_def rows_3_chunk_14_def rows_3_chunk_15_def
      rows_3_chunk_16_def rows_3_chunk_17_def rows_3_chunk_18_def rows_3_chunk_19_def
      rows_3_chunk_20_def rows_3_chunk_21_def rows_3_chunk_22_def rows_3_chunk_23_def
      rows_3_chunk_24_def rows_3_chunk_25_def rows_3_chunk_26_def rows_3_chunk_27_def
      rows_3_chunk_28_def rows_3_chunk_29_def rows_3_chunk_30_def rows_3_chunk_31_def
      rows_3_chunk_32_def rows_3_chunk_33_def rows_3_chunk_34_def rows_3_chunk_35_def
      rows_3_chunk_36_def rows_3_chunk_37_def rows_3_chunk_38_def rows_3_chunk_39_def
      rows_3_chunk_40_def rows_3_chunk_41_def rows_3_chunk_42_def rows_3_chunk_43_def
      rows_3_chunk_44_def rows_3_chunk_45_def rows_3_chunk_46_def rows_3_chunk_47_def
      rows_3_chunk_48_def rows_3_chunk_49_def rows_3_chunk_50_def rows_3_chunk_51_def
      rows_3_chunk_52_def rows_3_chunk_53_def rows_3_chunk_54_def rows_3_chunk_55_def
      rows_3_chunk_56_def rows_3_chunk_57_def rows_3_chunk_58_def rows_3_chunk_59_def
      rows_3_chunk_60_def rows_3_chunk_61_def rows_3_chunk_62_def rows_3_chunk_63_def
    )

lemma full_fold_bound: "length (full_fold c) \<le> 3"
proof -
  have short: "rt_short 3 (row_table 2)" by (simp add: row_table_def short_2)
  show ?thesis by (auto simp: full_fold_def row_lookup_def split: option.splits
       dest: rt_short_lookup[OF short])
qed

lemma entity_name_bound: "entity_name xs = Some ys \<Longrightarrow> length ys \<le> 2"
proof -
  have short: "rt_short 2 (row_table 3)" by (simp add: row_table_def short_3)
  show "entity_name xs = Some ys \<Longrightarrow> length ys \<le> 2"
    by (auto simp: entity_name_def row_lookup_def split: if_splits option.splits
       dest: rt_short_lookup[OF short])
qed

end
