theory Extraction_Space
imports Sequence_Space
begin

section \<open>From physical lines to the complete block forest\<close>

primrec physical :: "linesCM \<Rightarrow> nat" where
 "physical [] = 0"
| "physical (x#xs) = Suc (length x + physical xs)"

lemma physical_rev: "physical (rev xs) = physical xs"
proof -
 have h: "physical (xs @ ys) = physical xs + physical ys" for xs ys
  by (induction xs) auto
 show ?thesis by (induction xs) (simp_all add: h add_ac)
qed

lemma count_split:
 "physical (splitGlyphs xs k cur acc) = Suc (length xs + length cur + physical acc)"
 by (induction xs arbitrary: cur acc) (simp_all add: physical_rev del: rev.simps split: if_splits)

definition rowsOf where
 "rowsOf xs = (let src=splitGlyphs xs lf [] [] in if xs=[] \<or> last xs=lf then butlast src else src)"

lemma physical_rows: "physical (rowsOf xs) \<le> Suc (length xs)"
proof -
 have h: "physical (butlast ys) \<le> physical ys" for ys
  by (induction ys) (auto split: if_splits)
 show ?thesis using h[of "splitGlyphs xs lf [] []"]
  by (auto simp: rowsOf_def count_split Let_def)
qed

lemma physical_ticks: "ticksB rows \<le> physical rows"
 by (induction rows) (auto intro: add_mono ink_length)

lemma physical_cols: "rows_mass rows \<le> 4 * physical rows"
proof (induction rows)
 case Nil
 then show ?case by simp
next
 case (Cons x xs)
 show ?case using Cons.IH colmass_length[of x] by (simp; arith)
qed

lemma ticks_rows: "ticksB (rowsOf xs) \<le> Suc (length xs)"
 by (rule order_trans[OF physical_ticks physical_rows])

lemma cols_rows: "rows_mass (rowsOf xs) \<le> 4 * Suc (length xs)"
 using physical_cols[of "rowsOf xs"] physical_rows[of xs] by arith

definition blocksK where "blocksK t = 4 * leafK t + 2"
definition initialB where "initialB xs = Cursor emptyB [] (rowsOf xs)"
definition finalB where
 "finalB t xs = sequenceB (Suc (2 * length xs)) t [] None False (initialB xs)"

lemma block_credit:
 "creditB t (finalB t xs) \<le> blocksK t * Suc (length xs)"
proof -
 have ink: "needB None (rowsOf xs) \<le> Suc (2 * length xs)"
  using ticks_rows[of xs] by simp
 have a: "creditB t (finalB t xs) \<le> leafK t * rows_mass (rowsOf xs) + 2 * ticksB (rowsOf xs)"
   using sequence_budget[OF ink, of t "[]" False emptyB "[]"]
   by (simp add: finalB_def initialB_def)
 have b: "leafK t * rows_mass (rowsOf xs) \<le> leafK t * (4 * Suc (length xs))"
   by (rule mult_left_mono[OF cols_rows]) simp
 have total: "blocksK t * Suc (length xs) = leafK t * (4 * Suc (length xs)) + 2 * Suc (length xs)"
   by (simp add: blocksK_def algebra_simps)
 show ?thesis unfolding total using a b ticks_rows[of xs] by arith
qed

lemma extract_eq:
 "extractBlocks t xs = (case finalB t xs of Cursor s ds rest \<Rightarrow> (rev (flushB s),rev ds))"
 by (simp add: extractBlocks_def finalB_def initialB_def rowsOf_def Let_def)

theorem extraction_mass:
 assumes "extractBlocks t xs = (bs,ds)"
 shows "forestB_mass bs + tape_mass ds \<le> blocksK t * Suc (length xs)"
 using assms block_credit[of t xs] unfolding extract_eq
 by (cases "finalB t xs") (auto simp: mass_rev sib_mass_def; arith)

lemma norm_acc_length:
 "length (normalizeAcc xs cr acc) \<le> length xs + length acc"
proof (induction xs arbitrary: cr acc)
 case Nil
 then show ?case by simp
next
 case (Cons c cs)
 let ?a = "if c=lf \<and> cr then acc else (if c=13 then lf else scalar c)#acc"
 have le: "length ?a \<le> Suc (length acc)" by simp
 show ?case using Cons.IH[of "c=13" ?a] le by (simp only: normalizeAcc.simps length_Cons; arith)
qed

lemma norm_length: "length (normalize xs) \<le> length xs"
 using norm_acc_length[of xs False "[]"] by (simp add: normalize_def)

theorem normalized_extraction:
 assumes "extractBlocks t (normalize xs) = (bs,ds)"
 shows "forestB_mass bs + tape_mass ds \<le> blocksK t * Suc (length xs)"
 by (rule order_trans[OF extraction_mass[OF assms]]) (simp add: norm_length)

end
