theory Block_Input
imports Extraction_Space Block_Alphabet
begin

section \<open>Input alphabet and the extracted document\<close>

lemma splitGlyphs_valid:
 assumes "valid_ref_word t xs" "valid_ref_word t cur" "rows_valid t acc"
 shows "rows_valid t (splitGlyphs xs sep cur acc)"
 using assms
proof (induction xs arbitrary: cur acc)
 case Nil
 then show ?case by simp
next
 case (Cons c cs)
 have cs: "valid_ref_word t cs" using Cons.prems by auto
 show ?case
 proof (cases "c=sep")
  case True
  have "rows_valid t (splitGlyphs cs sep [] (rev cur # acc))"
    by (rule Cons.IH[OF cs]) (simp_all add: Cons.prems)
  then show ?thesis by (simp add: True)
 next
  case False
  have "rows_valid t (splitGlyphs cs sep (c#cur) acc)"
    by (rule Cons.IH[OF cs _ Cons.prems(3)]) (use Cons.prems in auto)
  then show ?thesis by (simp add: False)
 qed
qed

lemma rowsOf_valid:
 assumes "valid_ref_word t xs"
 shows "rows_valid t (rowsOf xs)"
proof -
 have h: "rows_valid t (splitGlyphs xs lf [] [])"
   by (rule splitGlyphs_valid[OF assms]) simp_all
 show ?thesis using h by (auto simp: rowsOf_def Let_def split: if_splits dest: in_set_butlastD)
qed

lemma normalizeAcc_valid:
 assumes "valid_ref_word t acc"
 shows "valid_ref_word t (normalizeAcc xs cr acc)"
 using assms
proof (induction xs arbitrary: cr acc)
 case Nil
 then show ?case by simp
next
 case (Cons c cs)
 have d: "(if c=13 then lf else scalar c) \<in> ref_chars t"
   by (rule subsetD[OF ref_chars_unicode]) (simp add: scalar_range)
 show ?case unfolding normalizeAcc.simps
   by (rule Cons.IH, cases "c=lf \<and> cr") (simp_all add: d Cons.prems)
qed
lemma normalize_valid: "valid_ref_word t (normalize xs)"
 unfolding normalize_def by (rule normalizeAcc_valid) simp

theorem extract_valid:
 assumes src: "valid_ref_word t xs" and res: "extractBlocks t xs = (bs,ds)"
 shows "(\<forall>b\<in>set bs. leaf_valid t b) \<and> tape_valid t ds"
proof -
 have h: "cursor_valid t (finalB t xs)"
   unfolding finalB_def initialB_def by (rule sequence_valid[OF rowsOf_valid[OF src]])
 obtain s env rest where c: "finalB t xs = Cursor s env rest" by (cases "finalB t xs")
 have bs: "bs = rev (flushB s)" and ds: "ds = rev env"
   using res by (simp_all add: extract_eq c)
 show ?thesis unfolding bs ds using h by (simp add: c siblings_valid_def)
qed
end
