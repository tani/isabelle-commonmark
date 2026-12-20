theory Wire_Brackets
imports Wire_State
begin

section \<open>Reading the absolute fields of the three visible records\<close>

text \<open>Each record encodes three differences followed by the image flag.
Counting a given token through the end of a record recovers the cumulative
difference from the cursor origin. The last flag belongs to that record.\<close>

abbreviation selectW where
 "selectW f \<equiv> mealyL (\<lambda>(_::unit) c. ((),f c)) (\<lambda>_. []) ()"

abbreviation unitsW :: "bracket_cell \<Rightarrow> scanner_cell \<Rightarrow> unit list" where
 "unitsW b c \<equiv> if c = Inr (Inl b) then [()] else []"

definition countW :: "bracket_cell \<Rightarrow> scanner_cell list \<Rightarrow> nat" where
 "countW b z = length (selectW (unitsW b) z)"

fun imageFlagW :: "scanner_cell \<Rightarrow> bool list" where
 "imageFlagW (Inr (Inl (BracketFlag b))) = [b]"
| "imageFlagW _ = []"

fun priorW :: "scanner_cell \<Rightarrow> nat list" where
 "priorW (Inl n) = [n]"
| "priorW _ = []"

abbreviation flagsW where "flagsW \<equiv> selectW imageFlagW"

lemma countW_step:
 "countW c (d#zs) = (if d = Inr (Inl c) then 1 else 0) + countW c zs"
 by (simp add: countW_def split: if_splits)

lemma countW_run:
 "countW c (bracketLettersL (replicate n d) @ zs) = (if c = d then n else 0) + countW c zs"
 by (induction n) (simp_all add: countW_step split: if_splits)

lemma flagsW_run:
 "flagsW (bracketLettersL (replicate n AdvanceRaw) @ zs) = flagsW zs"
 "flagsW (bracketLettersL (replicate n LowerHeight) @ zs) = flagsW zs"
 "flagsW (bracketLettersL (replicate n LowerEpoch) @ zs) = flagsW zs"
 by (induction n) simp_all

lemma ignore_spansW [simp]:
 "countW c (spanLettersL vs) = 0"
 "flagsW (spanLettersL vs) = []"
 by (induction vs) (simp_all add: countW_step countW_def)

abbreviation recordWordW where
 "recordWordW r h e bs vs \<equiv> bracketLettersL (store_chain r h e bs) @ spanLettersL vs"

lemma record_countersW:
 "countW AdvanceRaw (recordWordW r h e (Bracket ys k img j # bs) vs) =
    length ys - r + countW AdvanceRaw (recordWordW (length ys) k j bs vs)"
 "countW LowerHeight (recordWordW r h e (Bracket ys k img j # bs) vs) =
    h - k + countW LowerHeight (recordWordW (length ys) k j bs vs)"
 "countW LowerEpoch (recordWordW r h e (Bracket ys k img j # bs) vs) =
    e - j + countW LowerEpoch (recordWordW (length ys) k j bs vs)"
 "flagsW (recordWordW r h e (Bracket ys k img j # bs) vs) =
    img # flagsW (recordWordW (length ys) k j bs vs)"
 by (simp_all only: store_chain.simps map_append append_assoc list.map append_Cons flagsW_run countW_run countW_step, simp_all)

lemma flagsW_length:
 "length (flagsW (recordWordW r h e bs vs)) = length bs"
 by (induction bs arbitrary: r h e)
    (simp, rename_tac b bs r h e, case_tac b, simp only: record_countersW length_Cons)

definition recordW :: "glyphs \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> scanner_cell list \<Rightarrow> bracketStateW" where
 "recordW x r h e z = (drop (length x - (r + countW AdvanceRaw z)) x,
    h - countW LowerHeight z, hd (rev (flagsW z)), e - countW LowerEpoch z)"

lemma read_recordW:
 assumes "bracket_chain x r h e bs" "bs \<noteq> []"
 shows "recordW x r h e (recordWordW r h e bs vs) = bracketState (last bs)"
 using assms
proof (induction bs arbitrary: r h e)
 case Nil then show ?case by simp
next
 case (Cons b bs)
 obtain ys k img j where b: "b = Bracket ys k img j" by (cases b) simp
 have hh: "r \<le> length ys" "k \<le> h" "j \<le> e" "drop (length x - length ys) x = ys"
     "bracket_chain x (length ys) k j bs" using Cons.prems(1) by (simp_all add: b)
 have raw: "r + (length ys - r + n) = length ys + n" for n using hh(1) by arith
 have low: "h - (h-k+n) = k-n" "e - (e-j+n) = j-n" for n using hh(2,3) by arith+
 show ?case
 proof (cases "bs = []")
   case True
   show ?thesis
     unfolding b recordW_def record_countersW raw low
     by (simp add: True hh(4))
 next
   case False
   let ?w = "recordWordW (length ys) k j bs vs"
   have ne: "rev (flagsW ?w) \<noteq> []" using flagsW_length[of "length ys" k j bs vs] False by auto
   have f: "hd (rev (flagsW ?w) @ [img]) = hd (rev (flagsW ?w))"
     using ne by (cases "rev (flagsW ?w)") simp_all
   show ?thesis unfolding b recordW_def record_countersW raw low
     using Cons.IH[OF hh(5) False, unfolded recordW_def] by (simp only: rev.simps f last.simps False if_False)
 qed
qed

lemma prefix_chainW:
 "bracket_chain x r h e bs \<Longrightarrow> bracket_chain x r h e (take n bs)"
proof (induction bs arbitrary: r h e n)
 case Nil then show ?case by simp
next
 case (Cons b bs)
 then show ?case by (cases b; cases n) auto
qed

lemma front_dataW:
 assumes p: "frontDomainL t (d,x,s)"
 shows "set d \<subseteq> ref_alphabet t" "set x \<subseteq> ref_chars t" "set (enc_scanner x s) \<subseteq> scanner_cells t"
       "bracket_chain x 0 (length x) (length x) (bracket_view s)" "length (brackets s) \<le> 2"
proof -
 let ?ks = "map fst (unpack_refs d)"
 obtain i where i: "i < length x" and s: "s = truncateL (scanned t ?ks x i)"
     and d: "set d \<subseteq> ref_alphabet t" and x: "valid_ref_word t x" using p by (elim front_originW)
 let ?u = "scanned t ?ks x i"
 show "set d \<subseteq> ref_alphabet t" "set x \<subseteq> ref_chars t" using d x by simp_all
 show "length (brackets s) \<le> 2" by (simp add: s truncateL_def)
 show "set (enc_scanner x s) \<subseteq> scanner_cells t"
   by (rule scanner_fieldsW[where u="?u", OF enc_scanner_alphabet[OF x]])
      (simp_all add: s truncateL_def)
 have start: "bracket_inv x 0 (Scan x lf [] 0 [] 0)" by (simp add: bracket_inv_def)
 have inv: "bracket_inv x i ?u"
   using scanner_chain_all[OF nextInline_suffix start, where n=i and t=t and ks="?ks"] by simp
 have suf: "\<exists>pre. x = pre @ suffixI ?u" using inv unfolding bracket_inv_def by blast
 have full: "bracket_chain x 0 (length x) (length x) (bracket_view ?u)"
   using inv i suffix_component[OF suf] unfolding bracket_inv_def by (simp; arith)
 show "bracket_chain x 0 (length x) (length x) (bracket_view s)"
   using prefix_chainW[OF full, where n="Suc 2"] by (simp add: s truncateL_def)
qed

abbreviation visibleW where
 "visibleW x q z \<equiv> recordW x 0 (length x) (length x) (viewL True q z)"

lemma view_scannerW:
 "viewL True q (enc_scanner x s) =
    Inl (prior s) # recordWordW 0 (length x) (length x)
       (take (numViewL q) (bracket_view s)) (enc_stack (pieces s))"
 unfolding enc_scanner_def bracket_code_def
 by (simp only: map_append map_map comp_def mealyL.simps viewStepL.simps fst_conv snd_conv
       if_True append_Cons append_Nil front_chainL)

lemma visible_correctW:
 assumes c: "bracket_chain x 0 (length x) (length x) (bracket_view s)"
   and q: "q \<noteq> View0"
 shows "visibleW x q (enc_scanner x s) = bracketState (last (take (numViewL q) (bracket_view s)))"
proof -
 have ne: "take (numViewL q) (bracket_view s) \<noteq> []" using q by (cases q) simp_all
 have skip: "recordW x r h e (Inl a#z) = recordW x r h e z" for r h e a z
   by (simp add: recordW_def countW_step)
 show ?thesis unfolding view_scannerW skip by (rule read_recordW[OF prefix_chainW[OF c] ne])
qed

lemma scanner_flagsW:
 "length (flagsW (enc_scanner x s)) = Suc (length (brackets s))"
 unfolding enc_scanner_def bracket_code_def
 by (simp only: map_append map_map comp_def mealyL.simps imageFlagW.simps fst_conv snd_conv
       append_Nil flagsW_length length_Cons)

definition decodeFrontW :: "glyphs \<Rightarrow> scanner_cell list \<Rightarrow> frontStateW" where
 "decodeFrontW x z =
    (let a = visibleW x View1 z
     in (fst a,hd (selectW priorW z),spanStreamL z,fst (snd a),
         take (length (flagsW z) - 1) [visibleW x View2 z, visibleW x View3 z],
         snd (snd (snd a))))"

lemma two_visibleW:
 assumes "length bs \<le> 2"
 shows "take (length bs) [bracketState (last (take 2 (a#bs))),
           bracketState (last (take 3 (a#bs)))] = map bracketState bs"
 using assms
proof (cases bs)
 case Nil then show ?thesis by simp
next
 case (Cons b cs)
 then have "cs=[] \<or> (\<exists>c. cs=[c])" using assms by (cases cs) auto
 then show ?thesis by (auto simp: Cons numeral_2_eq_2)
qed

theorem decodeFrontW_correct:
 assumes h: "frontDomainL t (d,x,s)"
 shows "decodeFrontW x (enc_scanner x s) = frontState s"
proof -
 note inv = front_dataW[OF h]
 have get: "visibleW x q (enc_scanner x s) =
            bracketState (last (take (numViewL q) (bracket_view s)))" if "q \<noteq> View0" for q
   by (rule visible_correctW[OF inv(4) that])
 have prior: "hd (selectW priorW (enc_scanner x s)) = prior s" by (simp add: enc_scanner_def)
 have first: "visibleW x View1 (enc_scanner x s) = (suffixI s,heightI s,False,epoch s)"
   by (subst get) simp_all
 have view: "View2 \<noteq> View0" "View3 \<noteq> View0" "numViewL View2 = 2" "numViewL View3 = 3"
   by simp_all
 have rest: "take (length (brackets s))
    [visibleW x View2 (enc_scanner x s), visibleW x View3 (enc_scanner x s)] =
    map bracketState (brackets s)"
   unfolding get[OF view(1)] get[OF view(2)] view(3,4) by (rule two_visibleW[OF inv(5)])
 show ?thesis by (simp add: decodeFrontW_def Let_def frontState_def first prior
    spanStreamL_scanner scanner_flagsW rest)
qed
end
