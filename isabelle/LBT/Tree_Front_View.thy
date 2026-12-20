theory Tree_Front_View
imports Tree_Finish
begin

section \<open>Separating the scanner's active prefix from the older openers\<close>

definition truncateL where
 "truncateL s =
   Scan (suffixI s) (prior s) (pieces s) (heightI s) (take 2 (brackets s)) (epoch s)"

text \<open>The cursor and two openers are three records. A flag ends each
record. Both projections count flags, independently of the lengths of
the unary fields. Only the front projection copies non-bracket symbols.\<close>

datatype viewCountL = View0 | View1 | View2 | View3

lemma viewCountL_finite: "finite (UNIV :: viewCountL set)"
proof -
 have eq: "(UNIV :: viewCountL set) = {View0,View1,View2,View3}"
   by (rule set_eqI, rename_tac x, case_tac x) auto
 show ?thesis by (subst eq) simp
qed

fun decViewL where
 "decViewL View0 = View0"
| "decViewL View1 = View0"
| "decViewL View2 = View1"
| "decViewL View3 = View2"

fun numViewL :: "viewCountL \<Rightarrow> nat" where
 "numViewL View0 = 0"
| "numViewL View1 = Suc 0"
| "numViewL View2 = Suc (Suc 0)"
| "numViewL View3 = Suc (Suc (Suc 0))"

fun skipViewL where
 "skipViewL View0 w = w"
| "skipViewL View1 w = skip_record w"
| "skipViewL View2 w = skip_record (skip_record w)"
| "skipViewL View3 w = skip_record (skip_record (skip_record w))"

abbreviation bracketLettersL :: "bracket_cell list \<Rightarrow> scanner_cell list" where
 "bracketLettersL \<equiv> map (\<lambda>c. Inr (Inl c))"
abbreviation spanLettersL :: "span_cell list \<Rightarrow> scanner_cell list" where
 "spanLettersL \<equiv> map (\<lambda>c. Inr (Inr c))"

fun viewStepL :: "bool \<Rightarrow> viewCountL \<Rightarrow> scanner_cell \<Rightarrow> viewCountL \<times> scanner_cell list" where
 "viewStepL f q (Inr (Inl c)) =
   ((case c of BracketFlag _ \<Rightarrow> decViewL q | _ \<Rightarrow> q),
     if f = (q \<noteq> View0) then [Inr (Inl c)] else [])"
| "viewStepL f q x = (q,if f then [x] else [])"

abbreviation viewL where "viewL f q \<equiv> mealyL (viewStepL f) (\<lambda>_. []) q"
abbreviation frontWordL where "frontWordL \<equiv> viewL True View3"
abbreviation tailWordL where "tailWordL \<equiv> viewL False View3"

lemma viewL_spans:
 "viewL f q (spanLettersL vs) = (if f then spanLettersL vs else [])"
 by (induction vs) simp_all

lemma viewL_unary:
 "viewL f q (bracketLettersL (replicate n AdvanceRaw) @ w) =
   (if f = (q \<noteq> View0) then bracketLettersL (replicate n AdvanceRaw) else []) @ viewL f q w"
 "viewL f q (bracketLettersL (replicate n LowerHeight) @ w) =
   (if f = (q \<noteq> View0) then bracketLettersL (replicate n LowerHeight) else []) @ viewL f q w"
 "viewL f q (bracketLettersL (replicate n LowerEpoch) @ w) =
   (if f = (q \<noteq> View0) then bracketLettersL (replicate n LowerEpoch) else []) @ viewL f q w"
 by (induction n) (simp_all split: if_splits)

lemma viewL_record:
 "viewL f q (bracketLettersL (store_chain r h e (Bracket ys k img j # bs)) @ w) =
  (if f = (q \<noteq> View0) then bracketLettersL (store_chain r h e [Bracket ys k img j]) else []) @
  viewL f (decViewL q) (bracketLettersL (store_chain (length ys) k j bs) @ w)"
 by (simp add: viewL_unary split: if_splits del: map_replicate)

lemma front_chainL:
 "viewL True q (bracketLettersL (store_chain r h e bs) @ spanLettersL vs) =
  bracketLettersL (store_chain r h e (take (numViewL q) bs)) @ spanLettersL vs"
proof (induction bs arbitrary: q r h e)
 case Nil
 show ?case by (simp add: viewL_spans)
next
 case (Cons b bs)
 obtain ys k img j where b: "b = Bracket ys k img j" by (cases b) simp
 show ?case unfolding b
   by (subst viewL_record, subst Cons.IH, cases q) simp_all
qed

lemma tail_chainL:
 "viewL False q (bracketLettersL (store_chain r h e bs) @ spanLettersL vs) =
  bracketLettersL (skipViewL q (store_chain r h e bs))"
proof (induction bs arbitrary: q r h e)
 case Nil
 show ?case by (cases q) (simp_all add: viewL_spans)
next
 case (Cons b bs)
 obtain ys k img j where b: "b = Bracket ys k img j" by (cases b) simp
 show ?case unfolding b
   by (subst viewL_record, subst Cons.IH, cases q) simp_all
qed

lemma frontWordL_scanner:
 "frontWordL (enc_scanner xs s) = enc_scanner xs (truncateL s)"
 unfolding enc_scanner_def bracket_code_def truncateL_def
 by (simp only: map_append map_map comp_def mealyL.simps viewStepL.simps fst_conv snd_conv
       append_Cons append_Nil front_chainL) (simp add: numeral_2_eq_2)

lemma tailWordL_scanner:
 "tailWordL (enc_scanner xs s) = map (\<lambda>c. Inr (Inl c)) (older_code (bracket_code xs s))"
 unfolding enc_scanner_def bracket_code_def older_code_def
 by (simp only: map_append map_map comp_def mealyL.simps viewStepL.simps fst_conv snd_conv
       if_False append_Cons append_Nil tail_chainL skipViewL.simps)

theorem builds_frontWordL:
 "builds (\<lambda>z. set z \<subseteq> scanner_cells t) (listL (symbolL (scanner_cells t)))
      (\<lambda>z. listL (symbolL (scanner_cells t)) (frontWordL z))"
 by (rule builds_mealy[OF scanner_cells_finite inj_symbolL[OF scanner_cells_finite] viewCountL_finite])

theorem builds_tailWordL:
 "builds (\<lambda>z. set z \<subseteq> scanner_cells t) (listL (symbolL (scanner_cells t)))
      (\<lambda>z. listL (symbolL (scanner_cells t)) (tailWordL z))"
 by (rule builds_mealy[OF scanner_cells_finite inj_symbolL[OF scanner_cells_finite] viewCountL_finite])

end
