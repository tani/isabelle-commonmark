theory Tree_Normalize
imports Tree_Mealy CommonMark.Scalars
begin

section \<open>CommonMark normalization as a two-state transducer\<close>

text \<open>The state records whether the previous input was a carriage
return. That return already produced a line feed, so a following line
feed emits nothing. No pending output remains at end of input.\<close>

definition normStepL :: "bool \<Rightarrow> nat \<Rightarrow> bool \<times> glyphs" where
 "normStepL cr c = (c = 13,
   if c = lf \<and> cr then [] else [if c = 13 then lf else scalar c])"

lemma normalizeAcc_mealy:
 "normalizeAcc xs cr acc = rev acc @ mealyL normStepL (\<lambda>_. []) cr xs"
 by (induction xs arbitrary: cr acc) (simp_all add: normStepL_def split: if_splits)

theorem normalize_mealy:
 "normalize xs = mealyL normStepL (\<lambda>_. []) False xs"
 by (simp add: normalize_def normalizeAcc_mealy)

theorem builds_normalize:
 assumes syms: "finite S" and dec: "inj_on e S"
 shows "builds (\<lambda>xs. set xs \<subseteq> S) (listL e) (\<lambda>xs. listL g (normalize xs))"
 unfolding normalize_mealy by (rule builds_mealy[OF syms dec]) simp

text \<open>The output alphabet bound holds even for raw inputs outside
the Unicode range. Only the compiler needs a finite input alphabet.\<close>

lemma normStepL_alphabet:
 "set (snd (normStepL cr c)) \<subseteq> {..1114111}"
 by (auto simp: normStepL_def scalar_range split: if_splits)

lemma normalized_subset: "set (normalize xs) \<subseteq> {..1114111}"
proof -
 have "set (mealyL normStepL (\<lambda>_. []) cr xs) \<subseteq> {..1114111}" for cr
   by (induction xs arbitrary: cr) (simp_all add: normStepL_alphabet)
 then show ?thesis by (simp add: normalize_mealy)
qed

theorem normalized_alphabet: "\<exists>T. finite T \<and> (\<forall>xs. set (normalize xs) \<subseteq> T)"
 by (rule exI[of _ "{..1114111}"]) (simp add: normalized_subset)

end
