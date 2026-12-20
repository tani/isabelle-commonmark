theory Wire_Chars
imports Wire_Auto
begin

section \<open>Character tests and fixed dictionaries\<close>

lemma C_lookupD [wired]:
 "C A k \<Longrightarrow> C A (\<lambda>s. lookupD t (k s))"
 by (induction t; unfold lookupD.simps; wire)
lemma C_lower [wired]: "C A c \<Longrightarrow> C A (\<lambda>s. lower (c s))" unfolding lower_def by wire
lemma C_digit [wired]: "C A c \<Longrightarrow> C A (\<lambda>s. digit (c s))" unfolding digit_def by wire
lemma C_letter [wired]: "C A c \<Longrightarrow> C A (\<lambda>s. letter (c s))" unfolding letter_def by wire
lemma C_punct [wired]: "C A c \<Longrightarrow> C A (\<lambda>s. punct (c s))" unfolding punct_def by wire
lemma C_hexDigit [wired]: "C A c \<Longrightarrow> C A (\<lambda>s. hexDigit (c s))" unfolding hexDigit_def by wire
lemma C_scalar [wired]: "C A c \<Longrightarrow> C A (\<lambda>s. scalar (c s))" unfolding scalar_def by wire
lemma C_casefold [wired]: "C A c \<Longrightarrow> C A (\<lambda>s. casefold t (c s))" unfolding casefold_def by wire
lemma C_whitespace [wired]: "C A c \<Longrightarrow> C A (\<lambda>s. whitespace t (c s))" unfolding whitespace_def by wire
lemma C_punctuation [wired]: "C A c \<Longrightarrow> C A (\<lambda>s. punctuation t (c s))" unfolding punctuation_def by wire
lemma C_rtrim [wired]: "C A xs \<Longrightarrow> C A (\<lambda>s. rtrim (xs s))" unfolding rtrim_def by wire
lemma C_trim [wired]: "C A xs \<Longrightarrow> C A (\<lambda>s. trim (xs s))" unfolding trim_def by wire
lemma C_ordinary [wired]: "C A c \<Longrightarrow> C A (\<lambda>s. ordinary (c s))" unfolding ordinary_def by wire
lemma C_gap [wired]: "C A xs \<Longrightarrow> C A (\<lambda>s. gap (xs s))" unfolding gap_def by wire

end
