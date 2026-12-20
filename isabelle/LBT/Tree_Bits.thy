theory Tree_Bits
imports Stack_Program
begin

section \<open>Prefix codes for binary data\<close>

datatype datumL = NilL | PairL datumL datumL

primrec bitsL :: "datumL \<Rightarrow> bool list" where
 "bitsL NilL = [False]"
| "bitsL (PairL a b) = True # bitsL a @ bitsL b"

abbreviation costL where "costL t \<equiv> length (bitsL t)"

lemma bitsL_prefix:
 "(bitsL a @ u = bitsL b @ v) = (a=b \<and> u=v)"
 by (induction a arbitrary: b u v) (case_tac b; simp_all add: conj_assoc)+

theorem bitsL_inj: "bitsL a = bitsL b \<Longrightarrow> a=b"
 using bitsL_prefix[of a "[]" b "[]"] by simp

lemma bitsL_positive: "0 < costL x" by (cases x) simp_all

definition bank :: "bool list \<Rightarrow> mem" where
 "bank w = (\<lambda>r. if r=W then w else [])"
lemma bank_fits [simp]: "fitsS k (bank w) \<longleftrightarrow> length w \<le> k"
 by (auto simp: fitsS_def bank_def split: if_splits)

abbreviation actsL where "actsL k p xs ys \<equiv> execS k p (bank xs) [] (bank ys)"

lemma seqL: "actsL k p xs ys \<Longrightarrow> actsL k q ys zs \<Longrightarrow> actsL k (SeqS p q) xs zs"
 using execS.seq[where u="[]" and v="[]"] by simp

lemma pushL: "Suc (length xs) \<le> k \<Longrightarrow> actsL k (DoS (PushS W b)) xs (b#xs)"
proof -
 have eq: "actS (PushS W b) (bank xs) = bank (b#xs)"
   by (rule ext) (simp add: bank_def)
 show "Suc (length xs) \<le> k \<Longrightarrow> actsL k (DoS (PushS W b)) xs (b#xs)"
   using execS.act[where a="PushS W b" and k=k and m="bank xs"] by (simp add: eq del: actS.simps)
qed

lemma popL: "Suc (length xs) \<le> k \<Longrightarrow> actsL k (DoS (PopS W)) (b#xs) xs"
proof -
 have eq: "actS (PopS W) (bank (b#xs)) = bank xs"
   by (rule ext) (simp add: bank_def)
 show "Suc (length xs) \<le> k \<Longrightarrow> actsL k (DoS (PopS W)) (b#xs) xs"
   using execS.act[where a="PopS W" and k=k and m="bank (b#xs)"] by (simp add: eq del: actS.simps)
qed
end
