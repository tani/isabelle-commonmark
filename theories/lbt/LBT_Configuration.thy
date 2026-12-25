theory LBT_Configuration
  imports LBT_Machine
begin

text \<open>In @{text "Conf q l r out"}, the head scans the first cell of
  @{text r}. The cells to its left and the output prefix are both reversed.
  Only the two tape halves count towards the workspace bound.\<close>

datatype ('q,'a,'b) configuration = Conf 'q "'a list" "'a list" "'b list"

fun tape_size :: "('q,'a,'b) configuration \<Rightarrow> nat" where
 "tape_size (Conf q l r out) = length l + length r"

fun control :: "('q,'a,'b) configuration \<Rightarrow> 'q" where
 "control (Conf q l r out) = q"

fun result :: "('q,'a,'b) configuration \<Rightarrow> 'b list" where
 "result (Conf q l r out) = rev out"

fun alphabet_ok :: "'q set \<Rightarrow> 'a set \<Rightarrow> 'b set \<Rightarrow> ('q,'a,'b) configuration \<Rightarrow> bool" where
 "alphabet_ok Q A B (Conf q l r out) =
   (q \<in> Q \<and> set l \<subseteq> A \<and> set r \<subseteq> A \<and> set out \<subseteq> B)"

end
