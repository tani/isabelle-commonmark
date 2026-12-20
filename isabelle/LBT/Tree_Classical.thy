theory Tree_Classical
imports Tree_Compile Tree_Build Stack_Output
begin

section \<open>From tree expressions to a single finite transition table\<close>

theorem builds_classical:
 assumes "builds P A B"
 shows "classicalL P (\<lambda>x. bitsL (A x)) (\<lambda>x. bitsL (B x))"
proof -
 obtain p c where h: "\<And>x. P x \<Longrightarrow> evalL (c * costL (A x)) p (A x) (B x)"
   using assms by (elim buildsE) blast
 show ?thesis
 proof (rule actsL_classical[where p="compileL p" and K="widthL p * c"])
  fix x assume px: "P x"
  show "actsL (widthL p * c * costL (A x)) (compileL p) (bitsL (A x)) (bitsL (B x))"
   using compileL_correct[OF h[OF px], where w="[]" and l="widthL p * c * costL (A x)"]
   by (simp add: mult.assoc)
 qed
qed

end
