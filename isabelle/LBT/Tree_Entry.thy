theory Tree_Entry
imports Tree_Start Tree_Driver
begin

section \<open>Input and output of the document machine\<close>

text \<open>Each source character is represented independently. The prefix word
of a list is a homomorphic image with a single terminating zero. No
auxiliary track is initialized with the result of parsing.\<close>

abbreviation sourceL where "sourceL S \<equiv> listL (symbolL S)"
abbreviation sourceBitsL where "sourceBitsL S xs \<equiv> bitsL (sourceL S xs)"
abbreviation syntaxBitsL where "syntaxBitsL t d \<equiv> bitsL (outL t (encodeDoc d))"

lemma word_bitsL:
 "bitsL (listL e xs) = concat (map (\<lambda>x. True # bitsL (e x)) xs) @ [False]"
 by (induction xs) simp_all

lemma source_injectiveL:
 "finite S \<Longrightarrow> set xs \<subseteq> S \<Longrightarrow> set ys \<subseteq> S \<Longrightarrow> sourceBitsL S xs = sourceBitsL S ys \<Longrightarrow> xs=ys"
 by (rule symbol_list_inj, assumption+, rule bitsL_inj, assumption)

lemma syntax_injectiveL:
 assumes "syntaxBitsL t (parse t xs) = syntaxBitsL t (parse t ys)"
 shows "parse t xs = parse t ys"
proof -
 have w: "encodeDoc (parse t xs) = encodeDoc (parse t ys)"
  by (rule symbol_list_inj[OF output_finite conjunct1[OF output_linear] conjunct1[OF output_linear]
       bitsL_inj[OF assms]])
 show ?thesis using arg_cong[OF w, of decodeDoc] by simp
qed

lemma source_lengthL:
 assumes "finite S" "set xs \<subseteq> S"
 shows "length (sourceBitsL S xs) \<le> Suc (symbol_widthL S) * Suc (length xs)"
 using symbol_list_bound[OF assms(1) order_refl assms(2)] by (simp; arith)

theorem builds_initial:
 assumes "finite S"
 shows "builds (\<lambda>xs. set xs \<subseteq> S) (sourceL S) (\<lambda>xs. storeL t (word_start xs))"
 unfolding word_start_def startCM_def saveCM.simps storeL.simps
 by (rule builds_fork[OF builds_nil builds_word_start[OF assms inj_symbolL[OF assms]]])

theorem initial_classical:
 "finite S \<Longrightarrow> classicalL (\<lambda>xs. set xs \<subseteq> S) (sourceBitsL S)
      (\<lambda>xs. bitsL (storeL t (word_start xs)))"
 by (rule builds_classical[OF builds_initial])

theorem document_classical_if_step:
 assumes "finite S" "builds (reachableL t) (storeL t) (decisionL t)"
 shows "classicalL (\<lambda>xs. set xs \<subseteq> S) (sourceBitsL S)
      (\<lambda>xs. syntaxBitsL t (parse t xs))"
 by (rule builds_classical[OF builds_document[OF builds_initial[OF assms(1)] assms(2)]])
end
