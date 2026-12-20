theory Tree_Block_View
imports Tree_Phases
begin

section \<open>Recognizing a completed block traversal\<close>

lemma block_input_validL:
 "blockDomainL t b \<Longrightarrow> set (machine_code b) \<subseteq> machine_alphabet t"
 unfolding blockDomainL_def using reachableL_valid by fastforce

lemma builds_block_passL:
 fixes d :: "'q \<Rightarrow> bcell option \<Rightarrow> 'q \<times> 'a list" and q :: 'q
 assumes fin: "finite (UNIV::'q set)"
 shows "builds (blockDomainL t) (blockInputL t)
    (\<lambda>b. listL g (mealyL d h q (machine_code b)))"
 by (rule builds_cong[OF builds_mealy[OF machine_alphabet_finite
      inj_symbolL[OF machine_alphabet_finite] fin, where d=d and g=g and h=h and q=q],
      where f=machine_code]) (simp_all add: block_input_validL)

text \<open>An invocation always takes another step. A return takes a step
exactly when the call stack has a slot, including a spent one.
The first witnessing symbol emits a unit and disables further output.\<close>

fun activeCellL :: "bcell option \<Rightarrow> bool" where
 "activeCellL (Some (ModeC (Some e))) = True"
| "activeCellL (Some (RetC r)) = True"
| "activeCellL _ = False"

definition activeStepL :: "bool \<Rightarrow> bcell option \<Rightarrow> bool \<times> unit list" where
 "activeStepL seen x =
   (seen \<or> activeCellL x, if \<not>seen \<and> activeCellL x then [()] else [])"

definition activeWordL where
 "activeWordL w = (\<exists>x\<in>set w. activeCellL x)"

lemma active_scanL:
 "mealyL activeStepL (\<lambda>_. []) seen w = (if \<not>seen \<and> activeWordL w then [()] else [])"
 unfolding activeWordL_def
 by (induction w arbitrary: seen) (auto simp: activeStepL_def split: if_splits)

lemma active_word_simps [simp]:
 "\<not> activeWordL []"
 "activeWordL (x#w) = (activeCellL x \<or> activeWordL w)"
 "activeWordL (v@w) = (activeWordL v \<or> activeWordL w)"
 by (auto simp: activeWordL_def)

lemma active_fieldsL [simp]:
 "\<not> activeWordL (unaryB n)"
 "\<not> activeWordL (fieldB GlyphC xs)"
 "\<not> activeWordL (fieldB DataC ds)"
 "\<not> activeWordL (fieldB BlockC bs)"
 by (auto simp: activeWordL_def unaryB_def fieldB_def in_set_replicate)

lemma active_rowsL [simp]: "\<not> activeWordL (rows_code rows)"
 by (induction rows) simp_all

lemma active_cursorL [simp]: "\<not> activeWordL (cursor_code c)"
 by (cases c) (simp add: siblings_code_def)

lemma active_slotsL [simp]: "activeWordL (slots_code ks) = (ks \<noteq> [])"
 by (cases ks rule: slots_code.cases) simp_all

lemma active_machineL: "activeWordL (machine_code b) = (block_step t b \<noteq> None)"
proof (cases b)
 case (InvokeB n fl e c ks)
 show ?thesis unfolding InvokeB
   by (cases n) (simp_all add: machine_code_def split: decisionB.splits)
next
 case (YieldB n c ks)
 show ?thesis unfolding YieldB
   by (cases ks rule: slots_code.cases) (simp_all add: machine_code_def)
qed

theorem builds_block_guardL:
 "builds (blockDomainL t) (blockInputL t)
        (\<lambda>b. if block_step t b = None then NilL else doneL NilL)"
 by (rule builds_replace[OF builds_block_passL[where d=activeStepL and h="\<lambda>_. []"
     and q=False and g="\<lambda>_. NilL"]])
    (simp_all add: active_scanL active_machineL[where t=t])

section \<open>The two words returned by the outermost block traversal\<close>

abbreviation endBlockL where
 "endBlockL s \<equiv> YieldB (fst s)
     (Cursor (fst (snd s)) (fst (snd (snd s))) (snd (snd (snd s)))) []"

lemma end_validL:
 assumes "blockDomainL t (endBlockL s)"
 shows "set (pack_blocks (flushB (fst (snd s)))) \<subseteq> block_cells t \<and>
        set (encode_refs (fst (snd (snd s)))) \<subseteq> ref_alphabet t"
proof -
 have word: "set (machine_code (endBlockL s)) \<subseteq> machine_alphabet t"
    by (rule block_input_validL[OF assms])
 have sibs: "\<And>x. x\<in>set (pack_blocks (flushB (fst (snd s)))) \<Longrightarrow>
   Some (BlockC x) \<in> machine_alphabet t"
   by (rule subsetD[OF word]) (auto simp: machine_code_def siblings_code_def fieldB_def)
 have refs: "\<And>x. x\<in>set (encode_refs (fst (snd (snd s)))) \<Longrightarrow>
   Some (DataC x) \<in> machine_alphabet t"
   by (rule subsetD[OF word]) (auto simp: machine_code_def siblings_code_def fieldB_def)
 show ?thesis using sibs refs unfolding machine_alphabet_def by auto
qed

text \<open>Once all slots are gone, every BlockC belongs to the active
siblings and every DataC to the reference tape. The scans preserve
their order and ignore the unary budget, flags, and residual rows.\<close>

fun siblingCellL :: "bcell option \<Rightarrow> eventCellL list" where
 "siblingCellL (Some (BlockC x)) = [x]"
| "siblingCellL _ = []"

fun referenceCellL :: "bcell option \<Rightarrow> nat option list" where
 "referenceCellL (Some (DataC x)) = [x]"
| "referenceCellL _ = []"

abbreviation projectBlockL where
 "projectBlockL f \<equiv> mealyL (\<lambda>(_::unit) x. ((), f x)) (\<lambda>_. []) ()"

lemma projectBlockL_append [simp]:
 "projectBlockL f (xs@ys) = projectBlockL f xs @ projectBlockL f ys"
 by (induction xs) simp_all

lemma projectBlockL_unary [simp]:
 "projectBlockL siblingCellL (unaryB n) = []"
 "projectBlockL referenceCellL (unaryB n) = []"
 unfolding unaryB_def by (induction n) simp_all

lemma projectBlockL_glyph [simp]:
 "projectBlockL siblingCellL (fieldB GlyphC xs) = []"
 "projectBlockL referenceCellL (fieldB GlyphC xs) = []"
 unfolding fieldB_def by (induction xs) simp_all

lemma projectBlockL_rows [simp]:
 "projectBlockL siblingCellL (rows_code rows) = []"
 "projectBlockL referenceCellL (rows_code rows) = []"
 by (induction rows) simp_all

lemma projectBlockL_block [simp]:
 "projectBlockL siblingCellL (fieldB BlockC xs) = xs"
 "projectBlockL referenceCellL (fieldB BlockC xs) = []"
 unfolding fieldB_def by (induction xs) simp_all

lemma projectBlockL_ref [simp]:
 "projectBlockL siblingCellL (fieldB DataC xs) = []"
 "projectBlockL referenceCellL (fieldB DataC xs) = xs"
 unfolding fieldB_def by (induction xs) simp_all

lemma projectBlockL_end:
 "projectBlockL siblingCellL (machine_code (endBlockL s)) = pack_blocks (flushB (fst (snd s)))"
 "projectBlockL referenceCellL (machine_code (endBlockL s)) = encode_refs (fst (snd (snd s)))"
 by (simp_all add: machine_code_def siblings_code_def)

lemma builds_end_projectL:
 "builds (\<lambda>s. blockDomainL t (endBlockL s)) (\<lambda>s. blockInputL t (endBlockL s))
         (\<lambda>s. listL g (projectBlockL f (machine_code (endBlockL s))))"
proof -
 have scan: "builds (blockDomainL t) (blockInputL t)
                  (\<lambda>b. listL g (projectBlockL f (machine_code b)))"
   by (rule builds_block_passL) simp
 show ?thesis by (rule builds_cong[OF scan, where f=endBlockL]) simp_all
qed

theorem builds_siblingsL:
 "builds (\<lambda>s. blockDomainL t (endBlockL s)) (\<lambda>s. blockInputL t (endBlockL s))
         (\<lambda>s. listL (symbolL (block_cells t)) (pack_blocks (flushB (fst (snd s)))))"
 using builds_end_projectL[where t=t and f=siblingCellL and g="symbolL (block_cells t)"]
 by (simp only: projectBlockL_end)

theorem builds_refsL:
 "builds (\<lambda>s. blockDomainL t (endBlockL s)) (\<lambda>s. blockInputL t (endBlockL s))
         (\<lambda>s. listL (symbolL (ref_alphabet t)) (encode_refs (fst (snd (snd s)))))"
 using builds_end_projectL[where t=t and f=referenceCellL and g="symbolL (ref_alphabet t)"]
 by (simp only: projectBlockL_end)

end
