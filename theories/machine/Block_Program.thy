theory Block_Program
imports LBATG.Tree_Programs Document_Program
begin

text \<open>Implement the boundary between block traversal and inline scanning. The
  decomposition isolates the active block transition and the visible scanner update.\<close>

section \<open>Block boundaries in the packed event stream\<close>

text \<open>The arity counts the fields that remain to be read after a
constructor. A list cell has two fields, the element and the tail.
Each glyph continues its current text field.\<close>

text \<open>Assign each structural tag the number of child fields needed to find a block
  boundary.\<close>
fun blockArityL :: "tagB + nat option \<Rightarrow> nat" where
 "blockArityL (Inr None) = 0"
| "blockArityL (Inr (Some c)) = 1"
| "blockArityL (Inl ParaT) = 1"
| "blockArityL (Inl (HeadT n)) = 1"
| "blockArityL (Inl RuleT) = 0"
| "blockArityL (Inl CodeT) = 2"
| "blockArityL (Inl RawT) = 1"
| "blockArityL (Inl QuoteT) = 1"
| "blockArityL (Inl (ListT n b)) = 1"
| "blockArityL (Inl MoreT) = 2"
| "blockArityL (Inl EndT) = 0"
| "blockArityL (Inl (LetterT c)) = 1"

text \<open>Combine the outstanding arities of consecutive fields when recognizing block
  boundaries. Used in fieldL_binary.\<close>
lemma fieldL_concat_counts:
 assumes "fieldL a n xs" "fieldL a m ys"
 shows "fieldL a (n + m) (xs @ ys)"
 using assms(1)
proof (induction rule: fieldL.induct)
 case (last h x)
 have "fieldL a (h+m+a x) ys" using last assms(2) by simp
 then show ?case by (simp add: fieldL.more)
next
 case (more h x xs)
 have "fieldL a (h+m+a x) (xs@ys)" using more.IH by (simp add: add_ac)
 then show ?case by (simp add: fieldL.more)
qed

text \<open>Distribute event packing over concatenation to expose one field at a time. Used in
  fieldL_chunks.\<close>
lemma pack_events_appendL:
 "pack_events (es @ fs) = pack_events es @ pack_events fs"
 by (induction es rule: pack_events.induct) simp_all

text \<open>Read a tag with one child by passing its outstanding position to that child. Used
  in fieldL_ops.\<close>
lemma fieldL_unary:
 "a x = 1 \<Longrightarrow> fieldL a 1 xs \<Longrightarrow> fieldL a 1 (x#xs)"
 unfolding One_nat_def by (rule fieldL.more) simp

text \<open>Read a tag with two children as two consecutive subfields. Used in fieldL_ops.\<close>
lemma fieldL_binary:
 assumes "a x = 2" "fieldL a 1 xs" "fieldL a 1 ys"
 shows "fieldL a 1 (x#xs@ys)"
 unfolding One_nat_def apply (rule fieldL.more)
 using fieldL_concat_counts[OF assms(2,3)] assms(1) by simp

text \<open>Close a field immediately at a leaf tag. Used in fieldL_ops.\<close>
lemma fieldL_leaf:
 "a x = 0 \<Longrightarrow> fieldL a 1 [x]"
 unfolding One_nat_def by (rule fieldL.last) simp

text \<open>Collect the leaf, unary and binary field rules so a decoder proof can select the
  case matching the next tag.\<close>
lemmas fieldL_ops = fieldL_leaf[unfolded One_nat_def] fieldL_unary[unfolded One_nat_def] fieldL_binary[unfolded One_nat_def]

text \<open>Recognize a complete text field by its terminating symbol. Used in fieldL_block.\<close>
lemma fieldL_text:
 "fieldL blockArityL 1 (pack_events (textB xs))"
 unfolding textB_def by (induction xs) (simp_all add: fieldL_ops)

text \<open>Treat a text payload and its terminating boundary as one complete field when
  reversing packed blocks. Used in fieldL_block.\<close>
lemma fieldL_payload:
 "fieldL blockArityL 1 (pack_events [Inr xs])" by (induction xs) (simp_all add: fieldL_ops)

text \<open>Count the fields in a sequence of framed chunks. Used in fieldL_block.\<close>
lemma fieldL_chunks:
 assumes "\<And>x. x\<in>set xs \<Longrightarrow> fieldL blockArityL 1 (pack_events (f x))"
 shows "fieldL blockArityL 1 (pack_events (chunks (map f xs)))"
 using assms
proof (induction xs)
 case Nil
 then show ?case by (simp add: fieldL_ops)
next
 case (Cons x xs)
 have head: "fieldL blockArityL 1 (pack_events (f x))" by (rule Cons.prems) simp
 have tail: "fieldL blockArityL 1 (pack_events (chunks (map f xs)))"
   by (rule Cons.IH, rule Cons.prems) simp
 show ?case using head tail by (simp add: pack_events_appendL fieldL_ops)
qed

text \<open>Treat an entire packed block as one field for reversal. Used in
  builds_pack_rev_via_fieldsL.\<close>
theorem fieldL_block: "fieldL blockArityL 1 (pack_events (events b))"
proof (induction b)
 case (Paragraph x)
 show ?case by (simp only: events.simps pack_events.simps(2))
               (rule fieldL_unary[OF _ fieldL_payload], simp)
next
 case (Header k x)
 show ?case by (simp only: events.simps pack_events.simps(2))
               (rule fieldL_unary[OF _ fieldL_payload], simp)
next
 case Thematic
 then show ?case by (simp add: fieldL_ops)
next
 case (CodeBlock x y)
 show ?case by (simp add: pack_events_appendL fieldL_ops fieldL_text[unfolded One_nat_def])
next
 case (RawBlock x)
 show ?case by (simp add: fieldL_ops fieldL_text[unfolded One_nat_def])
next
 case (Quote bs)
 have h: "fieldL blockArityL 1 (pack_events (chunks (map events bs)))"
   by (rule fieldL_chunks, rule Quote.IH) assumption
 show ?case using h by (simp add: fieldL_ops)
next
 case (Listing k b bss)
 have h: "fieldL blockArityL 1 (pack_events (chunks (map chunks (map (map events) bss))))"
   unfolding map_map comp_def
   by (rule fieldL_chunks, rule fieldL_chunks, rule Listing.IH) assumption+
 show ?case using h by (simp add: fieldL_ops)
qed

subsection \<open>Reversing siblings as whole blocks\<close>

text \<open>The outer list has one MoreT before each block, and a single
EndT after the last one. Remove this final token by reversing the
word, projecting its tail and reversing again. The count for each
block begins at one immediately after its outer MoreT.\<close>

text \<open>Remove a known final element of an encoded list to strip a framing marker. Used in
  builds_pack_rev_via_fieldsL.\<close>
lemma builds_strip_lastL:
 assumes code: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. listL e (f s @ [v]))"
 shows "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. listL e (f s))"
proof -
 have head: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. PairL (e v) (listL e (rev (f s))))"
   using builds_rev[OF code] by simp
 show ?thesis using builds_rev[OF builds_right[OF head]] by simp
qed

text \<open>Prefix successive fields with a continuation tag before processing a block
  sequence.\<close>
abbreviation blockChainL :: "(tagB + nat option) list list \<Rightarrow> (tagB + nat option) list" where
 "blockChainL fs \<equiv> concat (map (\<lambda>f. [Inl MoreT] @ f) fs)"

text \<open>Pack each sibling separately so whole blocks can be reordered without reversing
  their contents.\<close>
abbreviation blockFieldsL where
 "blockFieldsL bs \<equiv> map (\<lambda>b. pack_events (events b)) bs"

text \<open>Express a packed forest as a chain of independently encoded siblings. Used in
  builds_pack_rev_via_fieldsL.\<close>
lemma pack_blocks_chainL:
 "pack_blocks bs = blockChainL (blockFieldsL bs) @ [Inl EndT]"
 unfolding pack_blocks_def streamB_def
 by (induction bs) (simp_all add: pack_events_appendL)

text \<open>Reduce reversal of packed siblings to reversing their arity-delimited fields. Used
  in builds_pack_revL.\<close>
lemma builds_pack_rev_via_fieldsL:
 assumes reverse:
   "(\<lambda>fs. set (blockChainL fs) \<subseteq> block_cells t \<and>
              (\<forall>f\<in>set fs. fieldL blockArityL 1 f)) \<turnstile>\<^sub>L
      (\<lambda>fs. listL (symbolL (block_cells t)) (blockChainL fs)) \<longmapsto>
      (\<lambda>fs. listL (symbolL (block_cells t)) (blockChainL (rev fs)))"
 shows "(\<lambda>bs. set (pack_blocks bs) \<subseteq> block_cells t) \<turnstile>\<^sub>L
          (\<lambda>bs. listL (symbolL (block_cells t)) (pack_blocks bs)) \<longmapsto>
          (\<lambda>bs. listL (symbolL (block_cells t)) (pack_blocks (rev bs)))"
proof -
 let ?P = "\<lambda>bs. set (pack_blocks bs) \<subseteq> block_cells t"
 let ?D = "listL (symbolL (block_cells t))"
 let ?A = "\<lambda>bs. ?D (pack_blocks bs)"
 have strip: "?P \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>bs. ?D (blockChainL (blockFieldsL bs)))"
   apply (rule builds_strip_lastL[where v="Inl EndT"])
   unfolding pack_blocks_chainL by (rule builds_id)
 have flip: "?P \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>bs. ?D (blockChainL (rev (blockFieldsL bs))))"
   apply (rule builds_seq[where f="\<lambda>bs. blockFieldsL bs" and B="\<lambda>fs. ?D (blockChainL fs)",
                          OF strip reverse])
   by (auto simp: pack_blocks_chainL fieldL_block[unfolded One_nat_def])
 have close: "?P \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>bs. ?D (blockChainL (rev (blockFieldsL bs)) @ [Inl EndT]))"
   by (rule builds_append[OF flip builds_const])
 show ?thesis using close by (simp add: pack_blocks_chainL rev_map)
qed

text \<open>Restore document order from the reversed block accumulator with a bounded program.
  Used in builds_handover.\<close>
theorem builds_pack_revL:
 "(\<lambda>bs. set (pack_blocks bs) \<subseteq> block_cells t) \<turnstile>\<^sub>L
    (\<lambda>bs. listL (symbolL (block_cells t)) (pack_blocks bs)) \<longmapsto>
    (\<lambda>bs. listL (symbolL (block_cells t)) (pack_blocks (rev bs)))"
 by (rule builds_pack_rev_via_fieldsL,
     rule builds_reverse_fieldsL[OF pack_finite inj_symbolL[OF pack_finite]]) simp

section \<open>Definition fields in source order\<close>

text \<open>Group the three fields of one reference for entrywise reversal.\<close>
definition refEntryL where
 "refEntryL d = ref_field (fst d) @ ref_field (fst (snd d)) @ ref_field (snd (snd d))"

text \<open>Count the pending fields while passing over an encoded binding.\<close>
definition refArityL :: "nat option \<Rightarrow> nat" where
 "refArityL x = (if x=None then 0 else 1)"

text \<open>Identify the packed word belonging to a single reference entry. Used in
  builds_rev_refs_via_fieldsL.\<close>
lemma refEntry_wordL: "encode_refs ds = concat (map refEntryL ds)"
 by (induction ds rule: encode_refs.induct) (simp_all add: refEntryL_def)

text \<open>Continue a field past a present character. Used in field_noneL.\<close>
lemma field_someL:
 "fieldL refArityL (Suc n) xs \<Longrightarrow> fieldL refArityL (Suc n) (map Some ys @ xs)"
proof (induction ys)
 case Nil then show ?case by simp
next
 case (Cons y ys)
 show ?case
  unfolding list.map append_Cons by (rule fieldL.more) (simp add: refArityL_def[of "Some y"] Cons.IH[OF Cons.prems])
qed

text \<open>Use the absent character to terminate a reference field. Used in refEntry_complete.\<close>
lemma field_noneL:
 "fieldL refArityL n xs \<Longrightarrow> fieldL refArityL (Suc n) (ref_field ys @ xs)"
 unfolding ref_field_def append_assoc
 by (rule field_someL) (simp only: append_Cons append_Nil, rule fieldL.more, simp add: refArityL_def[of None])

text \<open>Combine three consecutive fields into a reference record. Used in
  refEntry_complete.\<close>
lemma showthreeL: "(3::nat) = Suc (Suc (Suc 0))" by simp

text \<open>Verify that a complete reference binding occupies exactly one reversal unit. Used
  in builds_rev_refs_via_fieldsL.\<close>
lemma refEntry_complete:
 "fieldL refArityL 3 (refEntryL d)"
 unfolding refEntryL_def
 apply (subst showthreeL)
 by (rule field_noneL, rule field_noneL, unfold ref_field_def,
     rule field_someL, rule fieldL.last) (simp add: refArityL_def)

text \<open>Apply field reversal to whole three-part reference entries. Used in
  builds_rev_refsL.\<close>
lemma builds_rev_refs_via_fieldsL:
 assumes reverse: "(\<lambda>fs. set (concat fs) \<subseteq> ref_alphabet t \<and>
                            (\<forall>f\<in>set fs. fieldL refArityL 3 f)) \<turnstile>\<^sub>L
       (\<lambda>fs. listL (symbolL (ref_alphabet t)) (concat fs)) \<longmapsto>
       (\<lambda>fs. listL (symbolL (ref_alphabet t)) (concat (rev fs)))"
 shows "(tape_valid t) \<turnstile>\<^sub>L
           (\<lambda>ds. listL (symbolL (ref_alphabet t)) (encode_refs ds)) \<longmapsto>
           (\<lambda>ds. listL (symbolL (ref_alphabet t)) (encode_refs (rev ds)))"
 by (rule builds_cong[OF reverse, where f="map refEntryL"])
    (auto simp: refEntry_wordL refEntry_complete rev_map)

text \<open>Preserve the reference alphabet while reversing whole entries. Used in
  builds_handover_via_rev.\<close>
lemma ref_reverse_validL:
 "tape_valid t ds \<Longrightarrow> tape_valid t (rev ds)" by (simp add: refEntry_wordL rev_map)

text \<open>Reverse the binding order without reversing any label, URL or title. Used in
  builds_handover.\<close>
theorem builds_rev_refsL:
 "(tape_valid t) \<turnstile>\<^sub>L
      (\<lambda>ds. listL (symbolL (ref_alphabet t)) (encode_refs ds)) \<longmapsto>
      (\<lambda>ds. listL (symbolL (ref_alphabet t)) (encode_refs (rev ds)))"
proof (rule builds_rev_refs_via_fieldsL)
 show "(\<lambda>fs. set (concat fs) \<subseteq> ref_alphabet t \<and> (\<forall>f\<in>set fs. fieldL refArityL 3 f)) \<turnstile>\<^sub>L
       (\<lambda>fs. listL (symbolL (ref_alphabet t)) (concat fs)) \<longmapsto>
       (\<lambda>fs. listL (symbolL (ref_alphabet t)) (concat (rev fs)))"
   using builds_reverse_prefixed_fieldsL[where pre="[]" and a=refArityL and n=3,
     OF finite_ref_alphabet[of t] inj_symbolL[OF finite_ref_alphabet[of t]]]
   by (simp add: map_idI)
qed

section \<open>Recognizing a completed block traversal\<close>

text \<open>Obtain admissible machine cells from the domain of block execution. Used in
  builds_block_passL.\<close>
lemma block_input_validL:
 "blockDomainL t b \<Longrightarrow> set (machine_code b) \<subseteq> machine_alphabet t"
 unfolding blockDomainL_def using reachableL_valid by fastforce

text \<open>Lift a finite-state pass over stored block cells to the tree-program interface.
  Used in builds_block_guardL.\<close>
lemma builds_block_passL:
 fixes d :: "'q \<Rightarrow> bcell option \<Rightarrow> 'q \<times> 'a list" and q :: 'q
 assumes fin: "finite (UNIV::'q set)"
 shows "(blockDomainL t) \<turnstile>\<^sub>L (blockInputL t) \<longmapsto>
    (\<lambda>b. listL g (mealyL d h q (machine_code b)))"
 by (rule builds_cong[OF builds_mealy[OF machine_alphabet_finite
      inj_symbolL[OF machine_alphabet_finite] fin, where d=d and g=g and h=h and q=q],
      where f=machine_code]) (simp_all add: block_input_validL)

text \<open>An invocation always takes another step. A return takes a step
exactly when the call stack has a slot, including a spent one.
The first witnessing symbol emits a unit and disables further output.\<close>

text \<open>Detect a control cell that distinguishes ongoing traversal from a completed state.\<close>
fun activeCellL :: "bcell option \<Rightarrow> bool" where
 "activeCellL (Some (ModeC (Some e))) = True"
| "activeCellL (Some (RetC r)) = True"
| "activeCellL _ = False"

text \<open>Remember whether an active cell has been encountered in a left-to-right scan.\<close>
definition activeStepL :: "bool \<Rightarrow> bcell option \<Rightarrow> bool \<times> unit list" where
 "activeStepL seen x =
   (seen \<or> activeCellL x, if \<not>seen \<and> activeCellL x then [()] else [])"

text \<open>Test the full block word to select another step or the handover.\<close>
definition activeWordL where
 "activeWordL w = (\<exists>x\<in>set w. activeCellL x)"

text \<open>Track whether any active marker occurs in a block word and emit a single unit at
  its first occurrence. Used in builds_block_guardL.\<close>
lemma active_scanL:
 "mealyL activeStepL (\<lambda>_. []) seen w = (if \<not>seen \<and> activeWordL w then [()] else [])"
 unfolding activeWordL_def
 by (induction w arbitrary: seen) (auto simp: activeStepL_def split: if_splits)

text \<open>Reduce the active test to tests on the constituent fields. The simplifier applies
  this rule automatically.\<close>
lemma active_word_simps [simp]:
 "\<not> activeWordL []"
 "activeWordL (x#w) = (activeCellL x \<or> activeWordL w)"
 "activeWordL (v@w) = (activeWordL v \<or> activeWordL w)" by (auto simp: activeWordL_def)

text \<open>Check the active flag across framed fields. The simplifier applies this rule
  automatically.\<close>
lemma active_fieldsL [simp]:
 "\<not> activeWordL (unaryB n)"
 "\<not> activeWordL (fieldB GlyphC xs)"
 "\<not> activeWordL (fieldB DataC ds)"
 "\<not> activeWordL (fieldB BlockC bs)"
 by (auto simp: activeWordL_def unaryB_def fieldB_def in_set_replicate)

text \<open>Distinguish saved source rows from active control markers. The simplifier applies
  this rule automatically.\<close>
lemma active_rowsL [simp]: "\<not> activeWordL (rows_code rows)" by (induction rows) simp_all

text \<open>Locate the active information relative to the stored cursor. The simplifier applies
  this rule automatically.\<close>
lemma active_cursorL [simp]: "\<not> activeWordL (cursor_code c)"
 by (cases c) (simp add: siblings_code_def)

text \<open>Account for suspended calls when testing the block word. The simplifier applies
  this rule automatically.\<close>
lemma active_slotsL [simp]: "activeWordL (slots_code ks) = (ks \<noteq> [])"
 by (cases ks rule: slots_code.cases) simp_all

text \<open>Relate the encoded activity test to the existence of a block successor. Used in
  builds_block_guardL.\<close>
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

text \<open>Compute whether another block transition is available by inspecting the saved
  control fields. Used in builds_blockTick.\<close>
theorem builds_block_guardL:
 "(blockDomainL t) \<turnstile>\<^sub>L (blockInputL t) \<longmapsto>
        (\<lambda>b. if block_step t b = None then NilL else doneL NilL)"
 by (rule builds_replace[OF builds_block_passL[where d=activeStepL and h="\<lambda>_. []"
     and q=False and g="\<lambda>_. NilL"]])
    (simp_all add: active_scanL active_machineL[where t=t])

section \<open>The two words returned by the outermost block traversal\<close>

text \<open>Represent the outer return whose completed fields are ready for projection.\<close>
abbreviation endBlockL where
 "endBlockL s \<equiv> YieldB (fst s)
     (Cursor (fst (snd s)) (fst (snd (snd s))) (snd (snd (snd s)))) []"

text \<open>Recover the validity conditions of the completed outer return. Used in
  builds_handover_via_rev.\<close>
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

text \<open>Keep only block event cells when extracting the pending forest.\<close>
fun siblingCellL :: "bcell option \<Rightarrow> eventCellL list" where
 "siblingCellL (Some (BlockC x)) = [x]"
| "siblingCellL _ = []"

text \<open>Keep only definition cells when extracting the reference tape.\<close>
fun referenceCellL :: "bcell option \<Rightarrow> nat option list" where
 "referenceCellL (Some (DataC x)) = [x]"
| "referenceCellL _ = []"

text \<open>Run a stateless projection over a saved block word to select one output stream.\<close>
abbreviation projectBlockL where
 "projectBlockL f \<equiv> mealyL (\<lambda>(_::unit) x. ((), f x)) (\<lambda>_. []) ()"

text \<open>Distribute a projection over successive parts of a saved word. The simplifier
  applies this rule automatically.\<close>
lemma projectBlockL_append [simp]:
 "projectBlockL f (xs@ys) = projectBlockL f xs @ projectBlockL f ys" by (induction xs) simp_all

text \<open>Identify the projection of a unary counter. The simplifier applies this rule
  automatically.\<close>
lemma projectBlockL_unary [simp]:
 "projectBlockL siblingCellL (unaryB n) = []"
 "projectBlockL referenceCellL (unaryB n) = []"
 unfolding unaryB_def by (induction n) simp_all

text \<open>Identify the projection of a stored source character. The simplifier applies this
  rule automatically.\<close>
lemma projectBlockL_glyph [simp]:
 "projectBlockL siblingCellL (fieldB GlyphC xs) = []"
 "projectBlockL referenceCellL (fieldB GlyphC xs) = []"
 unfolding fieldB_def by (induction xs) simp_all

text \<open>Account for unread source rows under the output projections. The simplifier applies
  this rule automatically.\<close>
lemma projectBlockL_rows [simp]:
 "projectBlockL siblingCellL (rows_code rows) = []"
 "projectBlockL referenceCellL (rows_code rows) = []" by (induction rows) simp_all

text \<open>Select the packed block component from a completed traversal. The simplifier
  applies this rule automatically.\<close>
lemma projectBlockL_block [simp]:
 "projectBlockL siblingCellL (fieldB BlockC xs) = xs"
 "projectBlockL referenceCellL (fieldB BlockC xs) = []"
 unfolding fieldB_def by (induction xs) simp_all

text \<open>Select the packed reference component from the same traversal. The simplifier
  applies this rule automatically.\<close>
lemma projectBlockL_ref [simp]:
 "projectBlockL siblingCellL (fieldB DataC xs) = []"
 "projectBlockL referenceCellL (fieldB DataC xs) = xs"
 unfolding fieldB_def by (induction xs) simp_all

text \<open>Identify both output projections at the outermost return. Used in builds_siblingsL.\<close>
lemma projectBlockL_end:
 "projectBlockL siblingCellL (machine_code (endBlockL s)) = pack_blocks (flushB (fst (snd s)))"
 "projectBlockL referenceCellL (machine_code (endBlockL s)) = encode_refs (fst (snd (snd s)))"
 by (simp_all add: machine_code_def siblings_code_def)

text \<open>Project the chosen data from a completed block store. Used in builds_siblingsL.\<close>
lemma builds_end_projectL:
 "(\<lambda>s. blockDomainL t (endBlockL s)) \<turnstile>\<^sub>L (\<lambda>s. blockInputL t (endBlockL s)) \<longmapsto>
         (\<lambda>s. listL g (projectBlockL f (machine_code (endBlockL s))))"
proof -
 have scan: "(blockDomainL t) \<turnstile>\<^sub>L (blockInputL t) \<longmapsto>
                  (\<lambda>b. listL g (projectBlockL f (machine_code b)))"
   by (rule builds_block_passL) simp
 show ?thesis by (rule builds_cong[OF scan, where f=endBlockL]) simp_all
qed

text \<open>Extract the sibling stream needed by the event traversal. Used in
  builds_handover_via_rev.\<close>
theorem builds_siblingsL:
 "(\<lambda>s. blockDomainL t (endBlockL s)) \<turnstile>\<^sub>L (\<lambda>s. blockInputL t (endBlockL s)) \<longmapsto>
         (\<lambda>s. listL (symbolL (block_cells t)) (pack_blocks (flushB (fst (snd s)))))"
 using builds_end_projectL[where t=t and f=siblingCellL and g="symbolL (block_cells t)"]
 by (simp only: projectBlockL_end)

text \<open>Extract the reference stream needed for inline recognition. Used in
  builds_handover_via_rev.\<close>
theorem builds_refsL:
 "(\<lambda>s. blockDomainL t (endBlockL s)) \<turnstile>\<^sub>L (\<lambda>s. blockInputL t (endBlockL s)) \<longmapsto>
         (\<lambda>s. listL (symbolL (ref_alphabet t)) (encode_refs (fst (snd (snd s)))))"
 using builds_end_projectL[where t=t and f=referenceCellL and g="symbolL (ref_alphabet t)"]
 by (simp only: projectBlockL_end)

section \<open>Changing from block construction to inline traversal\<close>

text \<open>Restrict the local implementation obligation to reachable states with a successor.\<close>
definition activeBlockL where
 "activeBlockL t b \<equiv> blockDomainL t b \<and> block_step t b \<noteq> None"

text \<open>Specify the code that the block step must produce for the next driver iteration.\<close>
abbreviation activeResultL where
 "activeResultL t b \<equiv> blockInputL t (the (block_step t b))"

text \<open>Use the two reversal programs to put the completed streams in source order. Used in
  builds_handover.\<close>
lemma builds_handover_via_rev:
 assumes refs: "(tape_valid t) \<turnstile>\<^sub>L
           (\<lambda>ds. sourceL (ref_alphabet t) (encode_refs ds)) \<longmapsto>
           (\<lambda>ds. sourceL (ref_alphabet t) (encode_refs (rev ds)))"
     and sibs: "(\<lambda>bs. set (pack_blocks bs) \<subseteq> block_cells t) \<turnstile>\<^sub>L
          (\<lambda>bs. sourceL (block_cells t) (pack_blocks bs)) \<longmapsto>
          (\<lambda>bs. sourceL (block_cells t) (pack_blocks (rev bs)))"
 shows "(\<lambda>s. blockDomainL t (endBlockL s)) \<turnstile>\<^sub>L (\<lambda>s. blockInputL t (endBlockL s)) \<longmapsto>
      (\<lambda>s. blockTickL t (endBlockL s))"
proof -
 let ?A = "\<lambda>s. blockInputL t (endBlockL s)"
 let ?P = "\<lambda>s. blockDomainL t (endBlockL s)"
 let ?ds = "\<lambda>s. rev (fst (snd (snd s)))"
 let ?bs = "\<lambda>s. rev (flushB (fst (snd s)))"
 have ds: "?P \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>s. sourceL (ref_alphabet t) (encode_refs (?ds s)))"
   by (rule builds_seq[where f="\<lambda>s. fst (snd (snd s))", OF builds_refsL refs])
      (rule conjunct2[OF end_validL], assumption)
 have bs: "?P \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>s. sourceL (block_cells t) (pack_blocks (?bs s)))"
   by (rule builds_seq[where f="\<lambda>s. flushB (fst (snd s))", OF builds_siblingsL sibs])
      (rule conjunct1[OF end_validL], assumption)
 have conv: "(\<lambda>x. x \<in> ref_alphabet t) \<turnstile>\<^sub>L (symbolL (ref_alphabet t)) \<longmapsto>
        (\<lambda>x. symbolL (output_cells t) (Inl x))"
   by (rule builds_finite[OF finite_ref_alphabet inj_symbolL[OF finite_ref_alphabet]])
 have emit: "?P \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>s. outL t (map Inl (encode_refs (?ds s))))"
   by (rule builds_map[where h=Inl and f="symbolL (output_cells t)", OF ds conv])
      (meson ref_reverse_validL end_validL subsetD)
 have out: "?P \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>s. outL t (writeRefs (?ds s)))"
   unfolding writeRefs_def by (rule builds_append[OF emit builds_const])
 have res: "?P \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>s. PairL (outL t (writeRefs (?ds s)))
          (storeL t (EventStore (encode_refs (?ds s)) (pack_blocks (?bs s)))))"
   unfolding storeL.simps by (rule builds_fork[OF out builds_fork[OF builds_const builds_fork[OF ds bs]]])
 show ?thesis by (rule builds_replace[OF res]) (simp add: blockTickL_def pack_blocks_def)
qed

text \<open>Branch between an active block update and handover to traversal. Used in
  grammar_program_if_ticks.\<close>
lemma builds_blockTick:
 assumes active: "(activeBlockL t) \<turnstile>\<^sub>L (blockInputL t) \<longmapsto> (activeResultL t)"
     and endp: "(\<lambda>s. blockDomainL t (endBlockL s)) \<turnstile>\<^sub>L (\<lambda>s. blockInputL t (endBlockL s)) \<longmapsto>
        (\<lambda>s. blockTickL t (endBlockL s))"
 shows "(blockDomainL t) \<turnstile>\<^sub>L (blockInputL t) \<longmapsto> (blockTickL t)"
proof (rule builds_test[OF builds_block_guardL])
 let ?P = "\<lambda>b. blockDomainL t b \<and> (if block_step t b = None then NilL else doneL NilL) \<noteq> NilL"
 have run: "?P \<turnstile>\<^sub>L (blockInputL t) \<longmapsto> (activeResultL t)"
   by (rule builds_weaken[OF active]) (auto simp: activeBlockL_def split: if_splits)
 show "?P \<turnstile>\<^sub>L (blockInputL t) \<longmapsto> (blockTickL t)"
   by (rule builds_replace[OF builds_fork[OF builds_nil builds_fork[OF builds_nil run]]])
      (auto simp: blockTickL_def split: option.splits)
next
 let ?Q = "\<lambda>b. blockDomainL t b \<and> (if block_step t b = None then NilL else doneL NilL) = NilL"
 let ?fields = "\<lambda>b. (active_fuel b, case currentB b of Cursor s ds rows \<Rightarrow> (s,ds,rows))"
 have eq: "endBlockL (?fields b) = b" if h: "?Q b" for b
 proof -
  have "block_step t b = None" using h by (auto split: if_splits)
  then show ?thesis
  proof (cases b)
   case (InvokeB n fl e c ks)
   then show ?thesis using \<open>block_step t b = None\<close> by (cases n) (auto split: decisionB.splits)
  next
   case (YieldB n c ks)
   then show ?thesis using \<open>block_step t b = None\<close> by (cases ks rule: slots_code.cases; cases c) auto
  qed
 qed
 show "?Q \<turnstile>\<^sub>L (blockInputL t) \<longmapsto> (blockTickL t)"
   apply (rule builds_cong[OF endp, where f="?fields"])
   subgoal for u by (subst eq[of u], assumption, erule conjunct1)
   subgoal for u by (rule arg_cong, rule sym, rule eq, assumption)
   subgoal for u by (rule arg_cong, rule sym, rule eq, assumption)
   done
qed

section \<open>Separating the scanner's active prefix from the older openers\<close>

text \<open>Hide older bracket records that cannot affect the current inline decision.\<close>
definition truncateL where
 "truncateL s =
   Scan (suffixI s) (prior s) (pieces s) (heightI s) (take 2 (brackets s)) (epoch s)"

text \<open>The cursor and two openers are three records. A flag ends each
record. Both projections count flags, independently of the lengths of
the unary fields. Only the front projection copies non-bracket symbols.\<close>

text \<open>Track how many bracket records remain visible, including the current anchor.\<close>
datatype viewCountL = View0 | View1 | View2 | View3

text \<open>Show that locating the scanner boundary requires only finitely many counter states.
  Used in builds_frontWordL.\<close>
lemma viewCountL_finite: "finite (UNIV :: viewCountL set)"
proof -
 have eq: "(UNIV :: viewCountL set) = {View0,View1,View2,View3}"
   by (rule set_eqI, rename_tac x, case_tac x) auto
 show ?thesis by (subst eq) simp
qed

text \<open>Saturate the field counter at zero while traversing a record.\<close>
fun decViewL where
 "decViewL View0 = View0"
| "decViewL View1 = View0"
| "decViewL View2 = View1"
| "decViewL View3 = View2"

text \<open>Interpret a finite view counter as the corresponding number of remaining fields.\<close>
fun numViewL :: "viewCountL \<Rightarrow> nat" where
 "numViewL View0 = 0"
| "numViewL View1 = Suc 0"
| "numViewL View2 = Suc (Suc 0)"
| "numViewL View3 = Suc (Suc (Suc 0))"

text \<open>Move past the indicated fields to locate the untouched scanner suffix.\<close>
fun skipViewL where
 "skipViewL View0 w = w"
| "skipViewL View1 w = skip_record w"
| "skipViewL View2 w = skip_record (skip_record w)"
| "skipViewL View3 w = skip_record (skip_record (skip_record w))"

text \<open>Embed relative bracket records in the scanner alphabet for the view operation.\<close>
abbreviation bracketLettersL :: "bracket_cell list \<Rightarrow> scanner_cell list" where
 "bracketLettersL \<equiv> map (\<lambda>c. Inr (Inl c))"

text \<open>Embed span cells in the scanner alphabet so the front projection can retain them.\<close>
abbreviation spanLettersL :: "span_cell list \<Rightarrow> scanner_cell list" where
 "spanLettersL \<equiv> map (\<lambda>c. Inr (Inr c))"

text \<open>Update the finite field counter and decide which scanner symbols to retain.\<close>
fun viewStepL :: "bool \<Rightarrow> viewCountL \<Rightarrow> scanner_cell \<Rightarrow> viewCountL \<times> scanner_cell list" where
 "viewStepL f q (Inr (Inl c)) =
   ((case c of BracketFlag _ \<Rightarrow> decViewL q | _ \<Rightarrow> q),
     if f = (q \<noteq> View0) then [Inr (Inl c)] else [])"
| "viewStepL f q x = (q,if f then [x] else [])"

text \<open>Select the active or saved portion of the scanner with a finite-state pass.\<close>
abbreviation viewL where "viewL f q \<equiv> mealyL (viewStepL f) (\<lambda>_. []) q"

text \<open>Extract the scanner data needed to make the next inline decision.\<close>
abbreviation frontWordL where "frontWordL \<equiv> viewL True View3"

text \<open>Retain the older opening records for reuse after that decision.\<close>
abbreviation tailWordL where "tailWordL \<equiv> viewL False View3"

text \<open>Pass the span region through the scanner projection. Used in front_chainL.\<close>
lemma viewL_spans:
 "viewL f q (spanLettersL vs) = (if f then spanLettersL vs else [])" by (induction vs) simp_all

text \<open>Advance the view counter across one unary field. Used in viewL_record.\<close>
lemma viewL_unary:
 "viewL f q (bracketLettersL (replicate n AdvanceRaw) @ w) =
   (if f = (q \<noteq> View0) then bracketLettersL (replicate n AdvanceRaw) else []) @ viewL f q w"
 "viewL f q (bracketLettersL (replicate n LowerHeight) @ w) =
   (if f = (q \<noteq> View0) then bracketLettersL (replicate n LowerHeight) else []) @ viewL f q w"
 "viewL f q (bracketLettersL (replicate n LowerEpoch) @ w) =
   (if f = (q \<noteq> View0) then bracketLettersL (replicate n LowerEpoch) else []) @ viewL f q w"
 by (induction n) (simp_all split: if_splits)

text \<open>Locate the boundary of a complete bracket record. Used in front_chainL.\<close>
lemma viewL_record:
 "viewL f q (bracketLettersL (store_chain r h e (Bracket ys k img j # bs)) @ w) =
  (if f = (q \<noteq> View0) then bracketLettersL (store_chain r h e [Bracket ys k img j]) else []) @
  viewL f (decViewL q) (bracketLettersL (store_chain (length ys) k j bs) @ w)"
 by (simp add: viewL_unary split: if_splits del: map_replicate)

text \<open>Select the active part of an encoded chain of openings. Used in frontWordL_scanner.\<close>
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

text \<open>Select the unchanged older part of the chain. Used in tailWordL_scanner.\<close>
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

text \<open>Identify the front projection with the encoding of the truncated scanner. Used in
  next_fieldsL.\<close>
lemma frontWordL_scanner:
 "frontWordL (enc_scanner xs s) = enc_scanner xs (truncateL s)"
 unfolding enc_scanner_def bracket_code_def truncateL_def
 by (simp only: map_append map_map comp_def mealyL.simps viewStepL.simps fst_conv snd_conv
       append_Cons append_Nil front_chainL) (simp add: numeral_2_eq_2)

text \<open>Identify the saved projection with the older records of the scanner. Used in
  next_fieldsL.\<close>
lemma tailWordL_scanner:
 "tailWordL (enc_scanner xs s) = map (\<lambda>c. Inr (Inl c)) (older_code (bracket_code xs s))"
 unfolding enc_scanner_def bracket_code_def older_code_def
 by (simp only: map_append map_map comp_def mealyL.simps viewStepL.simps fst_conv snd_conv
       if_False append_Cons append_Nil tail_chainL skipViewL.simps)

text \<open>Implement the finite-state pass selecting the active scanner prefix. Used in
  builds_scannerTickL.\<close>
theorem builds_frontWordL:
 "(\<lambda>z. set z \<subseteq> scanner_cells t) \<turnstile>\<^sub>L (listL (symbolL (scanner_cells t))) \<longmapsto>
      (\<lambda>z. listL (symbolL (scanner_cells t)) (frontWordL z))"
 by (rule builds_mealy[OF scanner_cells_finite inj_symbolL[OF scanner_cells_finite] viewCountL_finite])

text \<open>Implement the complementary pass that saves the older openers. Used in
  builds_scannerTickL.\<close>
theorem builds_tailWordL:
 "(\<lambda>z. set z \<subseteq> scanner_cells t) \<turnstile>\<^sub>L (listL (symbolL (scanner_cells t))) \<longmapsto>
      (\<lambda>z. listL (symbolL (scanner_cells t)) (tailWordL z))"
 by (rule builds_mealy[OF scanner_cells_finite inj_symbolL[OF scanner_cells_finite] viewCountL_finite])

section \<open>Preserving the older opening brackets across an inline step\<close>

text \<open>The call sees one cursor and at most two opening brackets, together
with the source, reference tape and current pieces. Its two results are
the new cursor and bracket prefix, and the new piece stream. The caller
inserts the untouched older records between these two words.\<close>

text \<open>Specify which truncated scanner inputs arise during actual execution.\<close>
definition frontDomainL where
 "frontDomainL t v \<equiv> (case v of (d,x,s) \<Rightarrow>
    (\<exists>i<length x. let u = scanned t (map fst (unpack_refs d)) x i
       in nextDomainL t (d,x,enc_scanner x u) \<and> s = truncateL u))"

text \<open>Encode the definitions, shared text and visible scanner as program arguments.\<close>
definition frontArgsL where
 "frontArgsL t v = (case v of (d,x,s) \<Rightarrow> scannerArgsL t (d,x,enc_scanner x s))"

text \<open>Collect the preceding character and relative bracket records before the pieces.\<close>
definition frontPrefixL :: "glyphs \<Rightarrow> scanner \<Rightarrow> scanner_cell list" where
 "frontPrefixL x s = Inl (prior s) # map (\<lambda>b. Inr (Inl b)) (bracket_code x s)"

text \<open>Embed the encoded pending stack into the scanner alphabet.\<close>
definition frontPiecesL :: "scanner \<Rightarrow> scanner_cell list" where
 "frontPiecesL s = map (\<lambda>c. Inr (Inr c)) (enc_stack (pieces s))"

text \<open>Use the fixed scanner alphabet to encode a sequence of scanner cells as a tree.\<close>
abbreviation scanCodeL where "scanCodeL t \<equiv> listL (symbolL (scanner_cells t))"

text \<open>Give the required visible scanner update before restoring the saved tail.\<close>
definition frontTickL where
 "frontTickL t v = (case v of (d,x,s) \<Rightarrow>
   let u = advanceI t (map fst (unpack_refs d)) s
   in PairL (scanCodeL t (frontPrefixL x u)) (scanCodeL t (frontPiecesL u)))"

text \<open>Expose the fields changed by a single inline step. Used in splice_scannerL.\<close>
lemma next_fieldsL:
 assumes live: "nextDomainL t (d,x,z)"
 shows "set z \<subseteq> scanner_cells t"
       "frontDomainL t (d,x,front_scan x (unpack_scan z))"
       "frontWordL z = enc_scanner x (front_scan x (unpack_scan z))"
       "tailWordL z = map (\<lambda>b. Inr (Inl b)) (older_code (snd (snd (unpack_scan z))))"
proof -
 obtain e js where r: "reachableL t (ScannerStore d e x (()#js) z)"
   using live by (auto simp: nextDomainL_def)
 show "set z \<subseteq> scanner_cells t" using reachableL_valid[OF r] by simp
 obtain q where c: "canonicalCM t q" and eq: "ScannerStore d e x (()#js) z = saveCM q"
   using reachableL_task[OF r] by blast
 obtain ds es n s where q: "q = Scanning ds es x n s" and d: "d = encode_refs ds"
     and n: "()#js = replicate n ()" and z: "z = enc_scanner x s"
   using eq by (cases q) auto
 obtain i where k: "n + i = length x" and s: "s = scanned t (map fst ds) x i"
   using c unfolding q canonicalCM.simps by blast
 have i: "i < length x" using k arg_cong[OF n, of length] by (simp; arith)
 note inv = scanner_bracket_bound[OF nextInline_suffix less_imp_le[OF i] s]
 have unpack: "unpack_scan z = squash x s"
   unfolding z by (rule unpack_scan_inverse[OF inv(4)])
 have front: "front_scan x (unpack_scan z) = truncateL s"
   unfolding unpack truncateL_def by (rule read_front_scan[OF inv(1)])
 show "frontDomainL t (d,x,front_scan x (unpack_scan z))"
   unfolding frontDomainL_def case_prod_conv front
   by (rule exI[of _ i], rule conjI[OF i]) (use live in \<open>simp add: Let_def d z s\<close>)
 show "frontWordL z = enc_scanner x (front_scan x (unpack_scan z))"
   unfolding front by (simp only: z frontWordL_scanner)
 show "tailWordL z = map (\<lambda>b. Inr (Inl b)) (older_code (snd (snd (unpack_scan z))))"
   unfolding unpack by (simp only: z tailWordL_scanner squash_def fst_conv snd_conv)
qed

text \<open>Reassemble the full scanner word after updating only the active portion. Used in
  builds_scannerTickL.\<close>
lemma splice_scannerL:
 assumes h: "nextDomainL t (d,x,z)"
 defines "u \<equiv> advanceI t (map fst (unpack_refs d)) (front_scan x (unpack_scan z))"
 shows "scannerTickL t (d,x,z) =
    scanCodeL t (frontPrefixL x u @ tailWordL z @ frontPiecesL u)"
 unfolding scannerTickL_def case_prod_conv compact_next_def scan_word_def
           frontPrefixL_def frontPiecesL_def u_def next_fieldsL(4)[OF h]
 by (simp add: Let_def comp_def)

text \<open>Group the reference word, source text and scanner cells for the implementation
  proof.\<close>
type_synonym scanInputL = "nat option list \<times> glyphs \<times> scanner_cell list"

text \<open>Compose projection, visible update and splicing to implement a full scanner step.
  Used in grammar_program_if_ticks.\<close>
theorem builds_scannerTickL:
 assumes local_step: "(frontDomainL t) \<turnstile>\<^sub>L (frontArgsL t) \<longmapsto> (frontTickL t)"
 shows "(nextDomainL t) \<turnstile>\<^sub>L (scannerArgsL t) \<longmapsto> (scannerTickL t)"
proof -
 let ?P = "nextDomainL t"
 let ?A = "scannerArgsL t"
 let ?d = "\<lambda>v::scanInputL. fst v"
 let ?x = "\<lambda>v::scanInputL. fst (snd v)"
 let ?z = "\<lambda>v::scanInputL. snd (snd v)"
 let ?s = "\<lambda>v. front_scan (?x v) (unpack_scan (?z v))"
 let ?call = "\<lambda>v. (?d v, ?x v, ?s v)"
 let ?u = "\<lambda>v. advanceI t (map fst (unpack_refs (?d v))) (?s v)"
 have raw: "?P \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>v. PairL (listL (symbolL (ref_alphabet t)) (?d v))
      (PairL (listL (symbolL (ref_chars t)) (?x v)) (scanCodeL t (?z v))))"
   by (rule scanner_resultL[OF builds_id]) (simp add: scannerArgsL_def split: prod.splits)
 note tape = builds_left[OF raw]
 note source = builds_left[OF builds_right[OF raw]]
 note word = builds_right[OF builds_right[OF raw]]
 have live: "?P v \<Longrightarrow> nextDomainL t (?d v,?x v,?z v)" for v by simp
 have valid: "?P v \<Longrightarrow> set (?z v) \<subseteq> scanner_cells t" for v
   by (rule next_fieldsL(1)[OF live])
 have project: "?P \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>v. scanCodeL t (frontWordL (?z v)))"
   by (rule builds_seq[where f="?z", OF word builds_frontWordL valid])
 have older: "?P \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>v. scanCodeL t (tailWordL (?z v)))"
   by (rule builds_seq[where f="?z", OF word builds_tailWordL valid])
 have args: "?P \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>v. frontArgsL t (?call v))"
   by (rule scanner_resultL[OF builds_fork[OF tape builds_fork[OF source project]]])
      (simp add: frontArgsL_def scannerArgsL_def next_fieldsL(3)[OF live])
 have tick: "?P \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>v. frontTickL t (?call v))"
   by (rule builds_seq[where f="?call", OF args local_step next_fieldsL(2)[OF live]])
 have parts: "?P \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>v. PairL (scanCodeL t (frontPrefixL (?x v) (?u v)))
                                    (scanCodeL t (frontPiecesL (?u v))))"
   using tick by (simp add: frontTickL_def Let_def)
 note splice = builds_append[OF builds_left[OF parts] builds_append[OF older builds_right[OF parts]]]
 show ?thesis
 proof (rule scanner_resultL[OF splice])
   fix v assume h: "?P v"
   show "scannerTickL t v = scanCodeL t
     (frontPrefixL (?x v) (?u v) @ tailWordL (?z v) @ frontPiecesL (?u v))"
     using splice_scannerL[OF live[OF h]] by simp
 qed
qed

end
