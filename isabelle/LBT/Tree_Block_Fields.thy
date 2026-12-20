theory Tree_Block_Fields
imports Tree_Arity Tree_Store
begin

section \<open>Block boundaries in the packed event stream\<close>

text \<open>The arity counts the fields that remain to be read after a
constructor. A list cell has two fields, the element and the tail.
Each glyph continues its current text field.\<close>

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

lemma pack_events_appendL:
 "pack_events (es @ fs) = pack_events es @ pack_events fs"
 by (induction es rule: pack_events.induct) simp_all

lemma fieldL_unary:
 "a x = 1 \<Longrightarrow> fieldL a 1 xs \<Longrightarrow> fieldL a 1 (x#xs)"
 unfolding One_nat_def by (rule fieldL.more) simp

lemma fieldL_binary:
 assumes "a x = 2" "fieldL a 1 xs" "fieldL a 1 ys"
 shows "fieldL a 1 (x#xs@ys)"
 unfolding One_nat_def apply (rule fieldL.more)
 using fieldL_concat_counts[OF assms(2,3)] assms(1) by simp

lemma fieldL_leaf:
 "a x = 0 \<Longrightarrow> fieldL a 1 [x]"
 unfolding One_nat_def by (rule fieldL.last) simp

lemmas fieldL_ops = fieldL_leaf[unfolded One_nat_def] fieldL_unary[unfolded One_nat_def] fieldL_binary[unfolded One_nat_def]

lemma fieldL_text:
 "fieldL blockArityL 1 (pack_events (textB xs))"
 unfolding textB_def by (induction xs) (simp_all add: fieldL_ops)

lemma fieldL_payload:
 "fieldL blockArityL 1 (pack_events [Inr xs])"
 by (induction xs) (simp_all add: fieldL_ops)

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

theorem fieldL_blocks: "fieldL blockArityL 1 (pack_blocks bs)"
 unfolding pack_blocks_def streamB_def by (rule fieldL_chunks, rule fieldL_block)

subsection \<open>Reversing siblings as whole blocks\<close>

text \<open>The outer list has one MoreT before each block, and a single
EndT after the last one. Remove this final token by reversing the
word, projecting its tail and reversing again. The count for each
block begins at one immediately after its outer MoreT.\<close>

lemma builds_strip_lastL:
 assumes code: "builds P A (\<lambda>s. listL e (f s @ [v]))"
 shows "builds P A (\<lambda>s. listL e (f s))"
proof -
 have head: "builds P A (\<lambda>s. PairL (e v) (listL e (rev (f s))))"
   using builds_rev[OF code] by simp
 show ?thesis using builds_rev[OF builds_right[OF head]] by simp
qed

abbreviation blockChainL :: "(tagB + nat option) list list \<Rightarrow> (tagB + nat option) list" where
 "blockChainL fs \<equiv> concat (map (\<lambda>f. [Inl MoreT] @ f) fs)"

abbreviation blockFieldsL where
 "blockFieldsL bs \<equiv> map (\<lambda>b. pack_events (events b)) bs"

lemma pack_blocks_chainL:
 "pack_blocks bs = blockChainL (blockFieldsL bs) @ [Inl EndT]"
 unfolding pack_blocks_def streamB_def
 by (induction bs) (simp_all add: pack_events_appendL)

lemma pack_reverse_validL:
 "set (pack_blocks (rev bs)) = set (pack_blocks bs)"
 by (simp add: pack_blocks_chainL)

lemma builds_pack_rev_via_fieldsL:
 assumes reverse:
   "builds (\<lambda>fs. set (blockChainL fs) \<subseteq> block_cells t \<and>
              (\<forall>f\<in>set fs. fieldL blockArityL 1 f))
      (\<lambda>fs. listL (symbolL (block_cells t)) (blockChainL fs))
      (\<lambda>fs. listL (symbolL (block_cells t)) (blockChainL (rev fs)))"
 shows "builds (\<lambda>bs. set (pack_blocks bs) \<subseteq> block_cells t)
          (\<lambda>bs. listL (symbolL (block_cells t)) (pack_blocks bs))
          (\<lambda>bs. listL (symbolL (block_cells t)) (pack_blocks (rev bs)))"
proof -
 let ?P = "\<lambda>bs. set (pack_blocks bs) \<subseteq> block_cells t"
 let ?D = "listL (symbolL (block_cells t))"
 let ?A = "\<lambda>bs. ?D (pack_blocks bs)"
 have strip: "builds ?P ?A (\<lambda>bs. ?D (blockChainL (blockFieldsL bs)))"
   apply (rule builds_strip_lastL[where v="Inl EndT"])
   unfolding pack_blocks_chainL by (rule builds_id)
 have flip: "builds ?P ?A (\<lambda>bs. ?D (blockChainL (rev (blockFieldsL bs))))"
   apply (rule builds_seq[where f="\<lambda>bs. blockFieldsL bs" and B="\<lambda>fs. ?D (blockChainL fs)",
                          OF strip reverse])
   by (auto simp: pack_blocks_chainL fieldL_block[unfolded One_nat_def])
 have close: "builds ?P ?A (\<lambda>bs. ?D (blockChainL (rev (blockFieldsL bs)) @ [Inl EndT]))"
   by (rule builds_append[OF flip builds_const])
 show ?thesis using close by (simp add: pack_blocks_chainL rev_map)
qed

theorem builds_pack_revL:
 "builds (\<lambda>bs. set (pack_blocks bs) \<subseteq> block_cells t)
    (\<lambda>bs. listL (symbolL (block_cells t)) (pack_blocks bs))
    (\<lambda>bs. listL (symbolL (block_cells t)) (pack_blocks (rev bs)))"
 by (rule builds_pack_rev_via_fieldsL,
     rule builds_reverse_fieldsL[OF pack_finite inj_symbolL[OF pack_finite]]) simp

end
