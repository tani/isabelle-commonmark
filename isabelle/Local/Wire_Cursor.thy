theory Wire_Cursor
imports Wire_Fields Wire_Columns Wire_Lists
begin

section \<open>Representing blocks, siblings and suspended containers\<close>

text \<open>The block type is polymorphic. The generic code flattens the
  right spine of each encoded text field. On lists of glyphs this is
  exactly the packed event representation of the block machine.\<close>

primrec fieldPayloadW where
 "fieldPayloadW NilL z = PairL (wire (Inr None :: tagB + nat option)) z"
| "fieldPayloadW (PairL x xs) z =
    PairL (wire (Inr (Some x) :: tagB + datumL option)) (fieldPayloadW xs z)"

primrec blockPayloadW :: "'a::coded event list \<Rightarrow> datumL" where
 "blockPayloadW [] = NilL"
| "blockPayloadW (x#xs) = (case x of
     Inl t \<Rightarrow> PairL (wire (Inl t :: tagB + nat option)) (blockPayloadW xs)
   | Inr v \<Rightarrow> fieldPayloadW (wire v) (blockPayloadW xs))"

instantiation blockNode :: (coded) coded
begin
definition wire_blockNode where "wire b = blockPayloadW (events b)"
instance ..
end

lemma field_payload_listW:
 "fieldPayloadW (wire (v::glyphs)) (wire (ws::(tagB + nat option) list)) =
    wire (map (\<lambda>x. Inr (Some x)) v @ Inr None # ws)"
 by (induction v) simp_all

lemma block_payload_eventsW: "blockPayloadW es = wire (pack_events es)"
 by (induction es rule: pack_events.induct) (simp_all add: field_payload_listW)

lemma wire_block: "wire (b::block) = wire (pack_events (events b))"
 unfolding wire_blockNode_def by (rule block_payload_eventsW)

lemma C_block_events [wired]:
 "C A b \<Longrightarrow> C A (\<lambda>s. pack_events (events (b s)))"
 unfolding wire_block by assumption

lemma C_Paragraph [wired]:
 fixes xs :: "'s \<Rightarrow> glyphs"
 shows "C A xs \<Longrightarrow> C A (\<lambda>s. Paragraph (xs s))"
 unfolding wire_block events.simps pack_events.simps by wire

lemma C_Header [wired]:
 fixes xs :: "'s \<Rightarrow> glyphs"
 shows "C A k \<Longrightarrow> C A xs \<Longrightarrow> C A (\<lambda>s. Header (k s) (xs s))"
 unfolding wire_block events.simps pack_events.simps by wire

lemma pack_textB_W:
 "pack_events (textB xs) = map (\<lambda>c. Inl (LetterT c)) xs @ [Inl EndT]"
 unfolding textB_def by (induction xs) simp_all

lemma C_CodeBlock [wired]:
 "C A a \<Longrightarrow> C A b \<Longrightarrow> C A (\<lambda>s. CodeBlock (a s) (b s) :: block)"
 unfolding wire_block events.simps pack_events.simps pack_events_appendL pack_textB_W by wire

lemma C_RawBlock [wired]:
 "C A a \<Longrightarrow> C A (\<lambda>s. RawBlock (a s) :: block)"
 unfolding wire_block events.simps pack_events.simps pack_textB_W by wire

instantiation siblings :: coded
begin
definition wire_siblings where
 "wire s = wire (flagsB s,pack_blocks (flushB s))"
instance ..
end

fun cursorViewW where "cursorViewW (Cursor s ds xs) = (s,ds,xs)"
instantiation cursorB :: coded
begin
definition wire_cursorB where "wire c = wire (cursorViewW c)"
instance ..
end

fun returnViewW where
 "returnViewW RQuote = None"
| "returnViewW (RItem d k w) = Some (d,k,w)"
instantiation return_kind :: coded
begin
definition wire_return_kind where "wire r = wire (returnViewW r)"
instance ..
end

fun slotViewW where
 "slotViewW Spent = None"
| "slotViewW (Saved r s) = Some (r,s)"
instantiation block_slot :: coded
begin
definition wire_block_slot where "wire k = wire (slotViewW k)"
instance ..
end

fun decisionViewW where
 "decisionViewW StopB = None"
| "decisionViewW (AdvanceB b z) = Some (Inl (b,z))"
| "decisionViewW (DescendB r s p b z) = Some (Inr (r,s,p,b,z))"
instantiation decisionB :: coded
begin
definition wire_decisionB where "wire v = wire (decisionViewW v)"
instance ..
end

lemma wire_cursor [simp]: "wire (Cursor s ds xs) = wire (s,ds,xs)"
 by (simp add: wire_cursorB_def)

lemma wire_return [simp]:
 "wire RQuote = wire (None::(nat \<times> nat option \<times> nat) option)"
 "wire (RItem d k w) = wire (Some (d,k,w))"
 by (simp_all add: wire_return_kind_def)

lemma wire_slot [simp]:
 "wire Spent = wire (None::(return_kind \<times> siblings) option)"
 "wire (Saved r s) = wire (Some (r,s))"
 by (simp_all add: wire_block_slot_def)

lemma inj_wire_return: "inj (wire :: return_kind \<Rightarrow> datumL)"
proof (rule injI)
 have opt: "(wire (k::nat option)=wire l) = (k=l)" for k l
   by (cases k; cases l) (simp_all add: inj_eq[OF inj_wire_nat])
 fix x y :: return_kind
 show "wire x = wire y \<Longrightarrow> x=y"
   by (cases x; cases y; simp add: opt inj_eq[OF inj_wire_nat])
qed

section \<open>Constructors and projections\<close>

lemma C_Cursor [wired]:
 "C A s \<Longrightarrow> C A ds \<Longrightarrow> C A xs \<Longrightarrow> C A (\<lambda>i. Cursor (s i) (ds i) (xs i))"
 unfolding wire_cursor by wire

lemma C_cursorViewW [wired]: "C A c \<Longrightarrow> C A (\<lambda>i. cursorViewW (c i))"
 unfolding wire_cursorB_def by assumption

lemma C_case_cursorB [wired]:
 assumes "C A c"
  "C A (\<lambda>i. f i (fst (cursorViewW (c i))) (fst (snd (cursorViewW (c i)))) (snd (snd (cursorViewW (c i)))))"
 shows "C A (\<lambda>i. case c i of Cursor s ds xs \<Rightarrow> f i s ds xs)"
 by (rule builds_change[OF assms(2)], rename_tac i, case_tac "c i") simp

lemma C_RItem [wired]:
 "C A d \<Longrightarrow> C A k \<Longrightarrow> C A w \<Longrightarrow> C A (\<lambda>i. RItem (d i) (k i) (w i))"
 unfolding wire_return by wire

lemma C_returnViewW [wired]: "C A r \<Longrightarrow> C A (\<lambda>i. returnViewW (r i))"
 unfolding wire_return_kind_def by assumption

abbreviation returnArgsW where "returnArgsW r \<equiv> the (returnViewW r)"

lemma C_case_return_kind [wired]:
 assumes "C A r" "C A q"
   "C A (\<lambda>i. f i (fst (returnArgsW (r i))) (fst (snd (returnArgsW (r i)))) (snd (snd (returnArgsW (r i)))))"
 shows "C A (\<lambda>i. case r i of RQuote \<Rightarrow> q i | RItem d k w \<Rightarrow> f i d k w)"
 by (rule builds_change[OF C_if[OF C_none[OF C_returnViewW[OF assms(1)]] assms(2,3)]],
     rename_tac i, case_tac "r i") simp_all

lemma C_Saved [wired]:
 "C A r \<Longrightarrow> C A s \<Longrightarrow> C A (\<lambda>i. Saved (r i) (s i))"
 unfolding wire_slot by wire

lemma C_slotViewW [wired]: "C A k \<Longrightarrow> C A (\<lambda>i. slotViewW (k i))"
 unfolding wire_block_slot_def by assumption

lemma C_case_block_slot [wired]:
 assumes "C A k" "C A p"
   "C A (\<lambda>i. f i (fst (the (slotViewW (k i)))) (snd (the (slotViewW (k i)))))"
 shows "C A (\<lambda>i. case k i of Spent \<Rightarrow> p i | Saved r s \<Rightarrow> f i r s)"
 by (rule builds_change[OF C_if[OF C_none[OF C_slotViewW[OF assms(1)]] assms(2,3)]],
     rename_tac i, case_tac "k i") simp_all

lemma C_AdvanceB [wired]:
 "C A e \<Longrightarrow> C A z \<Longrightarrow> C A (\<lambda>i. AdvanceB (e i) (z i))"
 unfolding wire_decisionB_def decisionViewW.simps by wire

lemma C_DescendB [wired]:
 "C A r \<Longrightarrow> C A s \<Longrightarrow> C A p \<Longrightarrow> C A e \<Longrightarrow> C A z \<Longrightarrow>
    C A (\<lambda>i. DescendB (r i) (s i) (p i) (e i) (z i))"
 unfolding wire_decisionB_def decisionViewW.simps by wire

lemma C_decisionViewW [wired]: "C A d \<Longrightarrow> C A (\<lambda>i. decisionViewW (d i))"
 unfolding wire_decisionB_def by assumption

abbreviation advanceArgsW where "advanceArgsW d \<equiv> leftW (the (decisionViewW d))"
abbreviation descendArgsW where "descendArgsW d \<equiv> rightW (the (decisionViewW d))"

lemma C_case_decisionB [wired]:
 assumes "C A d" "C A stop"
   "C A (\<lambda>i. adv i (fst (advanceArgsW (d i))) (snd (advanceArgsW (d i))))"
   "C A (\<lambda>i. sub i (fst (descendArgsW (d i)))
            (fst (snd (descendArgsW (d i))))
            (fst (snd (snd (descendArgsW (d i)))))
            (fst (snd (snd (snd (descendArgsW (d i))))))
            (snd (snd (snd (snd (descendArgsW (d i)))))))"
 shows "C A (\<lambda>i. case d i of StopB \<Rightarrow> stop i | AdvanceB b z \<Rightarrow> adv i b z
                       | DescendB r s p b z \<Rightarrow> sub i r s p b z)"
proof -
 have run: "C A (\<lambda>i. case decisionViewW (d i) of None \<Rightarrow> stop i | Some x \<Rightarrow>
                  (case x of Inl y \<Rightarrow> adv i (fst y) (snd y)
                  | Inr z \<Rightarrow> sub i (fst z) (fst (snd z)) (fst (snd (snd z)))
                         (fst (snd (snd (snd z)))) (snd (snd (snd (snd z))))))"
   by (wire assms)
 show ?thesis by (rule builds_change[OF run], rename_tac i, case_tac "d i") simp_all
qed

lemma C_as_frame [wired]:
 assumes r: "C A r"
 shows "C A (\<lambda>i. as_frame (r i))"
proof -
 have act: "C A (\<lambda>i. case r i of RQuote \<Rightarrow> QuoteFrame | RItem d k w \<Rightarrow> ItemFrame w)" by (wire r)
 show ?thesis by (rule builds_change[OF act], rename_tac i, case_tac "r i") simp_all
qed

lemma C_stack_path [wired]:
 assumes slots: "C A ks"
 shows "C A (\<lambda>i. stack_path (ks i))"
proof -
 let ?one = "\<lambda>k. case k of Spent \<Rightarrow> [] | Saved r s \<Rightarrow> [as_frame r]"
 have one: "C wire ?one" by wire
 have path: "stack_path js = rev (concat (map ?one js))" for js
   by (induction js) (auto split: block_slot.splits)
 show ?thesis unfolding path by (rule C_rev[OF C_concat[OF C_map[OF one slots]]])
qed

section \<open>Updating the sibling buffer\<close>

lemma C_flagsB [wired]: "C A s \<Longrightarrow> C A (\<lambda>i. flagsB (s i))"
 unfolding wire_siblings_def wire_eqs by (rule builds_left)

lemma C_flushpackW [wired]: "C A s \<Longrightarrow> C A (\<lambda>i. pack_blocks (flushB (s i)))"
 unfolding wire_siblings_def wire_eqs by (rule builds_right)

lemma C_markerW [wired]:
 assumes "C A s"
 shows "C A (\<lambda>i. batch_marker (pendingB (s i)))"
 using C_fst[OF C_flagsB[OF assms]] by (simp add: flagsB_def)

lemma C_seenB [wired]: "C A s \<Longrightarrow> C A (\<lambda>i. seenB (s i))"
 by (drule C_flagsB, drule C_snd, drule C_fst) (simp add: flagsB_def)

lemma C_separated [wired]: "C A s \<Longrightarrow> C A (\<lambda>i. separated (s i))"
 by (drule C_flagsB, drule C_snd, drule C_snd, drule C_fst) (simp add: flagsB_def)

lemma C_gapB [wired]: "C A s \<Longrightarrow> C A (\<lambda>i. gapB (s i))"
 by (drule C_flagsB, drule C_snd, drule C_snd, drule C_snd) (simp add: flagsB_def)

lemma C_separatedB [wired]: "C A s \<Longrightarrow> C A (\<lambda>i. separatedB (s i))"
 unfolding separatedB_def by wire

lemma pack_consW:
 "pack_blocks (b#bs) = Inl MoreT # pack_events (events b) @ pack_blocks bs"
 by (simp add: pack_blocks_def streamB_def pack_events_appendL)

lemma C_blankB [wired]:
 assumes src: "C A s"
 shows "C A (\<lambda>i. blankB (s i))"
proof -
 have out: "C A (\<lambda>i. ((batch_marker (pendingB (s i)), seenB (s i),
                separated (s i), seenB (s i)), pack_blocks (flushB (s i))))" by (wire src)
 show ?thesis by (rule builds_change[OF out]) (simp add: wire_siblings_def flagsB_def blankB_def flushB_def split: option.splits batch.splits)
qed

lemma C_addB [wired]:
 assumes src: "C A s" and block: "C A v"
 shows "C A (\<lambda>i. addB (s i) (v i))"
proof -
 have out: "C A (\<lambda>i. ((None::nat option, True, separatedB (s i), False),
     case v i of None \<Rightarrow> pack_blocks (flushB (s i))
       | Some b \<Rightarrow> Inl MoreT # pack_events (events b) @ pack_blocks (flushB (s i))))"
   by (wire src block)
 show ?thesis
   apply (rule builds_change[OF out])
   subgoal for i by (cases "v i") (simp_all add: wire_siblings_def flagsB_def addB_def flushB_def pack_consW)
   done
qed

subsection \<open>Extending an open list\<close>

text \<open>A pending list is already the first listing in the packed forest.
  The field reader locates its final marker without unpacking any nested
  blocks. Extending the listing changes the tightness bit and inserts
  the new item just before that marker.\<close>

abbreviation packedItemsW where
 "packedItemsW items \<equiv> pack_events (chunks (map streamB items))"

lemma packedItems_consW:
 "packedItemsW (xs#xss) = Inl MoreT # pack_blocks xs @ packedItemsW xss"
 by (simp add: pack_blocks_def pack_events_appendL)

lemma packedItems_nonemptyW: "packedItemsW xss \<noteq> []"
 by (cases xss) (simp_all add: packedItems_consW)

lemma packedItems_snocW:
 "packedItemsW (xss @ [xs]) =
    butlast (packedItemsW xss) @ Inl MoreT # pack_blocks xs @ [Inl EndT]"
proof (induction xss)
 case Nil show ?case by (simp add: pack_events_appendL pack_blocks_def)
next
 case (Cons ys yss)
 have nz: "chunks (map streamB yss) \<noteq> []" by (cases yss) simp_all
 show ?case
   unfolding append_Cons packedItems_consW Cons.IH
   by (simp add: butlast_append packedItems_nonemptyW nz)
qed

definition previousItemsW where
 "previousItemsW s =
    (let w=pack_blocks (flushB s); info=snd (snd (tagView (leftW (hd (tl w)))))
     in (fst info,snd info,fieldCutW (tl (tl w))))"

lemma C_previousItemsW [wired]:
 "C A s \<Longrightarrow> C A (\<lambda>i. previousItemsW (s i))"
 unfolding previousItemsW_def by wire

lemma previousItems_BatchW:
 "pendingB s = Some (Batch c k b items) \<Longrightarrow>
  previousItemsW s = (k,b,packedItemsW (rev items),pack_blocks (doneB s))"
 by (simp add: previousItemsW_def Let_def flushB_def pack_listHeadW leftW_def fieldCut_splitW[OF field_itemsW])

definition extendListW where
 "extendListW s d start child =
  (let bs=pack_blocks (rev (flushB child)); tight= (\<not> separated child);
       item=Inl MoreT # bs @ [Inl EndT]; tag=batch_marker (pendingB s)
   in if tag\<noteq>None \<and> the tag=d then
       (let (k,b,body,rest)=previousItemsW s in
         ((Some d,True,separated s,gapB child),
           Inl MoreT # Inl (ListT k (b \<and> \<not>gapB s \<and> tight)) # butlast body @ item @ rest))
      else
        ((Some d,True,separatedB s,gapB child),
          Inl MoreT # Inl (ListT start tight) # item @ pack_blocks (flushB s)))"

lemma extendList_correctW:
 "extendListW s d start child =
     (flagsB (addItem s d start child),pack_blocks (flushB (addItem s d start child)))"
proof -
 have fresh: "packedItemsW [xs] = Inl MoreT # pack_blocks xs @ [Inl EndT]" for xs
   unfolding packedItems_consW by simp
 note defs = extendListW_def addItem_def Let_def flagsB_def
 show ?thesis
 proof (cases "pendingB s")
  case None show ?thesis by (simp add: defs None flushB_def pack_listHeadW fresh pack_events_appendL pack_blocks_def[symmetric])
 next
  case (Some v)
  obtain c k b items where e: "pendingB s = Some (Batch c k b items)"
    using Some by (cases v) simp
  show ?thesis
    by (cases "c=d")
       (simp_all add: defs e previousItems_BatchW[OF e] flushB_def pack_listHeadW
           packedItems_snocW fresh pack_events_appendL pack_blocks_def[symmetric] del: map_append)
 qed
qed

lemma C_addItem_givenW:
 assumes args: "C A s" "C A d" "C A k" "C A child"
   and body: "C A (\<lambda>i. pack_blocks (rev (flushB (child i))))"
 shows "C A (\<lambda>i. addItem (s i) (d i) (k i) (child i))"
proof -
 have out: "C A (\<lambda>i. extendListW (s i) (d i) (k i) (child i))"
   unfolding extendListW_def by (wire args body)
 show ?thesis by (rule builds_change[OF out]) (simp add: extendList_correctW wire_siblings_def)
qed

lemma C_addItem [wired]:
 "C A s \<Longrightarrow> C A d \<Longrightarrow> C A k \<Longrightarrow> C A child \<Longrightarrow>
    C A (\<lambda>i. addItem (s i) (d i) (k i) (child i))"
 by (rule C_addItem_givenW) (assumption, assumption, assumption, assumption,
       rule C_pack_rev, rule C_flushpackW, assumption)

lemma C_Quote [wired]:
 assumes body: "C A (\<lambda>i. pack_blocks (bs i))"
 shows "C A (\<lambda>i. Quote (bs i))"
proof -
 have packed: "pack_events (events (Quote xs)) = Inl QuoteT # pack_blocks xs" for xs
   by (simp add: pack_blocks_def streamB_def)
 show ?thesis unfolding wire_block packed by (rule C_cons[OF C_const body])
qed

lemma C_resumeB [wired]:
 assumes args: "C A r" "C A s" "C A c"
 shows "C A (\<lambda>i. resumeB (r i) (s i) (c i))"
proof -
 have run: "C A (\<lambda>i. case c i of Cursor child ds xs \<Rightarrow>
     (case r i of RQuote \<Rightarrow> Cursor (addB (s i) (Some (Quote (rev (flushB child))))) ds xs
      | RItem d k w \<Rightarrow> Cursor (addItem (s i) d k child) ds xs))"
   by (wire args)
 show ?thesis
   apply (rule builds_change[OF run])
   subgoal for i by (cases "c i"; cases "r i") simp_all
   done
qed

end
