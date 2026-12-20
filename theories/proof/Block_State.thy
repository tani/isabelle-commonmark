theory Block_State
imports Wire
begin

section \<open>Block constructors and their arguments\<close>

type_synonym tagViewW = "nat \<times> nat \<times> nat option \<times> bool"

fun tagView :: "tagB \<Rightarrow> tagViewW" where
 "tagView ParaT = (0,0,None,False)"
| "tagView (HeadT n) = (1,n,None,False)"
| "tagView RuleT = (2,0,None,False)"
| "tagView CodeT = (3,0,None,False)"
| "tagView RawT = (4,0,None,False)"
| "tagView QuoteT = (5,0,None,False)"
| "tagView (ListT k b) = (6,0,k,b)"
| "tagView MoreT = (7,0,None,False)"
| "tagView EndT = (8,0,None,False)"
| "tagView (LetterT c) = (9,c,None,False)"

instantiation tagB :: coded
begin
definition wire_tagB where
 "wire (t::tagB) = wire (tagView t)"
instance ..
end

lemma inj_wire_tagB: "inj (wire :: tagB \<Rightarrow> datumL)"
proof (rule injI)
 have opt: "(wire (k::nat option)=wire l) = (k=l)" for k l
   by (cases k; cases l) (simp_all add: inj_eq[OF inj_wire_nat])
 have b: "(wire (v::bool)=wire w) = (v=w)" for v w by (cases v; cases w) simp_all
 have v: "wire (a::tagViewW)=wire d \<Longrightarrow> a=d" for a d
   by (simp add: wire_prod_def opt b inj_eq[OF inj_wire_nat] prod_eq_iff)
 fix x y :: tagB
 assume "wire x=wire y"
 then have "tagView x=tagView y" unfolding wire_tagB_def by (rule v)
 then show "x=y" by (cases x; cases y) auto
qed

lemma C_tagView [wired]: "A \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. tagView (f s))" by (simp only: wire_tagB_def)

lemma C_HeadT [wired]: "A \<turnstile>\<^sub>C n \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. HeadT (n s))"
 unfolding wire_tagB_def tagView.simps by wire

lemma C_ListT [wired]: "A \<turnstile>\<^sub>C k \<Longrightarrow> A \<turnstile>\<^sub>C b \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. ListT (k s) (b s))"
 unfolding wire_tagB_def tagView.simps by wire

lemma C_LetterT [wired]: "A \<turnstile>\<^sub>C c \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. LetterT (c s))"
 unfolding wire_tagB_def tagView.simps by wire

lemma C_case_tagB [wired]:
 assumes tag: "A \<turnstile>\<^sub>C t" and para: "A \<turnstile>\<^sub>C p"
   and head: "A \<turnstile>\<^sub>C (\<lambda>s. h s (fst (snd (tagView (t s)))))"
   and rule: "A \<turnstile>\<^sub>C r" and code: "A \<turnstile>\<^sub>C c" and raw: "A \<turnstile>\<^sub>C v" and quote: "A \<turnstile>\<^sub>C q"
   and list: "A \<turnstile>\<^sub>C (\<lambda>s. l s (fst (snd (snd (tagView (t s))))) (snd (snd (snd (tagView (t s))))))"
   and more: "A \<turnstile>\<^sub>C m" and last: "A \<turnstile>\<^sub>C z"
   and letter: "A \<turnstile>\<^sub>C (\<lambda>s. a s (fst (snd (tagView (t s)))))"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. case t s of ParaT \<Rightarrow> p s | HeadT n \<Rightarrow> h s n | RuleT \<Rightarrow> r s | CodeT \<Rightarrow> c s
    | RawT \<Rightarrow> v s | QuoteT \<Rightarrow> q s | ListT n b \<Rightarrow> l s n b | MoreT \<Rightarrow> m s | EndT \<Rightarrow> z s | LetterT n \<Rightarrow> a s n)"
proof -
 let ?j = "\<lambda>s. fst (tagView (t s))"
 have run: "A \<turnstile>\<^sub>C (\<lambda>s.
    if ?j s=0 then p s else if ?j s=1 then h s (fst (snd (tagView (t s))))
    else if ?j s=2 then r s else if ?j s=3 then c s else if ?j s=4 then v s
    else if ?j s=5 then q s
    else if ?j s=6 then l s (fst (snd (snd (tagView (t s))))) (snd (snd (snd (tagView (t s)))))
    else if ?j s=7 then m s else if ?j s=8 then z s else a s (fst (snd (tagView (t s)))))"
   by (wire assms)
 show ?thesis by (rule builds_change[OF run], rename_tac s, case_tac "t s") simp_all
qed

definition leftW where "leftW u = (case u of Inl a \<Rightarrow> a | Inr b \<Rightarrow> undefined)"
definition rightW where "rightW u = (case u of Inl a \<Rightarrow> undefined | Inr b \<Rightarrow> b)"

lemma C_leftW [wired]:
 fixes u :: "'s \<Rightarrow> 'a::coded + 'b::coded"
 assumes src: "A \<turnstile>\<^sub>C u"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. leftW (u s))"
proof -
 let ?flag = "\<lambda>s. case u s of Inl _ \<Rightarrow> NilL | Inr _ \<Rightarrow> PairL NilL NilL"
 let ?body = "\<lambda>s. case u s of Inl x \<Rightarrow> wire x | Inr y \<Rightarrow> wire y"
 have both: "(\<lambda>_. True) \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. PairL (?flag s) (?body s))"
   by (rule builds_change[OF src], rename_tac s, case_tac "u s") simp_all
 show ?thesis
   apply (rule builds_test[OF builds_left[OF both]])
   apply (rule builds_change[OF builds_const[where a="wire (undefined::'a)"]])
   subgoal for s by (cases "u s") (simp_all add: leftW_def)
   apply (rule builds_change[OF builds_weaken[OF builds_right[OF both]]])
   apply simp
   subgoal for s by (cases "u s") (simp_all add: leftW_def)
   done
qed

lemma C_rightW [wired]:
 fixes u :: "'s \<Rightarrow> 'a::coded + 'b::coded"
 assumes src: "A \<turnstile>\<^sub>C u"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. rightW (u s))"
proof -
 let ?flag = "\<lambda>s. case u s of Inl _ \<Rightarrow> NilL | Inr _ \<Rightarrow> PairL NilL NilL"
 let ?body = "\<lambda>s. case u s of Inl x \<Rightarrow> wire x | Inr y \<Rightarrow> wire y"
 have both: "(\<lambda>_. True) \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. PairL (?flag s) (?body s))"
   by (rule builds_change[OF src], rename_tac s, case_tac "u s") simp_all
 show ?thesis
   apply (rule builds_test[OF builds_left[OF both]])
   apply (rule builds_change[OF builds_weaken[OF builds_right[OF both]]])
   apply simp
   subgoal for s by (cases "u s") (simp_all add: rightW_def)
   apply (rule builds_change[OF builds_const[where a="wire (undefined::'b)"]])
   subgoal for s by (cases "u s") (simp_all add: rightW_def)
   done
qed

lemma C_case_sumW [wired]:
 assumes src: "A \<turnstile>\<^sub>C u" and l: "A \<turnstile>\<^sub>C (\<lambda>s. f s (leftW (u s)))" and r: "A \<turnstile>\<^sub>C (\<lambda>s. g s (rightW (u s)))"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. case u s of Inl a \<Rightarrow> f s a | Inr b \<Rightarrow> g s b)"
proof -
 let ?flag = "\<lambda>s. case u s of Inl _ \<Rightarrow> NilL | Inr _ \<Rightarrow> PairL NilL NilL"
 let ?body = "\<lambda>s. case u s of Inl x \<Rightarrow> wire x | Inr y \<Rightarrow> wire y"
 have both: "(\<lambda>_. True) \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. PairL (?flag s) (?body s))"
   by (rule builds_change[OF src], rename_tac s, case_tac "u s") simp_all
 show ?thesis
   apply (rule builds_test[OF builds_left[OF both]])
   apply (rule builds_change[OF builds_weaken[OF r]])
   apply simp
   subgoal for s by (cases "u s") (simp_all add: leftW_def rightW_def)
   apply (rule builds_change[OF builds_weaken[OF l]])
   apply simp
   subgoal for s by (cases "u s") (simp_all add: leftW_def rightW_def)
   done
qed

section \<open>Locating a complete packed block\<close>

type_synonym fieldCellW = "tagB + nat option"
type_synonym fieldWordW = "fieldCellW list"

lemma C_blockArityL [wired]:
 assumes cell: "A \<turnstile>\<^sub>C x"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. blockArityL (x s))"
proof -
 let ?a = "\<lambda>u::fieldCellW. case u of Inr v \<Rightarrow> (case v of None \<Rightarrow> (0::nat) | Some _ \<Rightarrow> 1)
    | Inl t \<Rightarrow> (case t of ParaT \<Rightarrow> 1 | HeadT _ \<Rightarrow> 1 | RuleT \<Rightarrow> 0 | CodeT \<Rightarrow> 2 | RawT \<Rightarrow> 1
       | QuoteT \<Rightarrow> 1 | ListT _ _ \<Rightarrow> 1 | MoreT \<Rightarrow> 2 | EndT \<Rightarrow> 0 | LetterT _ \<Rightarrow> 1)"
 have calc: "A \<turnstile>\<^sub>C (\<lambda>s. ?a (x s))" by (wire cell)
 have eq: "?a u = blockArityL u" for u
   by (cases u) (auto split: tagB.splits option.splits)
 show ?thesis by (rule builds_change[OF calc]) (simp only: eq)
qed

lemma field_arity_boundW: "blockArityL u \<le> 2" by (cases u; rename_tac x; case_tac x) simp_all

text \<open>The two counters count pending arguments and consumed cells.
They increase by at most two and one per consumed token, respectively.\<close>

fun fieldLengthW :: "fieldWordW \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
 "fieldLengthW [] h n = n"
| "fieldLengthW (c#cs) h n = (if h=0 then n else
       fieldLengthW cs (h-1 + blockArityL c) (Suc n))"

lemma fieldLength_stopW [simp]: "fieldLengthW xs 0 n = n" by (cases xs) simp_all

lemma fieldLength_exactW:
 assumes field: "fieldL blockArityL h xs"
 shows "fieldLengthW (xs @ ys) h n = length xs + n"
 using field
proof (induction arbitrary: n rule: fieldL.induct)
 case (last h x)
 then show ?case by simp
next
 case (more h x xs)
 then show ?case by simp
qed

type_synonym countStateW = "fieldWordW \<times> nat \<times> nat"

definition countStepW :: "countStateW \<Rightarrow> nat + countStateW" where
 "countStepW s =
   (let xs = fst s; h = fst (snd s); n = snd (snd s) in
    if xs=[] \<or> h=0 then Inl n
    else Inr (tl xs,h-1 + blockArityL (hd xs),Suc n))"

lemma count_growthW:
 assumes step: "countStepW u = Inr z"
 shows "\<parallel>wire z\<parallel> \<le> \<parallel>wire u\<parallel> + 6"
proof -
 obtain xs h n where u: "u=(xs,h,n)" by (cases u) auto
 obtain c cs where xs: "xs=c#cs" using step by (cases xs) (auto simp: countStepW_def Let_def u)
 have z: "z = (cs,h-1 + blockArityL c,Suc n)"
    using step by (auto simp: countStepW_def Let_def u xs split: if_splits)
 have bound: "\<parallel>wire (h-1 + blockArityL c)\<parallel> \<le> \<parallel>wire h\<parallel> + 4"
    using field_arity_boundW[of c] by (simp add: wire_nat_def widthTree_cost; arith)
 show ?thesis using bound by (simp add: u xs z; arith)
qed

lemma C_fieldLengthW [wired]:
 assumes src: "A \<turnstile>\<^sub>C xs" and h: "A \<turnstile>\<^sub>C h" and n: "A \<turnstile>\<^sub>C n"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. fieldLengthW (xs s) (h s) (n s))"
proof -
 let ?f = "\<lambda>s. fieldLengthW (fst s) (fst (snd s)) (snd (snd s))"
 have step: "wire \<turnstile>\<^sub>C countStepW" unfolding countStepW_def by wire
 have loop: "wire \<turnstile>\<^sub>C ?f"
   apply (rule C_tail_list[OF step _ _ count_growthW])
   subgoal for u by (cases "fst u") (auto simp: countStepW_def Let_def)
   subgoal for u z by (cases "fst u") (auto simp: countStepW_def Let_def split: if_splits)
   by assumption
 show ?thesis using C_comp[OF C_pair[OF src C_pair[OF h n]] loop] by simp
qed

definition fieldCutW where
 "fieldCutW xs = (let n = fieldLengthW xs 1 0 in (take n xs,drop n xs))"

lemma C_fieldCutW [wired]:
 "A \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. fieldCutW (f s))" unfolding fieldCutW_def by wire

lemma fieldCut_splitW:
 "fieldL blockArityL 1 xs \<Longrightarrow> fieldCutW (xs @ ys) = (xs,ys)"
 by (simp add: fieldCutW_def fieldLength_exactW)

lemma fieldCut_joinW: "fst (fieldCutW xs) @ snd (fieldCutW xs) = xs"
 by (simp add: fieldCutW_def Let_def)

lemma pack_listHeadW:
 "pack_blocks (Listing k t items # bs) =
    Inl MoreT # Inl (ListT k t) # pack_events (chunks (map streamB items)) @ pack_blocks bs"
 unfolding pack_blocks_def streamB_def
 by (simp add: pack_events_appendL comp_def)

lemma field_itemsW: "fieldL blockArityL 1 (pack_events (chunks (map streamB items)))"
 by (rule fieldL_chunks, unfold streamB_def, rule fieldL_chunks, rule fieldL_block)

section \<open>Reversing only the outer sequence of packed blocks\<close>

text \<open>One iteration transfers an entire block, preserving the order of
its nested fields. For all inputs, including malformed ones, the words
are repartitioned without any increase in combined length.\<close>

type_synonym flipStateW = "fieldWordW \<times> nat \<times> fieldWordW"

primrec flipFuelW :: "nat \<Rightarrow> fieldWordW \<Rightarrow> fieldWordW \<Rightarrow> fieldWordW" where
 "flipFuelW 0 xs ys = ys"
| "flipFuelW (Suc n) xs ys = (if tl xs=[] then ys else
    let z = fieldCutW (tl xs) in flipFuelW n (snd z) (hd xs # fst z @ ys))"

definition flipStepW :: "flipStateW \<Rightarrow> fieldWordW + flipStateW" where
 "flipStepW s =
   (let xs = fst s; n = fst (snd s); ys = snd (snd s); z = fieldCutW (tl xs) in
      if n=0 \<or> tl xs=[] then Inl ys else Inr (snd z,n-1,hd xs # fst z @ ys))"

lemma flip_consW:
 assumes step: "flipStepW u = Inr v"
 obtains c n a b ys where
   "u = (c # a @ b,Suc n,ys)" "v = (b,n,c # a @ ys)"
proof -
 obtain xs m ys where u: "u=(xs,m,ys)" by (cases u) auto
 obtain c cs where xs: "xs=c#cs" using step
    by (cases xs) (auto simp: flipStepW_def Let_def u)
 obtain n where m: "m=Suc n" using step
    by (cases m) (auto simp: flipStepW_def Let_def u)
 let ?z = "fieldCutW cs"
 have v: "v=(snd ?z,n,c # fst ?z @ ys)" using step
    by (auto simp: flipStepW_def Let_def u xs m split: if_splits)
 show thesis by (rule that[OF _ v]) (simp only: fieldCut_joinW u xs m)
qed

lemma flip_sizeW:
 assumes step: "flipStepW u = Inr v"
 shows "\<parallel>wire v\<parallel> \<le> \<parallel>wire u\<parallel> + 0"
proof -
 obtain c n a b ys where u: "u=(c # a @ b,Suc n,ys)" and v: "v=(b,n,c # a @ ys)"
   using step by (elim flip_consW)
 show ?thesis using listL_append_cost[of wire a b] listL_append_cost[of wire a ys]
    by (simp add: u v wire_list_def; arith)
qed

lemma C_flipFuelW [wired]:
 assumes n: "A \<turnstile>\<^sub>C n" and xs: "A \<turnstile>\<^sub>C xs" and ys: "A \<turnstile>\<^sub>C ys"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. flipFuelW (n s) (xs s) (ys s))"
proof -
 let ?f = "\<lambda>s. flipFuelW (fst (snd s)) (fst s) (snd (snd s))"
 have step: "wire \<turnstile>\<^sub>C flipStepW" unfolding flipStepW_def by wire
 have loop: "wire \<turnstile>\<^sub>C ?f"
   apply (rule C_tail_list[OF step _ _ flip_sizeW])
   subgoal for u by (cases "fst (snd u)") (auto simp: flipStepW_def Let_def)
   subgoal for u z by (elim flip_consW) simp
   by assumption
 show ?thesis using C_comp[OF C_pair[OF xs C_pair[OF n ys]] loop] by simp
qed

lemma fields_nilW: "pack_blocks [] = [Inl EndT]" by (simp add: pack_blocks_def streamB_def)

lemma fields_consW:
 "pack_blocks (b#bs) = Inl MoreT # pack_events (events b) @ pack_blocks bs"
 by (simp add: pack_blocks_def streamB_def pack_events_appendL)

lemma fields_nonemptyW: "pack_blocks bs \<noteq> []" by (cases bs) (simp_all add: fields_nilW fields_consW)

lemma flip_blocksW:
 assumes "length (pack_blocks bs) \<le> n"
 shows "flipFuelW n (pack_blocks bs) (pack_blocks ys) = pack_blocks (rev bs @ ys)"
 using assms
proof (induction bs arbitrary: n ys)
 case Nil
 show ?case by (cases n) (simp_all add: fields_nilW)
next
 case (Cons b bs)
 obtain m where n: "n=Suc m" using Cons.prems by (cases n) (auto simp: fields_consW)
 have bound: "length (pack_blocks bs) \<le> m" using Cons.prems by (simp add: n fields_consW)
 have rec: "flipFuelW m (pack_blocks bs) (pack_blocks (b#ys)) = pack_blocks (rev bs @ b#ys)"
   by (rule Cons.IH[OF bound])
 show ?case using rec
   by (simp add: n fields_consW fields_nonemptyW fieldCut_splitW[OF fieldL_block])
qed

theorem C_pack_rev [wired]:
 assumes src: "A \<turnstile>\<^sub>C (\<lambda>s. pack_blocks (bs s))"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. pack_blocks (rev (bs s)))"
proof -
 have run: "A \<turnstile>\<^sub>C (\<lambda>s. flipFuelW (length (pack_blocks (bs s))) (pack_blocks (bs s)) (pack_blocks []))"
   by (rule C_flipFuelW[OF C_length[OF src] src C_const])
 show ?thesis by (rule builds_change[OF run]) (simp add: flip_blocksW)
qed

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
    wire (map (\<lambda>x. Inr (Some x)) v @ Inr None # ws)" by (induction v) simp_all

lemma block_payload_eventsW: "blockPayloadW es = wire (pack_events es)"
 by (induction es rule: pack_events.induct) (simp_all add: field_payload_listW)

lemma wire_block: "wire (b::block) = wire (pack_events (events b))"
 unfolding wire_blockNode_def by (rule block_payload_eventsW)

lemma C_block_events [wired]:
 "A \<turnstile>\<^sub>C b \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. pack_events (events (b s)))"
 unfolding wire_block by assumption

lemma C_Paragraph [wired]:
 fixes xs :: "'s \<Rightarrow> glyphs"
 shows "A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. Paragraph (xs s))"
 unfolding wire_block events.simps pack_events.simps by wire

lemma C_Header [wired]:
 fixes xs :: "'s \<Rightarrow> glyphs"
 shows "A \<turnstile>\<^sub>C k \<Longrightarrow> A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. Header (k s) (xs s))"
 unfolding wire_block events.simps pack_events.simps by wire

lemma pack_textB_W:
 "pack_events (textB xs) = map (\<lambda>c. Inl (LetterT c)) xs @ [Inl EndT]"
 unfolding textB_def by (induction xs) simp_all

lemma C_CodeBlock [wired]:
 "A \<turnstile>\<^sub>C a \<Longrightarrow> A \<turnstile>\<^sub>C b \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. CodeBlock (a s) (b s) :: block)"
 unfolding wire_block events.simps pack_events.simps pack_events_appendL pack_textB_W by wire

lemma C_RawBlock [wired]:
 "A \<turnstile>\<^sub>C a \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. RawBlock (a s) :: block)"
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

lemma wire_cursor [simp]: "wire (Cursor s ds xs) = wire (s,ds,xs)" by (simp add: wire_cursorB_def)

lemma wire_return [simp]:
 "wire RQuote = wire (None::(nat \<times> nat option \<times> nat) option)"
 "wire (RItem d k w) = wire (Some (d,k,w))" by (simp_all add: wire_return_kind_def)

lemma wire_slot [simp]:
 "wire Spent = wire (None::(return_kind \<times> siblings) option)"
 "wire (Saved r s) = wire (Some (r,s))" by (simp_all add: wire_block_slot_def)

lemma inj_wire_return: "inj (wire :: return_kind \<Rightarrow> datumL)"
proof (rule injI)
 have opt: "(wire (k::nat option)=wire l) = (k=l)" for k l
   by (cases k; cases l) (simp_all add: inj_eq[OF inj_wire_nat])
 fix x y :: return_kind
 show "wire x = wire y \<Longrightarrow> x=y" by (cases x; cases y; simp add: opt inj_eq[OF inj_wire_nat])
qed

section \<open>Constructors and projections\<close>

lemma C_Cursor [wired]:
 "A \<turnstile>\<^sub>C s \<Longrightarrow> A \<turnstile>\<^sub>C ds \<Longrightarrow> A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>i. Cursor (s i) (ds i) (xs i))"
 unfolding wire_cursor by wire

lemma C_cursorViewW [wired]: "A \<turnstile>\<^sub>C c \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>i. cursorViewW (c i))"
 unfolding wire_cursorB_def by assumption

lemma C_case_cursorB [wired]:
 assumes "A \<turnstile>\<^sub>C c"
  "A \<turnstile>\<^sub>C (\<lambda>i. f i (fst (cursorViewW (c i))) (fst (snd (cursorViewW (c i)))) (snd (snd (cursorViewW (c i)))))"
 shows "A \<turnstile>\<^sub>C (\<lambda>i. case c i of Cursor s ds xs \<Rightarrow> f i s ds xs)"
 by (rule builds_change[OF assms(2)], rename_tac i, case_tac "c i") simp

lemma C_RItem [wired]:
 "A \<turnstile>\<^sub>C d \<Longrightarrow> A \<turnstile>\<^sub>C k \<Longrightarrow> A \<turnstile>\<^sub>C w \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>i. RItem (d i) (k i) (w i))"
 unfolding wire_return by wire

lemma C_returnViewW [wired]: "A \<turnstile>\<^sub>C r \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>i. returnViewW (r i))"
 unfolding wire_return_kind_def by assumption

abbreviation returnArgsW where "returnArgsW r \<equiv> the (returnViewW r)"

lemma C_case_return_kind [wired]:
 assumes "A \<turnstile>\<^sub>C r" "A \<turnstile>\<^sub>C q"
   "A \<turnstile>\<^sub>C (\<lambda>i. f i (fst (returnArgsW (r i))) (fst (snd (returnArgsW (r i)))) (snd (snd (returnArgsW (r i)))))"
 shows "A \<turnstile>\<^sub>C (\<lambda>i. case r i of RQuote \<Rightarrow> q i | RItem d k w \<Rightarrow> f i d k w)"
 by (rule builds_change[OF C_if[OF C_none[OF C_returnViewW[OF assms(1)]] assms(2,3)]],
     rename_tac i, case_tac "r i") simp_all

lemma C_Saved [wired]:
 "A \<turnstile>\<^sub>C r \<Longrightarrow> A \<turnstile>\<^sub>C s \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>i. Saved (r i) (s i))"
 unfolding wire_slot by wire

lemma C_slotViewW [wired]: "A \<turnstile>\<^sub>C k \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>i. slotViewW (k i))"
 unfolding wire_block_slot_def by assumption

lemma C_case_block_slot [wired]:
 assumes "A \<turnstile>\<^sub>C k" "A \<turnstile>\<^sub>C p"
   "A \<turnstile>\<^sub>C (\<lambda>i. f i (fst (the (slotViewW (k i)))) (snd (the (slotViewW (k i)))))"
 shows "A \<turnstile>\<^sub>C (\<lambda>i. case k i of Spent \<Rightarrow> p i | Saved r s \<Rightarrow> f i r s)"
 by (rule builds_change[OF C_if[OF C_none[OF C_slotViewW[OF assms(1)]] assms(2,3)]],
     rename_tac i, case_tac "k i") simp_all

lemma C_AdvanceB [wired]:
 "A \<turnstile>\<^sub>C e \<Longrightarrow> A \<turnstile>\<^sub>C z \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>i. AdvanceB (e i) (z i))"
 unfolding wire_decisionB_def decisionViewW.simps by wire

lemma C_DescendB [wired]:
 "A \<turnstile>\<^sub>C r \<Longrightarrow> A \<turnstile>\<^sub>C s \<Longrightarrow> A \<turnstile>\<^sub>C p \<Longrightarrow> A \<turnstile>\<^sub>C e \<Longrightarrow> A \<turnstile>\<^sub>C z \<Longrightarrow>
    A \<turnstile>\<^sub>C (\<lambda>i. DescendB (r i) (s i) (p i) (e i) (z i))"
 unfolding wire_decisionB_def decisionViewW.simps by wire

lemma C_decisionViewW [wired]: "A \<turnstile>\<^sub>C d \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>i. decisionViewW (d i))"
 unfolding wire_decisionB_def by assumption

abbreviation advanceArgsW where "advanceArgsW d \<equiv> leftW (the (decisionViewW d))"
abbreviation descendArgsW where "descendArgsW d \<equiv> rightW (the (decisionViewW d))"

lemma C_case_decisionB [wired]:
 assumes "A \<turnstile>\<^sub>C d" "A \<turnstile>\<^sub>C stop"
   "A \<turnstile>\<^sub>C (\<lambda>i. adv i (fst (advanceArgsW (d i))) (snd (advanceArgsW (d i))))"
   "A \<turnstile>\<^sub>C (\<lambda>i. sub i (fst (descendArgsW (d i)))
            (fst (snd (descendArgsW (d i))))
            (fst (snd (snd (descendArgsW (d i)))))
            (fst (snd (snd (snd (descendArgsW (d i))))))
            (snd (snd (snd (snd (descendArgsW (d i)))))))"
 shows "A \<turnstile>\<^sub>C (\<lambda>i. case d i of StopB \<Rightarrow> stop i | AdvanceB b z \<Rightarrow> adv i b z
                       | DescendB r s p b z \<Rightarrow> sub i r s p b z)"
proof -
 have run: "A \<turnstile>\<^sub>C (\<lambda>i. case decisionViewW (d i) of None \<Rightarrow> stop i | Some x \<Rightarrow>
                  (case x of Inl y \<Rightarrow> adv i (fst y) (snd y)
                  | Inr z \<Rightarrow> sub i (fst z) (fst (snd z)) (fst (snd (snd z)))
                         (fst (snd (snd (snd z)))) (snd (snd (snd (snd z))))))" by (wire assms)
 show ?thesis by (rule builds_change[OF run], rename_tac i, case_tac "d i") simp_all
qed

lemma C_as_frame [wired]:
 assumes r: "A \<turnstile>\<^sub>C r"
 shows "A \<turnstile>\<^sub>C (\<lambda>i. as_frame (r i))"
proof -
 have act: "A \<turnstile>\<^sub>C (\<lambda>i. case r i of RQuote \<Rightarrow> QuoteFrame | RItem d k w \<Rightarrow> ItemFrame w)" by (wire r)
 show ?thesis by (rule builds_change[OF act], rename_tac i, case_tac "r i") simp_all
qed

lemma C_stack_path [wired]:
 assumes slots: "A \<turnstile>\<^sub>C ks"
 shows "A \<turnstile>\<^sub>C (\<lambda>i. stack_path (ks i))"
proof -
 let ?one = "\<lambda>k. case k of Spent \<Rightarrow> [] | Saved r s \<Rightarrow> [as_frame r]"
 have one: "wire \<turnstile>\<^sub>C ?one" by wire
 have path: "stack_path js = rev (concat (map ?one js))" for js
   by (induction js) (auto split: block_slot.splits)
 show ?thesis unfolding path by (rule C_rev[OF C_concat[OF C_map[OF one slots]]])
qed

section \<open>Updating the sibling buffer\<close>

lemma C_flagsB [wired]: "A \<turnstile>\<^sub>C s \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>i. flagsB (s i))"
 unfolding wire_siblings_def wire_eqs by (rule builds_left)

lemma C_flushpackW [wired]: "A \<turnstile>\<^sub>C s \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>i. pack_blocks (flushB (s i)))"
 unfolding wire_siblings_def wire_eqs by (rule builds_right)

lemma C_markerW [wired]:
 assumes "A \<turnstile>\<^sub>C s"
 shows "A \<turnstile>\<^sub>C (\<lambda>i. batch_marker (pendingB (s i)))"
 using C_fst[OF C_flagsB[OF assms]] by (simp add: flagsB_def)

lemma C_seenB [wired]: "A \<turnstile>\<^sub>C s \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>i. seenB (s i))"
 by (drule C_flagsB, drule C_snd, drule C_fst) (simp add: flagsB_def)

lemma C_separated [wired]: "A \<turnstile>\<^sub>C s \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>i. separated (s i))"
 by (drule C_flagsB, drule C_snd, drule C_snd, drule C_fst) (simp add: flagsB_def)

lemma C_gapB [wired]: "A \<turnstile>\<^sub>C s \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>i. gapB (s i))"
 by (drule C_flagsB, drule C_snd, drule C_snd, drule C_snd) (simp add: flagsB_def)

lemma C_separatedB [wired]: "A \<turnstile>\<^sub>C s \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>i. separatedB (s i))"
 unfolding separatedB_def by wire

lemma pack_consW:
 "pack_blocks (b#bs) = Inl MoreT # pack_events (events b) @ pack_blocks bs"
 by (simp add: pack_blocks_def streamB_def pack_events_appendL)

lemma C_blankB [wired]:
 assumes src: "A \<turnstile>\<^sub>C s"
 shows "A \<turnstile>\<^sub>C (\<lambda>i. blankB (s i))"
proof -
 have out: "A \<turnstile>\<^sub>C (\<lambda>i. ((batch_marker (pendingB (s i)), seenB (s i),
                separated (s i), seenB (s i)), pack_blocks (flushB (s i))))" by (wire src)
 show ?thesis by (rule builds_change[OF out]) (simp add: wire_siblings_def flagsB_def blankB_def flushB_def split: option.splits batch.splits)
qed

lemma C_addB [wired]:
 assumes src: "A \<turnstile>\<^sub>C s" and block: "A \<turnstile>\<^sub>C v"
 shows "A \<turnstile>\<^sub>C (\<lambda>i. addB (s i) (v i))"
proof -
 have out: "A \<turnstile>\<^sub>C (\<lambda>i. ((None::nat option, True, separatedB (s i), False),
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
 "A \<turnstile>\<^sub>C s \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>i. previousItemsW (s i))"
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
 assumes args: "A \<turnstile>\<^sub>C s" "A \<turnstile>\<^sub>C d" "A \<turnstile>\<^sub>C k" "A \<turnstile>\<^sub>C child"
   and body: "A \<turnstile>\<^sub>C (\<lambda>i. pack_blocks (rev (flushB (child i))))"
 shows "A \<turnstile>\<^sub>C (\<lambda>i. addItem (s i) (d i) (k i) (child i))"
proof -
 have out: "A \<turnstile>\<^sub>C (\<lambda>i. extendListW (s i) (d i) (k i) (child i))"
   unfolding extendListW_def by (wire args body)
 show ?thesis by (rule builds_change[OF out]) (simp add: extendList_correctW wire_siblings_def)
qed

lemma C_addItem [wired]:
 "A \<turnstile>\<^sub>C s \<Longrightarrow> A \<turnstile>\<^sub>C d \<Longrightarrow> A \<turnstile>\<^sub>C k \<Longrightarrow> A \<turnstile>\<^sub>C child \<Longrightarrow>
    A \<turnstile>\<^sub>C (\<lambda>i. addItem (s i) (d i) (k i) (child i))"
 by (rule C_addItem_givenW) (assumption, assumption, assumption, assumption,
       rule C_pack_rev, rule C_flushpackW, assumption)

lemma C_Quote [wired]:
 assumes body: "A \<turnstile>\<^sub>C (\<lambda>i. pack_blocks (bs i))"
 shows "A \<turnstile>\<^sub>C (\<lambda>i. Quote (bs i))"
proof -
 have packed: "pack_events (events (Quote xs)) = Inl QuoteT # pack_blocks xs" for xs
   by (simp add: pack_blocks_def streamB_def)
 show ?thesis unfolding wire_block packed by (rule C_cons[OF C_const body])
qed

lemma C_resumeB [wired]:
 assumes args: "A \<turnstile>\<^sub>C r" "A \<turnstile>\<^sub>C s" "A \<turnstile>\<^sub>C c"
 shows "A \<turnstile>\<^sub>C (\<lambda>i. resumeB (r i) (s i) (c i))"
proof -
 have run: "A \<turnstile>\<^sub>C (\<lambda>i. case c i of Cursor child ds xs \<Rightarrow>
     (case r i of RQuote \<Rightarrow> Cursor (addB (s i) (Some (Quote (rev (flushB child))))) ds xs
      | RItem d k w \<Rightarrow> Cursor (addItem (s i) d k child) ds xs))" by (wire args)
 show ?thesis
   apply (rule builds_change[OF run])
   subgoal for i by (cases "c i"; cases "r i") simp_all
   done
qed

section \<open>A structured representation of the live block machine\<close>

definition machineViewW where
 "machineViewW b = (modeB b, active_fuel b, firstB b, currentB b, callsB b)"

instantiation block_machine :: coded
begin
definition wire_block_machine where "wire b = wire (machineViewW b)"
instance ..
end

lemma wire_machine [simp]:
 "wire (InvokeB n fl e c ks) = wire (Some e,n,fl,c,ks)"
 "wire (YieldB n c ks) = wire (None::bool option,n,None::line option,c,ks)"
 by (simp_all add: wire_block_machine_def machineViewW_def)

lemma C_machineViewW [wired]:
 "A \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. machineViewW (f s))"
 unfolding wire_block_machine_def by assumption

lemma C_InvokeB [wired]:
 "A \<turnstile>\<^sub>C n \<Longrightarrow> A \<turnstile>\<^sub>C fl \<Longrightarrow> A \<turnstile>\<^sub>C e \<Longrightarrow> A \<turnstile>\<^sub>C c \<Longrightarrow> A \<turnstile>\<^sub>C ks \<Longrightarrow>
    A \<turnstile>\<^sub>C (\<lambda>s. InvokeB (n s) (fl s) (e s) (c s) (ks s))" by (simp only: wire_machine, wire)

lemma C_YieldB [wired]:
 "A \<turnstile>\<^sub>C n \<Longrightarrow> A \<turnstile>\<^sub>C c \<Longrightarrow> A \<turnstile>\<^sub>C ks \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. YieldB (n s) (c s) (ks s))" by (simp only: wire_machine, wire)

lemma C_modeB [wired]:
 "A \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. modeB (f s))"
 using C_fst[OF C_machineViewW] by (simp add: machineViewW_def)

lemma C_active_fuel [wired]:
 "A \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. active_fuel (f s))"
 using C_fst[OF C_snd[OF C_machineViewW]] by (simp add: machineViewW_def)

lemma C_firstB [wired]:
 "A \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. firstB (f s))"
 using C_fst[OF C_snd[OF C_snd[OF C_machineViewW]]] by (simp add: machineViewW_def)

lemma C_currentB [wired]:
 "A \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. currentB (f s))"
 using C_fst[OF C_snd[OF C_snd[OF C_snd[OF C_machineViewW]]]] by (simp add: machineViewW_def)

lemma C_callsB [wired]:
 "A \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. callsB (f s))"
 using C_snd[OF C_snd[OF C_snd[OF C_snd[OF C_machineViewW]]]] by (simp add: machineViewW_def)

lemma C_case_machineW [wired]:
 assumes "A \<turnstile>\<^sub>C f"
     "A \<turnstile>\<^sub>C (\<lambda>s. i s (active_fuel (f s)) (firstB (f s)) (the (modeB (f s))) (currentB (f s)) (callsB (f s)))"
     "A \<turnstile>\<^sub>C (\<lambda>s. y s (active_fuel (f s)) (currentB (f s)) (callsB (f s)))"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. case f s of InvokeB n fl e c ks \<Rightarrow> i s n fl e c ks | YieldB n c ks \<Rightarrow> y s n c ks)"
 by (rule builds_change[OF C_if[OF C_none[OF C_modeB[OF assms(1)]] assms(3) assms(2)]],
     rename_tac s, case_tac "f s") simp_all

section \<open>Fields of a block tape\<close>

type_synonym siblingFlagsW = "nat option \<times> bool \<times> bool \<times> bool"
type_synonym bcellViewW = "bool option option \<times> siblingFlagsW option \<times> return_kind option option \<times>
                            (tagB + nat option) option \<times> nat option option \<times> nat option"

fun cellViewW :: "bcell \<Rightarrow> bcellViewW" where
 "cellViewW DotC = (None,None,None,None,None,None)"
| "cellViewW (ModeC m) = (Some m,None,None,None,None,None)"
| "cellViewW (FlagC f) = (None,Some f,None,None,None,None)"
| "cellViewW (RetC r) = (None,None,Some r,None,None,None)"
| "cellViewW (BlockC b) = (None,None,None,Some b,None,None)"
| "cellViewW (DataC a) = (None,None,None,None,Some a,None)"
| "cellViewW (GlyphC x) = (None,None,None,None,None,Some x)"

instantiation bcell :: coded
begin
definition wire_bcell where "wire c = wire (cellViewW c)"
instance ..
end

lemma inj_wire_bcell: "inj (wire :: bcell \<Rightarrow> datumL)"
proof -
 have i: "inj (wire :: bcellViewW \<Rightarrow> datumL)"
   by (intro inj_pairW inj_optionW inj_choiceW inj_wire_nat inj_boolW inj_wire_return inj_wire_tagB)
 show ?thesis
   by (rule injI, unfold wire_bcell_def inj_eq[OF i], rename_tac x y, case_tac x; case_tac y) simp_all
qed

lemma C_cellViewW [wired]: "A \<turnstile>\<^sub>C c \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. cellViewW (c s))"
 unfolding wire_bcell_def by assumption

lemma C_block_cellsW [wired]:
 "A \<turnstile>\<^sub>C m \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. ModeC (m s))"
 "A \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. FlagC (f s))"
 "A \<turnstile>\<^sub>C r \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. RetC (r s))"
 "A \<turnstile>\<^sub>C b \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. BlockC (b s))"
 "A \<turnstile>\<^sub>C a \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. DataC (a s))"
 "A \<turnstile>\<^sub>C x \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. GlyphC (x s))"
 unfolding wire_bcell_def cellViewW.simps by wire+

lemma C_fieldB [wired]:
 "wire \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. fieldB f (xs s))"
 unfolding fieldB_def comp_def by wire

lemma C_unaryB [wired]: "A \<turnstile>\<^sub>C n \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. unaryB (n s))"
 unfolding unaryB_def by wire

lemma C_rows_code [wired]:
 "A \<turnstile>\<^sub>C rows \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. rows_code (rows s))"
proof -
 have eq: "rows_code rs = concat (map (\<lambda>x. Some DotC # fieldB GlyphC x) rs) @ [None]" for rs
   by (induction rs) simp_all
 show "A \<turnstile>\<^sub>C rows \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. rows_code (rows s))" unfolding eq by wire
qed

lemma C_line_code [wired]:
 "A \<turnstile>\<^sub>C l \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. line_code (l s))"
proof -
 have eq: "line_code x = (case x of None \<Rightarrow> [None]
        | Some y \<Rightarrow> Some DotC # unaryB (column y) @ fieldB GlyphC (content y))" for x
   by (cases x) simp_all
 show "A \<turnstile>\<^sub>C l \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. line_code (l s))" unfolding eq by wire
qed

lemma C_siblings_code [wired]:
 assumes h: "A \<turnstile>\<^sub>C y"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. siblings_code (y s))"
proof -
 have fields: "A \<turnstile>\<^sub>C (\<lambda>s. (flagsB (y s),pack_blocks (flushB (y s))))"
   using h unfolding wire_siblings_def .
 have f: "A \<turnstile>\<^sub>C (\<lambda>s. flagsB (y s))" using C_fst[OF fields] by simp
 have b: "A \<turnstile>\<^sub>C (\<lambda>s. pack_blocks (flushB (y s)))" using C_snd[OF fields] by simp
 show ?thesis unfolding siblings_code_def by (wire f b)
qed

lemma C_slots_code [wired]:
 "A \<turnstile>\<^sub>C ks \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. slots_code (ks s))"
proof -
 let ?slot = "\<lambda>k. case k of Spent \<Rightarrow> [Some (RetC None)]
                       | Saved r y \<Rightarrow> Some (RetC (Some r)) # siblings_code y"
 have eq: "slots_code js = concat (map ?slot js) @ [None]" for js
   by (induction js rule: slots_code.induct) simp_all
 show "A \<turnstile>\<^sub>C ks \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. slots_code (ks s))" unfolding eq by wire
qed

lemma C_cursor_code [wired]:
 "A \<turnstile>\<^sub>C c \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. cursor_code (c s))"
proof -
 have eq: "cursor_code u = (case u of Cursor y ds rows \<Rightarrow>
             siblings_code y @ fieldB DataC (encode_refs ds) @ rows_code rows)" for u
   by (cases u) simp
 show "A \<turnstile>\<^sub>C c \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. cursor_code (c s))" unfolding eq by wire
qed

lemma C_machine_code [wired]:
 "A \<turnstile>\<^sub>C b \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. machine_code (b s))"
 unfolding machine_code_def by wire

section \<open>Reading the delimited block state\<close>

text \<open>An empty group terminates the rows. Each nonempty row starts
with a dot so that even an empty source line remains distinguishable.
The remaining cells split at return markers, including consecutive
spent slots. No recursive syntax trees need to be expanded here.\<close>

type_synonym packedSiblingsW = "siblingFlagsW \<times> (tagB + nat option) list"
type_synonym packedSlotW = "(return_kind \<times> packedSiblingsW) option"

abbreviation flagAtW where "flagAtW c \<equiv> the (fst (snd (cellViewW c)))"
abbreviation returnAtW where "returnAtW c \<equiv> fst (snd (snd (cellViewW c)))"
abbreviation blockAtW where "blockAtW c \<equiv> the (fst (snd (snd (snd (cellViewW c)))))"
abbreviation dataAtW where "dataAtW c \<equiv> the (fst (snd (snd (snd (snd (cellViewW c))))))"
abbreviation glyphAtW where "glyphAtW c \<equiv> the (snd (snd (snd (snd (snd (cellViewW c))))))"

definition decodeSiblingsW :: "bcell list \<Rightarrow> packedSiblingsW" where
 "decodeSiblingsW xs = (flagAtW (hd xs),map (\<lambda>c. blockAtW c) (tl xs))"

definition slotSepW :: "bcell \<Rightarrow> bword" where
 "slotSepW c = (if returnAtW c = None then [Some c] else [None, Some c])"

definition decodeSlotW :: "bcell list \<Rightarrow> packedSlotW" where
 "decodeSlotW xs = map_option (\<lambda>r. (r,decodeSiblingsW (tl xs))) (the (returnAtW (hd xs)))"

definition decodeSlotsW where
 "decodeSlotsW ws = map decodeSlotW (tl (groupsW (concat (map slotSepW (concat ws)))))"

definition decodeRowsW where
 "decodeRowsW ws = map (\<lambda>xs. map (\<lambda>c. glyphAtW c) (tl xs)) (takeWhile (\<lambda>xs. xs\<noteq>[]) ws)"

definition decodeCursorW where
 "decodeCursorW ws =
    (decodeSiblingsW (hd ws), unpack_refs (map (\<lambda>c. dataAtW c) (hd (tl ws))),
       decodeRowsW (tl (tl ws)))"

definition decodeBlockW where
 "decodeBlockW word =
   (let fields = groupsW word; first = hd fields; rest = tl fields; l = hd rest;
        line = (if l=[] then None else
                 Some (Line (length (tl l)) (map (\<lambda>c. glyphAtW c) (hd (tl rest)))));
        cur = (if l=[] then tl rest else tl (tl rest))
    in (the (fst (cellViewW (hd first))),length (tl first),line,decodeCursorW cur,
        decodeSlotsW (dropWhile (\<lambda>xs. xs \<noteq> []) (tl (tl cur)))))"

lemma C_decodeSiblingsW [wired]:
 "A \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. decodeSiblingsW (f s))"
 unfolding decodeSiblingsW_def by wire
lemma C_decodeSlotW [wired]:
 "A \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. decodeSlotW (f s))"
 unfolding decodeSlotW_def by wire
lemma C_decodeSlotsW [wired]:
 "A \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. decodeSlotsW (f s))"
 unfolding decodeSlotsW_def slotSepW_def[abs_def] by wire
lemma C_decodeRowsW [wired]:
 "A \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. decodeRowsW (f s))"
 unfolding decodeRowsW_def by wire
lemma C_decodeCursorW [wired]:
 "A \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. decodeCursorW (f s))"
 unfolding decodeCursorW_def by wire
lemma C_decodeBlockW [wired]:
 "A \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. decodeBlockW (f s))"
 unfolding decodeBlockW_def by wire

subsection \<open>Fields and row boundary\<close>

lemma groups_fieldW:
 "groupsW (fieldB f xs @ w) = map f xs # groupsW w"
 unfolding fieldB_def by (simp only: map_map[symmetric] append_assoc append_Cons append_Nil groupsW_delimiter)

lemma groups_unaryW:
 "groupsW (unaryB n @ w) = replicate n DotC # groupsW w"
 using groupsW_delimiter[where ys="replicate n DotC" and zs=w] by (simp add: unaryB_def)

lemma groups_headW:
 "groupsW (Some c # xs) = (c # hd (groupsW xs)) # tl (groupsW xs)"
 using groupsW_prepend[of "[c]" xs] by simp

lemma groups_sibW:
 "groupsW (siblings_code s @ w) =
   (FlagC (flagsB s) # map BlockC (pack_blocks (flushB s))) # groupsW w"
 by (simp only: siblings_code_def append_Cons groups_headW groups_fieldW list.sel)

lemma groups_rowW:
 "groupsW (rows_code (x#xs) @ w) = (DotC # map GlyphC x) # groupsW (rows_code xs @ w)"
 by (simp only: rows_code.simps(2) append_assoc append_Cons groups_headW groups_fieldW list.sel)

lemma rows_partsW:
 "decodeRowsW (groupsW (rows_code xs @ w)) = xs"
 "dropWhile (\<lambda>ys. ys \<noteq> []) (groupsW (rows_code xs @ w)) = [] # groupsW w"
proof (induction xs)
 case Nil
 show "decodeRowsW (groupsW (rows_code [] @ w)) = []" by (simp add: decodeRowsW_def)
 show "dropWhile (\<lambda>ys. ys \<noteq> []) (groupsW (rows_code [] @ w)) = [] # groupsW w" by simp
next
 case (Cons x xs)
 show "decodeRowsW (groupsW (rows_code (x#xs) @ w)) = x#xs"
   unfolding groups_rowW using Cons.IH(1) by (simp add: decodeRowsW_def comp_def)
 show "dropWhile (\<lambda>ys. ys \<noteq> []) (groupsW (rows_code (x#xs) @ w)) = [] # groupsW w"
   unfolding groups_rowW by (simp only: dropWhile.simps list.distinct not_False_eq_True if_True Cons.IH)
qed

subsection \<open>Return slots\<close>

fun slotCellsW where
 "slotCellsW Spent = [RetC None]"
| "slotCellsW (Saved r s) =
     RetC (Some r) # FlagC (flagsB s) # map BlockC (pack_blocks (flushB s))"

abbreviation slotRowsW where
 "slotRowsW ks \<equiv> concat (map slotSepW (concat (groupsW (slots_code ks @ [None]))))"

lemma slotRowsW_spent:
 "slotRowsW (Spent#ks) = None # Some (RetC None) # slotRowsW ks"
proof -
 let ?g = "groupsW (slots_code ks @ [None])"
 have eq: "concat ((RetC None # hd ?g) # tl ?g) = RetC None # concat ?g"
    using groupsW_nonempty[of "slots_code ks @ [None]"] by (cases ?g) simp_all
 show ?thesis unfolding slots_code.simps(2) append_Cons groups_headW eq
   by (simp add: slotSepW_def)
qed

lemma slotRowsW_saved:
 "slotRowsW (Saved r s#ks) = None # map Some (slotCellsW (Saved r s)) @ slotRowsW ks"
proof -
 have cells: "concat (map slotSepW (map BlockC xs)) = map Some (map BlockC xs)" for xs
   by (induction xs) (simp_all add: slotSepW_def)
 show ?thesis
   by (simp only: slots_code.simps(3) append_Cons append_assoc groups_headW groups_sibW list.sel
         concat.simps map_append concat_append list.map cells slotCellsW.simps)
      (simp add: slotSepW_def)
qed

lemma read_slotRowsW:
 "groupsW (slotRowsW ks) = [] # map slotCellsW ks"
proof (induction ks rule: slots_code.induct)
 case 1 then show ?case by simp
next
 case (2 ks) show ?case unfolding slotRowsW_spent by (simp only: groupsW_simps "2.IH" groupStepW.simps list.map slotCellsW.simps)
next
 case (3 r s ks) show ?case unfolding slotRowsW_saved
   by (simp only: groupsW_simps groupsW_prepend "3.IH" list.sel append_Nil2 list.map)
qed

lemma decode_sibW:
 "decodeSiblingsW (FlagC (flagsB s) # map BlockC (pack_blocks (flushB s))) =
    (flagsB s, pack_blocks (flushB s))" by (simp add: decodeSiblingsW_def comp_def)

lemma decode_slotW:
 "wire (decodeSlotW (slotCellsW k)) = wire k"
 by (cases k) (simp_all add: decodeSlotW_def decode_sibW wire_siblings_def)

lemma decode_slotsW:
 "wire (decodeSlotsW ([] # groupsW (slots_code ks @ [None]))) = wire ks"
proof -
 have h: "wire (map decodeSlotW (map slotCellsW ks)) = wire ks"
   by (induction ks) (simp_all add: decode_slotW)
 show ?thesis unfolding decodeSlotsW_def
   by (simp only: concat.simps append_Nil read_slotRowsW list.sel h)
qed

subsection \<open>The complete decoder\<close>

lemma decode_cursorW:
 "wire (decodeCursorW (groupsW (cursor_code c @ w))) = wire c"
 "dropWhile (\<lambda>xs. xs \<noteq> []) (tl (tl (groupsW (cursor_code c @ w)))) = [] # groupsW w"
proof -
 obtain s ds xs where c: "c = Cursor s ds xs" by (cases c) simp
 show "wire (decodeCursorW (groupsW (cursor_code c @ w))) = wire c"
   unfolding c cursor_code.simps decodeCursorW_def append_assoc groups_sibW groups_fieldW
   by (simp add: decode_sibW comp_def rows_partsW wire_siblings_def)
 show "dropWhile (\<lambda>xs. xs \<noteq> []) (tl (tl (groupsW (cursor_code c @ w)))) = [] # groupsW w"
   by (simp only: c cursor_code.simps append_assoc groups_sibW groups_fieldW list.sel rows_partsW)
qed

lemma machine_groupsW:
 "groupsW (machine_code b) = (ModeC (modeB b) # replicate (active_fuel b) DotC) #
    groupsW (line_code (firstB b) @ cursor_code (currentB b) @ slots_code (callsB b) @ [None])"
 by (simp only: machine_code_def groups_headW groups_unaryW list.sel)

lemma line_groupsW:
 "groupsW (line_code None @ w) = [] # groupsW w"
 "groupsW (line_code (Some l) @ w) =
   (DotC # replicate (column l) DotC) # map GlyphC (content l) # groupsW w"
 by (simp_all only: line_code.simps append_Cons append_Nil groupsW_simps(2) groups_headW
       append_assoc groups_unaryW groups_fieldW list.sel)

lemma decodeBlockW_correct: "wire (decodeBlockW (machine_code b)) = wire b"
proof -
 have result: "wire b = wire (modeB b,active_fuel b,firstB b,currentB b,callsB b)"
   unfolding wire_block_machine_def machineViewW_def ..
 have line: "Line (column l) (content l) = l" for l by (cases l) simp
 show ?thesis
   by (subst result, cases "firstB b")
     (simp_all only: decodeBlockW_def machine_groupsW Let_def line_groupsW list.sel fst_conv snd_conv
        list.distinct simp_thms if_True if_False length_replicate cellViewW.simps option.sel
        decode_cursorW(2) map_map comp_def id_def[symmetric] list.map_id line wire_eqs
        decode_slotsW decode_cursorW(1))
qed

section \<open>Crossing the finite-alphabet boundary\<close>

lemma builds_blockInputW:
 "(blockDomainL t) \<turnstile>\<^sub>L (blockInputL t) \<longmapsto> wire"
proof -
 have cvt: "(\<lambda>c. c \<in> machine_alphabet t) \<turnstile>\<^sub>L (symbolL (machine_alphabet t)) \<longmapsto> wire"
   by (rule builds_finite[OF machine_alphabet_finite inj_symbolL[OF machine_alphabet_finite]])
 have raw: "(blockDomainL t) \<turnstile>\<^sub>L (blockInputL t) \<longmapsto> (\<lambda>b. wire (machine_code b))"
   unfolding wire_list_def
   by (rule builds_listL[OF builds_id cvt]) (auto dest: block_input_validL)
 have decode: "(blockDomainL t) \<turnstile>\<^sub>L (blockInputL t) \<longmapsto> (\<lambda>b. wire (decodeBlockW (machine_code b)))"
   by (rule builds_seq[where f=machine_code, OF raw C_decodeBlockW[OF C_id]]) simp
 show ?thesis by (rule builds_change[OF decode]) (simp add: decodeBlockW_correct)
qed

lemma builds_blockOutputW:
 "(blockDomainL t) \<turnstile>\<^sub>L wire \<longmapsto> (blockInputL t)"
proof -
 have cvt: "(\<lambda>c. c \<in> machine_alphabet t) \<turnstile>\<^sub>L wire \<longmapsto> (symbolL (machine_alphabet t))"
   by (rule builds_finite[OF machine_alphabet_finite inj_on_subset[OF inj_optionW[OF inj_wire_bcell]]]) simp
 have raw: "(blockDomainL t) \<turnstile>\<^sub>L wire \<longmapsto> (\<lambda>b. listL wire (machine_code b))"
   by (rule builds_weaken[OF C_machine_code[OF C_id, unfolded wire_list_def]]) simp
 show ?thesis by (rule builds_listL[OF raw cvt]) (auto dest: block_input_validL)
qed

lemma active_nextW:
 assumes a: "activeBlockL t b"
 shows "blockDomainL t (the (block_step t b))"
proof -
 obtain xs w where r: "word_at t (word_start xs) w (BlockStore (machine_code b))"
   using a unfolding activeBlockL_def blockDomainL_def reachableL_def by blast
 obtain c where c: "block_step t b = Some c" using a unfolding activeBlockL_def by blast
 have step: "word_step t (BlockStore (machine_code b)) = Some ([], BlockStore (machine_code c))"
    by (simp add: c)
 show ?thesis unfolding blockDomainL_def reachableL_def c option.sel
   using word_extendL[OF r step] by blast
qed

theorem builds_active_stepW:
 assumes h: "(activeBlockL t) \<turnstile>\<^sub>L wire \<longmapsto> (\<lambda>b. wire (the (block_step t b)))"
 shows "(activeBlockL t) \<turnstile>\<^sub>L (blockInputL t) \<longmapsto> (activeResultL t)"
proof -
 have dec: "(activeBlockL t) \<turnstile>\<^sub>L (blockInputL t) \<longmapsto> wire"
   by (rule builds_weaken[OF builds_blockInputW]) (simp add: activeBlockL_def)
 have step: "(activeBlockL t) \<turnstile>\<^sub>L (blockInputL t) \<longmapsto> (\<lambda>b. wire (the (block_step t b)))"
   by (rule builds_seq[where f="\<lambda>b. b", OF dec h]) simp
 show ?thesis
   by (rule builds_seq[where f="\<lambda>b. the (block_step t b)", OF step builds_blockOutputW active_nextW])
qed

theorem builds_activeW:
 assumes step: "wire \<turnstile>\<^sub>C (\<lambda>b. block_step t b)"
 shows "(activeBlockL t) \<turnstile>\<^sub>L (blockInputL t) \<longmapsto> (activeResultL t)"
 by (rule builds_active_stepW[OF builds_weaken[OF C_the[OF step]]]) simp

end
