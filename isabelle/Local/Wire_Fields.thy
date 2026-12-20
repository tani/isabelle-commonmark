theory Wire_Fields
imports Wire_Tag
begin

section \<open>Locating a complete packed block\<close>

type_synonym fieldCellW = "tagB + nat option"
type_synonym fieldWordW = "fieldCellW list"

lemma C_blockArityL [wired]:
 assumes cell: "C A x"
 shows "C A (\<lambda>s. blockArityL (x s))"
proof -
 let ?a = "\<lambda>u::fieldCellW. case u of Inr v \<Rightarrow> (case v of None \<Rightarrow> (0::nat) | Some _ \<Rightarrow> 1)
    | Inl t \<Rightarrow> (case t of ParaT \<Rightarrow> 1 | HeadT _ \<Rightarrow> 1 | RuleT \<Rightarrow> 0 | CodeT \<Rightarrow> 2 | RawT \<Rightarrow> 1
       | QuoteT \<Rightarrow> 1 | ListT _ _ \<Rightarrow> 1 | MoreT \<Rightarrow> 2 | EndT \<Rightarrow> 0 | LetterT _ \<Rightarrow> 1)"
 have calc: "C A (\<lambda>s. ?a (x s))" by (wire cell)
 have eq: "?a u = blockArityL u" for u
   by (cases u) (auto split: tagB.splits option.splits)
 show ?thesis by (rule builds_change[OF calc]) (simp only: eq)
qed

lemma field_arity_boundW: "blockArityL u \<le> 2"
 by (cases u; rename_tac x; case_tac x) simp_all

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
 shows "costL (wire z) \<le> costL (wire u) + 6"
proof -
 obtain xs h n where u: "u=(xs,h,n)" by (cases u) auto
 obtain c cs where xs: "xs=c#cs" using step by (cases xs) (auto simp: countStepW_def Let_def u)
 have z: "z = (cs,h-1 + blockArityL c,Suc n)"
    using step by (auto simp: countStepW_def Let_def u xs split: if_splits)
 have bound: "costL (wire (h-1 + blockArityL c)) \<le> costL (wire h) + 4"
    using field_arity_boundW[of c] by (simp add: wire_nat_def widthTree_cost; arith)
 show ?thesis using bound by (simp add: u xs z; arith)
qed

lemma C_fieldLengthW [wired]:
 assumes src: "C A xs" and h: "C A h" and n: "C A n"
 shows "C A (\<lambda>s. fieldLengthW (xs s) (h s) (n s))"
proof -
 let ?f = "\<lambda>s. fieldLengthW (fst s) (fst (snd s)) (snd (snd s))"
 have step: "C wire countStepW" unfolding countStepW_def by wire
 have loop: "C wire ?f"
   apply (rule C_tail_list[OF step _ _ count_growthW])
   subgoal for u by (cases "fst u") (auto simp: countStepW_def Let_def)
   subgoal for u z by (cases "fst u") (auto simp: countStepW_def Let_def split: if_splits)
   by assumption
 show ?thesis using C_comp[OF C_pair[OF src C_pair[OF h n]] loop] by simp
qed

definition fieldCutW where
 "fieldCutW xs = (let n = fieldLengthW xs 1 0 in (take n xs,drop n xs))"

lemma C_fieldCutW [wired]:
 "C A f \<Longrightarrow> C A (\<lambda>s. fieldCutW (f s))" unfolding fieldCutW_def by wire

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

theorem C_pack_items_split:
 assumes packed: "C A (\<lambda>s. pack_blocks (Listing (k s) (t s) (items s) # bs s))"
 shows "C A (\<lambda>s. (k s,t s,pack_events (chunks (map streamB (items s))),pack_blocks (bs s)))"
proof -
 let ?word = "\<lambda>s. pack_blocks (Listing (k s) (t s) (items s) # bs s)"
 let ?data = "\<lambda>s. snd (snd (tagView (leftW (hd (tl (?word s))))))"
 have get: "C A (\<lambda>s. (fst (?data s),snd (?data s),fieldCutW (tl (tl (?word s)))))"
   by (wire packed)
 show ?thesis by (rule builds_change[OF get])
   (simp add: pack_listHeadW leftW_def fieldCut_splitW[OF field_itemsW])
qed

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
 shows "costL (wire v) \<le> costL (wire u) + 0"
proof -
 obtain c n a b ys where u: "u=(c # a @ b,Suc n,ys)" and v: "v=(b,n,c # a @ ys)"
   using step by (elim flip_consW)
 show ?thesis using listL_append_cost[of wire a b] listL_append_cost[of wire a ys]
    by (simp add: u v wire_list_def; arith)
qed

lemma C_flipFuelW [wired]:
 assumes n: "C A n" and xs: "C A xs" and ys: "C A ys"
 shows "C A (\<lambda>s. flipFuelW (n s) (xs s) (ys s))"
proof -
 let ?f = "\<lambda>s. flipFuelW (fst (snd s)) (fst s) (snd (snd s))"
 have step: "C wire flipStepW" unfolding flipStepW_def by wire
 have loop: "C wire ?f"
   apply (rule C_tail_list[OF step _ _ flip_sizeW])
   subgoal for u by (cases "fst (snd u)") (auto simp: flipStepW_def Let_def)
   subgoal for u z by (elim flip_consW) simp
   by assumption
 show ?thesis using C_comp[OF C_pair[OF xs C_pair[OF n ys]] loop] by simp
qed

lemma fields_nilW: "pack_blocks [] = [Inl EndT]"
 by (simp add: pack_blocks_def streamB_def)

lemma fields_consW:
 "pack_blocks (b#bs) = Inl MoreT # pack_events (events b) @ pack_blocks bs"
 by (simp add: pack_blocks_def streamB_def pack_events_appendL)

lemma fields_nonemptyW: "pack_blocks bs \<noteq> []"
 by (cases bs) (simp_all add: fields_nilW fields_consW)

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
 assumes src: "C A (\<lambda>s. pack_blocks (bs s))"
 shows "C A (\<lambda>s. pack_blocks (rev (bs s)))"
proof -
 have run: "C A (\<lambda>s. flipFuelW (length (pack_blocks (bs s))) (pack_blocks (bs s)) (pack_blocks []))"
   by (rule C_flipFuelW[OF C_length[OF src] src C_const])
 show ?thesis by (rule builds_change[OF run]) (simp add: flip_blocksW)
qed

end
