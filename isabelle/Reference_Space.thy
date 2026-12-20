theory Reference_Space
imports Space_Analysis
begin

section \<open>Reference payloads and the consumed input\<close>

text \<open>The tables are fixed for a run. The constant below pays for the largest
entity expansion and for one entire case-folded label, including its record
marker. This second charge is needed for shortcut references, whose label
is read from the opener rather than from the closing suffix.\<close>

primrec dict_width :: "dictionary \<Rightarrow> nat" where
 "dict_width Vacant = 0"
| "dict_width (Branch l a b v r) = max (length v) (max (dict_width l) (dict_width r))"

definition refK :: "tables \<Rightarrow> nat" where
 "refK t = Suc (dict_width (entities t) + 2 * (Suc (dict_width (folding t)) * 999))"

lemma refK_pos: "1 \<le> refK t"
 by (simp add: refK_def)

lemma ref_dict_width: "lookupD d k = Some v \<Longrightarrow> length v \<le> dict_width d"
 by (induction d) (auto split: if_splits)

definition ref_tail :: "glyphs \<Rightarrow> glyphs \<Rightarrow> bool" where
 "ref_tail xs ys = (\<exists>p. xs = p @ ys)"

lemma ref_tail_refl [simp]: "ref_tail xs xs"
 by (simp add: ref_tail_def)

lemma ref_tail_trans:
 "ref_tail xs ys \<Longrightarrow> ref_tail ys zs \<Longrightarrow> ref_tail xs zs"
 unfolding ref_tail_def by (metis append_assoc)

lemma ref_tail_len: "ref_tail xs ys \<Longrightarrow> length ys \<le> length xs"
 by (auto simp: ref_tail_def)

lemma ref_tail_head: "ref_tail xs ys \<Longrightarrow> ref_tail (c#xs) ys"
 unfolding ref_tail_def by (metis append_Cons)

lemma ref_tail_tl [simp]: "ref_tail xs (tl xs)"
 by (cases xs) (auto intro: ref_tail_head)

lemma ref_tail_drop [simp]: "ref_tail xs (drop n xs)"
 unfolding ref_tail_def by (rule exI[of _ "take n xs"]) simp

lemma ref_tail_dwhile [simp]: "ref_tail xs (dropWhile P xs)"
 unfolding ref_tail_def by (rule exI[of _ "takeWhile P xs"]) simp

lemma ref_tail_gap: "ref_tail xs (gap xs)"
 unfolding gap_def Let_def
 by (cases "at0 (dropWhile horizontal xs)=lf")
    (auto intro!: ref_tail_trans[OF ref_tail_dwhile ref_tail_trans[OF ref_tail_tl ref_tail_dwhile]])

lemma numeric_ref:
 "numeric b n xs = Some (v,ys) \<Longrightarrow> ref_tail xs ys \<and> length v=1"
 unfolding numeric_def Let_def
 by (auto split: if_splits intro: ref_tail_trans[OF ref_tail_drop ref_tail_tl])

lemma entity_space:
 assumes h: "entity t xs = Some (v,ys)"
 shows "(\<exists>p. xs=p@ys) \<and> length v \<le> refK t"
proof -
 have "ref_tail xs ys \<and> length v \<le> refK t"
 proof (cases "at0 xs=35")
  case True
  have "ref_tail xs ys \<and> length v=1"
   using h True unfolding entity_def
   by (auto split: if_splits dest!: numeric_ref intro: ref_tail_trans[OF ref_tail_drop] ref_tail_trans[OF ref_tail_tl])
  then show ?thesis using refK_pos[of t] by simp
 next
  case False
  then show ?thesis using h unfolding entity_def Let_def
   by (auto split: if_splits dest!: ref_dict_width
          simp: refK_def intro: ref_tail_trans[OF ref_tail_drop ref_tail_tl])
 qed
 then show ?thesis unfolding ref_tail_def .
qed

lemma entity_suffix: "entity t xs = Some (v,ys) \<Longrightarrow> \<exists>zs. xs = zs @ ys"
 by (rule conjunct1[OF entity_space])
lemma entity_bound: "entity t xs = Some (v,ys) \<Longrightarrow> length v \<le> refK t"
 by (rule conjunct2[OF entity_space])

lemma decodeEsc_space:
 "length (decodeEsc n t xs acc) \<le> length acc + refK t * n"
proof (induction n arbitrary: xs acc)
 case 0
 show ?case by simp
next
 case (Suc n)
 show ?case
 proof (cases xs)
  case Nil
  then show ?thesis by simp
 next
  case (Cons c cs)
  have h1: "length (decodeEsc n t (tl cs) (at0 cs#acc)) \<le> length acc + refK t * Suc n"
    using Suc.IH[of "tl cs" "at0 cs#acc"] refK_pos[of t] by (simp; arith)
  have h2: "length (decodeEsc n t cs (c#acc)) \<le> length acc + refK t * Suc n"
    using Suc.IH[of cs "c#acc"] refK_pos[of t] by (simp; arith)
  have h3: "length (decodeEsc n t ys (rev v@acc)) \<le> length acc + refK t * Suc n"
    if "entity t cs = Some (v,ys)" for v ys
    using Suc.IH[of ys "rev v@acc"] entity_bound[OF that] by (simp; arith)
  show ?thesis unfolding Cons using h1 h2 h3
    by (auto split: if_splits option.splits prod.splits)
 qed
qed

lemma unescape_space: "length (unescape t xs) \<le> refK t * length xs"
 using decodeEsc_space[of "length xs" t xs "[]"] by (simp add: unescape_def)

lemma ref_casefold:
 "length (casefold t c) \<le> Suc (dict_width (folding t))"
 by (auto simp: casefold_def split: if_splits option.splits dest: ref_dict_width)

lemma ref_fold:
 "length (concat (map (casefold t) xs)) \<le> Suc (dict_width (folding t)) * length xs"
proof (induction xs)
 case Nil
 show ?case by simp
next
 case (Cons c cs)
 show ?case using Cons.IH ref_casefold[of t c] by (simp; arith)
qed

lemma ref_collapse:
 "length (collapse xs pending acc) \<le> length acc + 2 * length xs"
proof (induction xs arbitrary: pending acc)
 case Nil
 show ?case by simp
next
 case (Cons c cs)
 show ?case
  using Cons.IH[of "acc \<noteq> []" acc] Cons.IH[of False "c#(if pending then sp#acc else acc)"]
  by (cases pending; simp split: if_splits; arith)
qed

lemma ref_key:
 assumes "length raw \<le> 999"
 shows "Suc (length (collapse (concat (map (casefold t) raw)) False [])) \<le> refK t"
proof -
 have h: "length (concat (map (casefold t) raw)) \<le> Suc (dict_width (folding t)) * 999"
   by (rule order_trans[OF ref_fold mult_le_mono2[OF assms]])
 show ?thesis using h ref_collapse[of "concat (map (casefold t) raw)" False "[]"]
   unfolding refK_def by (simp only: list.size; arith)
qed

section \<open>Residual suffixes and amortized charges for targets\<close>

lemma ref_enclosed:
 assumes "enclosed xs stop banned title esc acc = Some (raw,ys)"
 shows "ref_tail xs ys \<and> Suc (length raw + length ys) = length xs + length acc"
 using assms
proof (induction xs arbitrary: esc acc)
 case Nil
 then show ?case by simp
next
 case (Cons c cs)
 have step: "ref_tail (c#cs) ys \<and> Suc (length raw + length ys) = length (c#cs) + length acc"
   if "enclosed cs stop banned title b (c#acc) = Some (raw,ys)" for b
   using Cons.IH[OF that] by (auto intro: ref_tail_head)
 show ?case using Cons.prems step[of False] step[of "c=slash"]
   by (simp only: enclosed.simps split: if_splits; auto simp: add_ac intro: ref_tail_head)
qed

lemma ref_balanced:
 assumes "balanced xs depth esc acc = Some (raw,ys)"
 shows "ref_tail xs ys \<and> length raw + length ys = length xs + length acc"
 using assms
proof (induction xs arbitrary: depth esc acc)
 case Nil
 then show ?case by (auto split: if_splits)
next
 case (Cons c cs)
 have step: "ref_tail (c#cs) ys \<and> length raw + length ys = length (c#cs) + length acc"
   if "balanced cs k b (c#acc) = Some (raw,ys)" for k b
   using Cons.IH[OF that] by (auto intro: ref_tail_head)
 show ?case using Cons.prems
 proof (cases "esc \<and> punct c")
  case True
  with Cons.prems have "balanced cs depth False (c#acc) = Some (raw,ys)" by simp
  then show ?thesis by (rule step)
 next
  case False
  then show ?thesis
  proof (cases "c \<le> 32 \<or> c=127 \<or> (c=41 \<and> depth=0)")
   case True
   with False Cons.prems show ?thesis by (auto split: if_splits simp: add_ac)
  next
   case False
   with Cons.prems \<open>\<not> (esc \<and> punct c)\<close>
   have "balanced cs (if c=40 then depth+1 else if c=41 then depth-1 else depth)
            (c=slash) (c#acc) = Some (raw,ys)" by simp
   then show ?thesis by (rule step)
  qed
 qed
qed

definition ref_cost :: "tables \<Rightarrow> glyphs \<Rightarrow> glyphs \<Rightarrow> nat \<Rightarrow> bool" where
 "ref_cost t xs ys m = (ref_tail xs ys \<and> m + refK t * length ys \<le> refK t * length xs)"

lemma ref_free: "ref_tail xs ys \<Longrightarrow> ref_cost t xs ys 0"
 by (simp add: ref_cost_def mult_le_mono2 ref_tail_len)

lemma ref_cost_add:
 assumes "ref_cost t xs ys n" "ref_cost t ys zs m"
 shows "ref_cost t xs zs (n+m)"
 using assms unfolding ref_cost_def
 by (intro conjI) (blast intro: ref_tail_trans, arith)

lemma ref_cost_before:
 "ref_tail xs ys \<Longrightarrow> ref_cost t ys zs m \<Longrightarrow> ref_cost t xs zs m"
 using ref_cost_add[OF ref_free, of xs ys t zs m] by simp

lemma ref_cost_after:
 "ref_cost t xs ys m \<Longrightarrow> ref_tail ys zs \<Longrightarrow> ref_cost t xs zs m"
 using ref_cost_add[OF _ ref_free, of t xs ys m zs] by simp

lemma label_space:
 assumes h: "label t xs = Some (k,ys)"
 shows "ref_cost t xs ys (Suc (length k)) \<and> Suc (length k) \<le> refK t"
proof -
 obtain raw where r: "enclosed (tl xs) 93 [91] False False [] = Some (raw,ys)"
   "length raw \<le> 999" "k = collapse (concat (map (casefold t) raw)) False []"
   using h by (auto simp: label_def guardP_def Let_def Option.bind_eq_Some_conv
                   split: if_splits)
 have b: "Suc (length k) \<le> refK t" unfolding r(3) by (rule ref_key[OF r(2)])
 have s: "ref_tail xs ys" by (rule ref_tail_trans[OF ref_tail_tl conjunct1[OF ref_enclosed[OF r(1)]]])
 have l: "Suc (length ys) \<le> length xs" using ref_enclosed[OF r(1)] by (simp; arith)
 have "refK t * Suc (length ys) \<le> refK t * length xs" by (rule mult_le_mono2[OF l])
 with s b show ?thesis unfolding ref_cost_def by (simp; arith)
qed

lemma raw_cost:
 assumes "ref_tail xs ys" "length raw + length ys \<le> length xs"
 shows "ref_cost t xs ys (length (unescape t raw))"
proof -
 have "refK t * (length raw + length ys) \<le> refK t * length xs"
   by (rule mult_le_mono2[OF assms(2)])
 then show ?thesis using unescape_space[of t raw] assms(1)
   by (simp add: ref_cost_def distrib_left; arith)
qed

lemma enclosed_cost:
 assumes e: "enclosed (tl xs) stop banned title False [] = Some (raw,ys)"
 shows "ref_cost t xs ys (length (unescape t raw))"
proof (rule raw_cost)
 show "ref_tail xs ys" by (rule ref_tail_trans[OF ref_tail_tl conjunct1[OF ref_enclosed[OF e]]])
 show "length raw + length ys \<le> length xs" using ref_enclosed[OF e] by (simp; arith)
qed

lemma destination_space:
 assumes h: "destination t xs = Some (url,ys)"
 shows "ref_cost t xs ys (length url)"
proof -
 obtain raw where r: "(if at0 xs=60 then enclosed (tl xs) 62 [60,lf] False False []
     else balanced xs 0 False []) = Some (raw,ys)" "url=unescape t raw"
   using h unfolding destination_def by (auto simp: Option.bind_eq_Some_conv split: if_splits)
 show ?thesis
 proof (cases "at0 xs=60")
  case True
  then show ?thesis using r by (auto intro: enclosed_cost)
 next
  case False
  with r have "balanced xs 0 False []=Some (raw,ys)" by simp
  from ref_balanced[OF this] show ?thesis unfolding r(2) by (auto intro: raw_cost)
 qed
qed

lemma finish_tail:
 "finish e xs = Some ys \<Longrightarrow> ref_tail xs ys"
 by (cases e) (auto simp: Let_def split: if_splits
    intro: ref_tail_trans[OF ref_tail_gap ref_tail_tl] ref_tail_trans[OF ref_tail_dwhile ref_tail_tl])

lemma titled_space:
 assumes h: "titled t e url xs = Some ((u,v),ys)"
 shows "u=url \<and> ref_cost t xs ys (length v)"
proof -
 obtain raw zs q where r: "enclosed (tl (gap xs)) (if q=40 then 41 else q) [q] True False []=Some (raw,zs)"
    "finish e zs = Some ys" "u=url" "v=unescape t raw"
    using h unfolding titled_def Let_def by (auto simp: Option.bind_eq_Some_conv)
 have f: "ref_cost t (gap xs) zs (length (unescape t raw))" by (rule enclosed_cost[OF r(1)])
 show ?thesis unfolding r(3,4) using ref_cost_before[OF ref_tail_gap ref_cost_after[OF f finish_tail[OF r(2)]]] by simp
qed

lemma linkBody_space:
 assumes h: "linkBody t e xs = Some ((u,v),ys)"
 shows "ref_cost t xs ys (length u + length v)"
proof -
 obtain url zs where d: "destination t xs=Some (url,zs)"
   "(titled t e url zs \<oplus>\<^sub>p map_option (\<lambda>zs. ((url,[]),zs)) (finish e zs)) = Some ((u,v),ys)"
   using h unfolding linkBody_def by (auto simp: Option.bind_eq_Some_conv)
 have s: "ref_cost t xs zs (length url)" by (rule destination_space[OF d(1)])
 show ?thesis
 proof (cases "titled t e url zs")
  case None
  with d(2) have "u=url" "v=[]" "finish e zs = Some ys" by (auto simp: retry_def)
  then show ?thesis using ref_cost_after[OF s finish_tail] by simp
 next
  case (Some z)
  with d(2) have "titled t e url zs = Some ((u,v),ys)" by (simp add: retry_def)
  from titled_space[OF this] show ?thesis using s by (auto intro: ref_cost_add)
 qed
qed

lemma inlineTarget_space:
 assumes h: "inlineTarget t xs = Some ((u,v),ys)"
 shows "ref_cost t xs ys (length u + length v)"
proof -
 have pre: "ref_tail xs (gap (tl xs))" by (rule ref_tail_trans[OF ref_tail_tl ref_tail_gap])
 show ?thesis using h unfolding inlineTarget_def Let_def
    by (auto split: if_splits intro: ref_free[OF ref_tail_trans[OF pre ref_tail_tl]]
         ref_cost_before[OF pre linkBody_space])
qed

section \<open>Reference use and definition tape\<close>

lemma reference_space:
 assumes h: "reference t ks raw xs = Some (d,ys)"
 shows "ref_tail xs ys \<and> address_mass d \<le> refK t"
proof (cases "label t xs")
 case None
 have x: "label t raw \<noteq> None" using h None by (cases "label t raw") (auto simp: reference_def)
 obtain k rs where r: "label t raw = Some (k,rs)" using x by (cases "label t raw") auto
 have eq: "d=Indirect k \<and> ys = (if begins [91,93] xs then drop 2 xs else xs)"
   using h unfolding reference_def None r by (simp add: guardP_def split: if_splits)
 have rank: "Suc (length k) \<le> refK t" by (rule conjunct2[OF label_space[OF r]])
 show ?thesis using eq rank by (auto split: if_splits)
next
 case (Some z)
 obtain k rs where r: "label t xs = Some (k,rs)" using Some by (cases z) auto
 have eq: "d=Indirect k \<and> ys=rs" using h unfolding reference_def r by (simp add: guardP_def split: if_splits)
 show ?thesis using eq label_space[OF r] by (auto simp: ref_cost_def)
qed

lemma linkEnd_space:
 assumes h: "linkEnd t ks raw xs = Some ((d,c),ys)"
 shows "(\<exists>p. xs=p@ys) \<and> address_mass d + refK t * length ys \<le> refK t * Suc (length xs)"
proof (cases "inlineTarget t xs")
 case None
 with h have "reference t ks raw xs = Some (d,ys)" by (auto simp: linkEnd_def retry_def)
 from reference_space[OF this] have e: "ref_tail xs ys" "address_mass d \<le> refK t" by auto
 have "refK t * length ys \<le> refK t * length xs" by (rule mult_le_mono2[OF ref_tail_len[OF e(1)]])
 then show ?thesis using e unfolding ref_tail_def by (simp; arith)
next
 case (Some z)
 with h obtain u v where a: "inlineTarget t xs=Some ((u,v),ys)" "d=Direct (u,v)"
    by (auto simp: linkEnd_def retry_def split: prod.splits)
 show ?thesis using inlineTarget_space[OF a(1)] unfolding a(2) ref_cost_def ref_tail_def by (simp; arith)
qed

lemma linkEnd_suffix: "linkEnd t ks raw xs = Some ((d,c),ys) \<Longrightarrow> \<exists>zs. xs = zs @ ys"
 by (rule conjunct1[OF linkEnd_space])
lemma linkEnd_bound:
 assumes h: "linkEnd t ks raw xs = Some ((d,c),ys)"
 shows "address_mass d \<le> refK t * Suc (length xs - length ys)"
proof -
 have l: "length ys \<le> length xs" using linkEnd_suffix[OF h] by auto
 have eq: "refK t * Suc (length xs - length ys) + refK t * length ys = refK t * Suc (length xs)"
   by (subst distrib_left[symmetric]) (simp add: l)
 from eq conjunct2[OF linkEnd_space[OF h]] show ?thesis by arith
qed

definition tape_mass :: "tape \<Rightarrow> nat" where
 "tape_mass ds = sum_list (map (\<lambda>(k,u,v). Suc (length k + length u + length v)) ds)"

lemma tape_mass_rev [simp]: "tape_mass (rev ds) = tape_mass ds"
 unfolding tape_mass_def by (rule mass_rev)

lemma tape_mass_nil [simp]: "tape_mass [] = 0"
 by (simp add: tape_mass_def)

lemma referenceDef_space:
 assumes h: "referenceDef t xs = Some ((key,u,v),ys)"
 shows "ref_cost t xs ys (Suc (length key + length u + length v))"
proof -
 let ?src = "drop (length (runOf sp (take 3 xs))) xs"
 obtain rs where a: "label t ?src = Some (key,rs)"
     "linkBody t LineEnd (gap (tl rs)) = Some ((u,v),ys)"
   using h unfolding referenceDef_def by (auto simp: Option.bind_eq_Some_conv)
 have key: "ref_cost t xs rs (Suc (length key))" by (rule ref_cost_before[OF ref_tail_drop conjunct1[OF label_space[OF a(1)]]])
 have body: "ref_cost t rs ys (length u + length v)"
   by (rule ref_cost_before[OF ref_tail_trans[OF ref_tail_tl ref_tail_gap] linkBody_space[OF a(2)]])
 from ref_cost_add[OF key body] show ?thesis by (simp add: add.assoc)
qed

lemma ref_trim: "length (trim xs) \<le> length xs"
proof -
 have a: "length (dropWhile white (rev (dropWhile white xs))) \<le> length (rev (dropWhile white xs))"
   by (rule length_dropWhile_le)
 show ?thesis using a length_dropWhile_le[of white xs] by (simp add: trim_def rtrim_def)
qed

theorem definitions_mass:
 assumes h: "definitions n t ds xs = (ds',ys)"
 shows "tape_mass ds' + refK t * length ys \<le> tape_mass ds + refK t * length xs"
 using h
proof (induction n arbitrary: ds xs)
 case 0
 then show ?case by (auto simp: mult_le_mono2 ref_trim)
next
 case (Suc n)
 show ?case
 proof (cases "referenceDef t xs")
  case None
  with Suc.prems show ?thesis by (auto simp: mult_le_mono2 ref_trim)
 next
  case (Some z)
  obtain k u v rs where z: "z=((k,u,v),rs)" by (metis prod.exhaust)
  have a: "referenceDef t xs = Some ((k,u,v),rs)" using Some z by simp
  have b: "definitions n t ((k,u,v)#ds) rs = (ds',ys)" using a Suc.prems by simp
  have c: "Suc (length k + length u + length v) + refK t * length rs \<le> refK t * length xs"
    using referenceDef_space[OF a] unfolding ref_cost_def by blast
  show ?thesis using Suc.IH[OF b] c by (simp add: tape_mass_def; arith)
 qed
qed

end
