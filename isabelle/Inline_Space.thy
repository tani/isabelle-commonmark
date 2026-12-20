theory Inline_Space
imports Reference_Space
begin

section \<open>Progress of the inline recognizers\<close>

definition iRest :: "glyphs \<Rightarrow> glyphs \<Rightarrow> bool" where
 "iRest xs ys \<longleftrightarrow> (\<exists>zs. xs = zs @ ys)"

lemma iRest_self [simp]: "iRest xs xs"
 unfolding iRest_def by (rule exI[of _ "[]"]) simp

lemma iRest_drop [simp]: "iRest xs (drop k xs)"
 unfolding iRest_def by (rule exI[of _ "take k xs"]) simp

lemma iRest_dropWhile [simp]: "iRest xs (dropWhile p xs)"
 unfolding iRest_def by (rule exI[of _ "takeWhile p xs"]) simp

lemma iRest_tl [simp]: "iRest xs (tl xs)"
 using iRest_drop[of xs 1] by (simp add: drop_Suc)

lemma iRest_mono: "iRest xs ys \<Longrightarrow> length ys \<le> length xs"
 unfolding iRest_def by auto

lemma iRest_trans: "iRest xs ys \<Longrightarrow> iRest ys zs \<Longrightarrow> iRest xs zs"
 unfolding iRest_def by (metis append.assoc)

lemma iRest_Cons: "iRest xs ys \<Longrightarrow> iRest (x#xs) ys"
 unfolding iRest_def by (metis append_Cons)

lemma iRest_through: "through xs stop = Some ys \<Longrightarrow> iRest xs ys"
 by (induction xs) (auto split: if_splits intro: iRest_Cons)

lemma iRest_repeat:
 assumes h: "\<And>u v. f u = Some v \<Longrightarrow> iRest u v"
 shows "iRest xs (repeatP n f xs)"
proof (induction n arbitrary: xs)
 case 0 show ?case by simp
next
 case (Suc n)
 show ?case
 proof (cases "f xs")
  case None then show ?thesis by simp
 next
  case (Some ys)
  then show ?thesis using iRest_trans[OF h[OF Some] Suc.IH] by simp
 qed
qed

lemma iRest_pattern: "readP p xs = Some ys \<Longrightarrow> iRest xs ys"
proof (induction p arbitrary: xs ys)
 case (Lit x) then show ?case by (auto split: if_splits)
next
 case (Test a) then show ?case by (auto split: list.splits if_splits intro: iRest_Cons)
next
 case (ThenP p q)
 obtain mid where a: "readP p xs = Some mid" and b: "readP q mid = Some ys"
   using ThenP.prems by (cases "readP p xs") auto
 show ?case by (rule iRest_trans[OF ThenP.IH(1)[OF a] ThenP.IH(2)[OF b]])
next
 case (EitherP p q)
 have "readP p xs = Some ys \<or> readP q xs = Some ys"
   using EitherP.prems by (cases "readP p xs") (simp_all add: retry_def)
 then show ?case using EitherP.IH by blast
next
 case (StarP p)
 then show ?case by (auto intro: iRest_repeat)
next
 case (Through stop)
 then show ?case by (auto intro: iRest_through)
qed

definition headed :: "pattern \<Rightarrow> bool" where
 "headed p \<longleftrightarrow> (\<forall>c cs ys. readP p (c#cs) = Some ys \<longrightarrow> iRest cs ys)"

lemma headed_then: "headed p \<Longrightarrow> headed (p \<diamond> q)"
 unfolding headed_def
proof (intro allI impI)
 fix c cs ys
 assume p: "\<forall>c cs ys. readP p (c # cs) = Some ys \<longrightarrow> iRest cs ys"
 assume h: "readP (p \<diamond> q) (c#cs) = Some ys"
 obtain mid where a: "readP p (c#cs) = Some mid" and b: "readP q mid = Some ys"
   using h by (cases "readP p (c#cs)") auto
 have "iRest cs mid" using p a by blast
 then show "iRest cs ys" using iRest_pattern[OF b] by (rule iRest_trans)
qed

lemma headed_choice:
 "headed p \<Longrightarrow> headed q \<Longrightarrow> headed (p \<oplus>\<^sub>l q)"
 unfolding headed_def by (auto simp: retry_def split: option.splits)

lemma headed_lit: "headed (Lit (a#xs))"
 unfolding headed_def by (auto split: if_splits)

lemma headed_html: "headed htmlP"
 unfolding htmlP_def openTag_def closeTag_def ascii_def list.map
 by (intro headed_choice headed_then headed_lit)

lemma html_suffix:
 "readP htmlP (60#cs) = Some ys \<Longrightarrow> iRest cs ys"
 using headed_html unfolding headed_def by blast

lemma iRest_seek:
 "seekTicks xs w k acc = Some (body,ys) \<Longrightarrow>
    iRest xs ys \<and> length body + length ys \<le> length xs + length acc"
proof (induction xs arbitrary: k acc)
 case Nil then show ?case by (auto split: if_splits)
next
 case (Cons c cs)
 show ?case
 proof (cases "c=tick")
  case True
  with Cons.prems have h: "seekTicks cs w (k+1) (c#acc) = Some (body,ys)" by simp
  show ?thesis using Cons.IH[OF h] by (auto intro: iRest_Cons)
 next
  case False
  show ?thesis
  proof (cases "k=w")
   case True with False Cons.prems show ?thesis by (auto; arith)
  next
   case False
   then have h: "seekTicks cs w 0 ((if c=lf then sp else c)#acc) = Some (body,ys)"
     using Cons.prems \<open>c\<noteq>tick\<close> by simp
   show ?thesis using Cons.IH[OF h] by (auto intro: iRest_Cons)
  qed
 qed
qed

lemma iRest_autoLink:
 assumes h: "autoLink cs = Some ((url,body),ys)"
 shows "iRest cs ys \<and> length url + length body \<le> 7 + 2 * (length cs - length ys)"
proof -
 let ?b = "takeWhile (\<lambda>c. 32<c \<and> \<not> has [60,62,127] c) cs"
 let ?r = "drop (length ?b) cs"
 have suffix: "iRest cs (tl ?r)" by (rule iRest_trans[OF iRest_drop iRest_tl])
 have l: "length ?b \<le> length cs" by (rule length_takeWhile_le)
 have u: "length ?b \<le> length cs - length (tl ?r)" using l by (simp; arith)
 have a: "body=?b \<and> ys=tl ?r \<and> (url=?b \<or> url=ascii ''mailto:'' @ ?b)"
   using h by (auto simp: autoLink_def Let_def split: if_splits)
 have m: "length (ascii ''mailto:'') = 7" by (simp add: ascii_def)
 show ?thesis using a u suffix by (elim conjE disjE; simp only: m length_append; arith)
qed

section \<open>Charging new nodes to the consumed prefix\<close>

definition inlineK :: "tables \<Rightarrow> nat" where
 "inlineK t = 10 + refK t"

definition paid :: "tables \<Rightarrow> glyphs \<Rightarrow> scanner \<Rightarrow> scanner \<Rightarrow> bool" where
 "paid t cs s r \<longleftrightarrow> iRest cs (suffixI r) \<and>
   stack_mass (pieces r) \<le> stack_mass (pieces s) +
     inlineK t * Suc (length cs - length (suffixI r))"

lemma chargeI:
 assumes "iRest cs (suffixI r)"
     "stack_mass (pieces r) \<le> stack_mass (pieces s) + 10 +
       2 * (length cs - length (suffixI r)) + refK t * Suc (length cs - length (suffixI r))"
 shows "paid t cs s r"
 using assms by (simp add: paid_def inlineK_def add_mult_distrib; arith)

lemma push_paid:
 assumes "iRest cs ys" "piece_mass p \<le> 10 + 2 * (length cs - length ys)"
 shows "paid t cs s (pushPiece s p c ys)"
 by (rule chargeI; use assms in \<open>simp_all add: pushPiece_def; arith\<close>)

lemma plain_paid: "paid t cs s (plainStep s c cs)"
 unfolding plainStep_def Let_def
 by (rule push_paid; use length_takeWhile_le[of ordinary cs] in \<open>simp_all; arith\<close>)

lemma marker_paid: "paid t cs s (markerStep t s c (c#cs))"
 unfolding markerStep_def Let_def
 by (rule push_paid; use length_takeWhile_le[of "(=) c" cs] in \<open>simp_all; arith\<close>)

lemma code_paid: "paid t cs s (codeStep s (tick#cs))"
proof -
 let ?w = "length (runOf tick cs)"
 let ?ys = "drop ?w cs"
 have w: "?w \<le> length cs" by (rule length_takeWhile_le)
 show ?thesis
 proof (cases "seekTicks ?ys (Suc ?w) 0 []")
  case None
  have "paid t cs s (emitI s (Plain (tick#runOf tick cs)) tick ?ys)"
    by (rule push_paid; use w in \<open>simp_all; arith\<close>)
  then show ?thesis by (simp add: codeStep_def Let_def None)
 next
  case (Some pair)
  obtain body ys where e: "pair=(body,ys)" by (cases pair)
  have h: "seekTicks ?ys (Suc ?w) 0 [] = Some (body,ys)" using e Some by simp
  have r: "iRest cs ys" using iRest_seek[OF h] by (auto intro: iRest_trans[OF iRest_drop])
  have a: "length (padCode body) \<le> length body" by (simp add: padCode_def)
  have b: "length body + length ys \<le> length cs" using iRest_seek[OF h] by (simp; arith)
  have "paid t cs s (emitI s (InlineCode (padCode body)) tick ys)"
    by (rule push_paid[OF r]) (use a b in \<open>simp; arith\<close>)
  then show ?thesis by (simp add: codeStep_def Let_def h)
 qed
qed

lemma angle_paid: "paid t cs s (angleStep s cs)"
proof (cases "autoLink cs")
 case None
 show ?thesis
 proof (cases "readP htmlP (60#cs)")
  case None then show ?thesis using \<open>autoLink cs = None\<close> by (simp add: angleStep_def plain_paid)
 next
  case (Some ys)
  have "paid t cs s (emitI s (InlineHTML (take (Suc (length cs)-length ys) (60#cs))) 62 ys)"
    by (rule push_paid[OF html_suffix[OF Some]]) (simp; arith)
  then show ?thesis by (simp add: angleStep_def None Some)
 qed
next
 case (Some pair)
 obtain url body ys where e: "pair=((url,body),ys)" by (metis prod.exhaust)
 have h: "autoLink cs = Some ((url,body),ys)" using Some e by simp
 have r: "iRest cs ys" and b: "length url + length body \<le> 7 + 2 * (length cs - length ys)"
   using iRest_autoLink[OF h] by auto
 have "paid t cs s (emitI s (Link False (Direct (url,[])) [Plain body]) 62 ys)"
   by (rule push_paid[OF r]) (use b in \<open>simp; arith\<close>)
 then show ?thesis by (simp add: h angleStep_def)
qed

lemma space_paid: "c=lf \<or> c=sp \<Longrightarrow> paid t cs s (spaceStep s (c#cs))"
proof (elim disjE)
 assume "c=lf"
 have "paid t cs s (emitI s (Break False) lf (dropWhile horizontal cs))"
   by (rule push_paid) simp_all
 then show ?thesis by (simp add: \<open>c=lf\<close> spaceStep_def Let_def)
next
 assume "c=sp"
 let ?pad = "runOf sp cs"
 let ?ys = "drop (length ?pad) cs"
 have a: "iRest cs (dropWhile horizontal (tl ?ys))"
   by (rule iRest_trans[OF iRest_drop iRest_trans[OF iRest_tl iRest_dropWhile]])
 have b: "paid t cs s (emitI s (Break v) lf (dropWhile horizontal (tl ?ys)))" for v
   by (rule push_paid[OF a]) simp
 have d: "paid t cs s (emitI s (Plain (sp#?pad)) sp ?ys)"
   by (rule push_paid; use length_takeWhile_le[of "(=) sp" cs] in \<open>simp_all; arith\<close>)
 show ?thesis by (simp add: \<open>c=sp\<close> spaceStep_def Let_def b d split: if_splits)
qed

lemma close_body_mass:
 "nodes_mass (resolveRuns (take (n-1) ps)) + stack_mass (drop n ps) \<le> stack_mass ps"
proof -
 have h: "stack_mass (take (n-1) ps) + stack_mass (drop n ps) \<le> stack_mass ps"
 proof (cases n)
  case 0 then show ?thesis by simp
 next
  case (Suc k)
  have eq: "stack_mass (take k ps) + stack_mass (drop k ps) = stack_mass ps"
    using sum_list_append[of "map piece_mass (take k ps)" "map piece_mass (drop k ps)"]
    by (simp only: map_append[symmetric] append_take_drop_id)
  have "stack_mass (tl (drop k ps)) \<le> stack_mass (drop k ps)"
    by (cases "drop k ps") simp_all
  then show ?thesis using eq by (simp add: Suc drop_Suc drop_tl; arith)
 qed
 show ?thesis using resolve_mass[of "take (n-1) ps"] h by arith
qed

lemma close_paid: "paid t cs s (closeBracket t ks s cs)"
proof -
 have lit: "paid t cs s (emitI s (Plain [93]) 93 cs)" by (rule push_paid) simp_all
 have unlinked: "paid t cs s (Scan cs 93 (Node (Plain [93])#pieces s) (Suc (heightI s)) bs e)" for bs e
   by (rule chargeI) simp_all
 have linked: "paid t cs s (Scan ys c (Node (Link img d (resolveRuns (take (heightI s-k-1) (pieces s))))
                # drop (heightI s-k) (pieces s)) h bs e)"
   if a: "linkEnd t ks raw cs = Some ((d,c),ys)" for ys c img d k h bs e raw
 proof -
  have r: "iRest cs ys" using linkEnd_suffix[OF a] by (simp add: iRest_def)
  show ?thesis
    by (rule chargeI; use r close_body_mass[of "heightI s-k" "pieces s"] linkEnd_bound[OF a]
          in \<open>simp; arith\<close>)
 qed
 show ?thesis
   by (auto simp: closeBracket_def Let_def lit unlinked split: list.splits bracket.splits if_splits option.splits prod.splits; rule linked[simplified]; assumption)
qed

lemma open_paid: "iRest cs (tl xs) \<Longrightarrow> paid t cs s (openBracket s img xs)"
 by (rule chargeI; cases img; simp_all add: openBracket_def Let_def)

lemma entity_paid:
 "entity t cs = Some (v,ys) \<Longrightarrow> paid t cs s (emitI s (Plain v) 59 ys)"
 by (rule chargeI; auto simp: iRest_def pushPiece_def dest: entity_suffix entity_bound; arith)

lemma next_paid: "paid t cs s (nextInline t ks s c cs)"
proof -
 have escape: "paid t cs s (emitI s (Break True) lf (dropWhile horizontal (tl cs)))"
   by (rule push_paid[OF iRest_trans[OF iRest_tl iRest_dropWhile]]) simp
 have punct: "paid t cs s (emitI s (Plain [at0 cs]) (at0 cs) (tl cs))"
   by (rule push_paid) simp_all
 have ent: "paid t cs s (case entity t cs of None \<Rightarrow> plainStep s 38 cs | Some (v,ys) \<Rightarrow> emitI s (Plain v) 59 ys)"
   by (auto split: option.splits prod.splits simp: plain_paid intro: entity_paid)
 show ?thesis
   unfolding nextInline_def
   by (auto split: if_splits intro: escape punct ent code_paid angle_paid marker_paid open_paid close_paid space_paid plain_paid)
qed

theorem nextInline_suffix:
 "\<exists>zs. cs = zs @ suffixI (nextInline t ks s c cs)"
 using next_paid[of t cs s ks c] unfolding paid_def iRest_def by blast

lemma next_rest: "iRest cs (suffixI (nextInline t ks s c cs))"
 unfolding iRest_def by (rule nextInline_suffix)

lemma scan_suffix: "iRest (suffixI s) (suffixI (scanState n t ks s))"
proof (induction n arbitrary: s)
 case 0 then show ?case by simp
next
 case (Suc n)
 show ?case
 proof (cases "suffixI s")
  case Nil then show ?thesis by simp
 next
  case (Cons c cs)
  let ?r = "nextInline t ks s c cs"
  have "iRest (c#cs) (suffixI ?r)" by (rule iRest_Cons[OF next_rest])
  from iRest_trans[OF this Suc.IH[of ?r]] show ?thesis by (simp add: Cons)
 qed
qed

lemma scan_exhausted: "length (suffixI s) \<le> n \<Longrightarrow> suffixI (scanState n t ks s) = []"
proof (induction n arbitrary: s)
 case 0 then show ?case by simp
next
 case (Suc n)
 show ?case
 proof (cases "suffixI s")
  case Nil then show ?thesis by simp
 next
  case (Cons c cs)
  let ?r = "nextInline t ks s c cs"
  have "length (suffixI ?r) \<le> length cs" by (rule iRest_mono[OF next_rest])
  then have "length (suffixI ?r) \<le> n" using Suc.prems by (simp add: Cons)
  from Suc.IH[OF this] show ?thesis by (simp add: Cons)
 qed
qed

theorem scan_mass:
 "stack_mass (pieces (scanState n t ks s)) + inlineK t * length (suffixI (scanState n t ks s))
  \<le> stack_mass (pieces s) + inlineK t * length (suffixI s)"
proof (induction n arbitrary: s)
 case 0 then show ?case by simp
next
 case (Suc n)
 show ?case
 proof (cases "suffixI s")
  case Nil then show ?thesis by simp
 next
  case (Cons c cs)
  let ?r = "nextInline t ks s c cs"
  have len: "length (suffixI ?r) \<le> length cs"
    by (rule iRest_mono[OF next_rest])
  have eq: "inlineK t * Suc (length cs - length (suffixI ?r)) + inlineK t * length (suffixI ?r) =
            inlineK t * Suc (length cs)"
    by (subst distrib_left[symmetric]) (simp add: len)
  have h: "stack_mass (pieces ?r) \<le> stack_mass (pieces s) + inlineK t * Suc (length cs - length (suffixI ?r))"
    using next_paid[of t cs s ks c] unfolding paid_def by blast
  have "stack_mass (pieces (scanState n t ks ?r)) + inlineK t * length (suffixI (scanState n t ks ?r))
        \<le> stack_mass (pieces s) + inlineK t * Suc (length cs)"
    using Suc.IH[of ?r] eq h by arith
  then show ?thesis by (simp add: Cons)
 qed
qed

theorem inlines_mass: "nodes_mass (inlines t ks xs) \<le> inlineK t * length xs"
proof -
 let ?s = "Scan xs lf [] 0 [] 0"
 have h: "stack_mass (scan (length xs) t ks ?s) \<le> inlineK t * length xs"
    using scan_mass[of "length xs" t ks ?s] by (simp add: scan_state_projection; arith)
 show ?thesis unfolding inlines_def by (rule order_trans[OF resolve_mass h])
qed

end
