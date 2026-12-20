theory Wire_Definitions
imports Wire_Reference
begin

section \<open>Collecting the reference tape\<close>

text \<open>The unary representation of a natural can have unbounded width.
We charge the three raw fields of a definition to the actual encoded
prefix consumed by the reference reader. This bound also covers inputs
outside the Unicode range.\<close>

abbreviation refSizeW where "refSizeW xs \<equiv> costL (wire (xs::glyphs))"
abbreviation refKeyW where
 "refKeyW t xs \<equiv> collapse (concat (map (casefold t) xs)) False []"

lemma refAppendW:
 "refSizeW (xs@ys) + 1 = refSizeW xs + refSizeW ys"
 unfolding wire_list_def by (rule listL_append_cost)

lemma refTailW:
 assumes "ref_tail xs ys"
 shows "refSizeW ys \<le> refSizeW xs"
proof -
 obtain p where eq: "xs=p@ys" using assms unfolding ref_tail_def by blast
 show ?thesis unfolding eq using refAppendW[of p ys] bitsL_positive[of "wire p"] by arith
qed

lemma enclosed_prefixW:
 "enclosed xs stop banned title esc acc = Some (raw,ys) \<Longrightarrow>
   rev acc @ xs = raw @ stop#ys"
proof (induction xs arbitrary: esc acc)
 case Nil then show ?case by (auto split: if_splits)
next
 case (Cons c cs)
 show ?case using Cons.prems by (auto split: if_splits dest!: Cons.IH)
qed

lemma balanced_prefixW:
 "balanced xs d esc acc = Some (raw,ys) \<Longrightarrow> rev acc @ xs = raw@ys"
proof (induction xs arbitrary: d esc acc)
 case Nil then show ?case by (auto split: if_splits)
next
 case (Cons c cs)
 show ?case using Cons.prems by (auto split: if_splits dest!: Cons.IH)
qed

lemma enclosed_chargeW:
 assumes src: "enclosed (tl xs) stop banned title False [] = Some (raw,ys)"
 shows "refSizeW raw + refSizeW ys \<le> refSizeW xs + 1"
proof -
 have eq: "tl xs = raw @ stop#ys" using enclosed_prefixW[OF src] by simp
 have p: "refSizeW (raw @ stop#ys) \<le> refSizeW xs"
   using refTailW[OF ref_tail_tl, of xs] by (simp only: eq)
 show ?thesis using p refAppendW[of raw "stop#ys"] by (simp; arith)
qed

lemma destination_chargeW:
 assumes src: "destination t xs = Some (u,ys)"
 obtains raw where "u = unescape t raw" "refSizeW raw + refSizeW ys \<le> refSizeW xs + 1"
proof -
 obtain raw where r: "(if at0 xs=60 then enclosed (tl xs) 62 [60,lf] False False []
     else balanced xs 0 False []) = Some (raw,ys)" "u=unescape t raw"
   using src unfolding destination_def by (auto simp: Option.bind_eq_Some_conv split: if_splits)
 show thesis
 proof (rule that[OF r(2)])
  show "refSizeW raw + refSizeW ys \<le> refSizeW xs + 1"
  proof (cases "at0 xs=60")
   case True then show ?thesis using r by (auto intro: enclosed_chargeW[simplified])
  next
   case False
   have b: "balanced xs 0 False [] = Some (raw,ys)" using False r by simp
   have "xs=raw@ys" using balanced_prefixW[OF b] by simp
   then show ?thesis using refAppendW[of raw ys] by simp
  qed
 qed
qed

lemma title_chargeW:
 assumes src: "titled t e url xs = Some ((u,v),ys)"
 obtains raw where "u=url" "v=unescape t raw" "refSizeW raw + refSizeW ys \<le> refSizeW xs + 1"
proof -
 obtain raw zs q where r: "enclosed (tl (gap xs)) (if q=40 then 41 else q) [q] True False []=Some (raw,zs)"
    "finish e zs = Some ys" "u=url" "v=unescape t raw"
    using src unfolding titled_def Let_def by (auto simp: Option.bind_eq_Some_conv)
 show thesis by (rule that[OF r(3,4)])
   (use enclosed_chargeW[OF r(1)] refTailW[OF finish_tail[OF r(2)]]
      refTailW[OF ref_tail_gap, of xs] in arith)
qed

lemma target_chargeW:
 assumes src: "linkBody t e xs = Some ((u,v),ys)"
 obtains a b where "u=unescape t a" "v=unescape t b"
   "refSizeW a + refSizeW b + refSizeW ys \<le> refSizeW xs + 2"
proof -
 obtain url zs where d: "destination t xs=Some (url,zs)"
   "retry (titled t e url zs) (\<lambda>_. map_option (\<lambda>zs. ((url,[]),zs)) (finish e zs)) = Some ((u,v),ys)"
   using src unfolding linkBody_def by (auto simp: Option.bind_eq_Some_conv)
 obtain a where raw: "url=unescape t a" "refSizeW a + refSizeW zs \<le> refSizeW xs + 1"
    using destination_chargeW[OF d(1)] by blast
 show thesis
 proof (cases "titled t e url zs")
  case None
  with d(2) have absent: "u=url" "v=[]" "finish e zs = Some ys" by (auto simp: retry_def)
  show thesis by (rule that[where a=a and b="[]"])
      ((use raw absent refTailW[OF finish_tail[OF absent(3)]] in \<open>simp_all add: unescape_def; arith\<close>)+)
 next
  case (Some z)
  with d(2) have "titled t e url zs = Some ((u,v),ys)" by (simp add: retry_def)
  then obtain b where title: "u=url" "v=unescape t b" "refSizeW b + refSizeW ys \<le> refSizeW zs + 1"
     by (elim title_chargeW) blast
  show thesis by (rule that[OF trans[OF title(1) raw(1)] title(2)]) (use raw title in arith)
 qed
qed

lemma definition_rawW:
 assumes src: "referenceDef t xs = Some (d,ys)"
 obtains a b c where "d=(refKeyW t a,unescape t b,unescape t c)"
    "refSizeW a + refSizeW b + refSizeW c + refSizeW ys \<le> refSizeW xs + 3"
proof -
 obtain key u v where eq: "d=(key,u,v)" by (cases d)
 let ?src = "drop (length (runOf sp (take 3 xs))) xs"
 obtain rs where read: "label t ?src = Some (key,rs)"
     "linkBody t LineEnd (gap (tl rs)) = Some ((u,v),ys)"
   using src unfolding eq referenceDef_def by (auto simp: Option.bind_eq_Some_conv)
 obtain a where r: "enclosed (tl ?src) 93 [91] False False [] = Some (a,rs)"
                  "key=refKeyW t a"
   using read(1) by (auto simp: label_def guardP_def Let_def Option.bind_eq_Some_conv
                           split: if_splits)
 have head: "refSizeW a + refSizeW rs \<le> refSizeW xs + 1"
   using enclosed_chargeW[OF r(1)] refTailW[OF ref_tail_drop, of "length (runOf sp (take 3 xs))" xs]
   by arith
 obtain b c where tail: "u=unescape t b" "v=unescape t c"
       "refSizeW b + refSizeW c + refSizeW ys \<le> refSizeW (gap (tl rs)) + 2"
   using target_chargeW[OF read(2)] by blast
 show thesis
   apply (rule that[where a=a and b=b and c=c])
   subgoal by (simp only: eq r(2) tail(1,2))
   using head tail(3) refTailW[OF ref_tail_gap, of "tl rs"] refTailW[OF ref_tail_tl, of rs] by arith
qed

lemma wire_result_boundW:
 assumes f: "C wire f"
 obtains k where "\<And>x. costL (wire (f x)) \<le> k * costL (wire x)"
proof -
 obtain p k where h: "\<And>x. evalL (k * costL (wire x)) p (wire x) (wire (f x))"
   using f unfolding builds_def by blast
 show thesis by (rule that[of k]) (rule conjunct2[OF evalL_cost[OF h]])
qed

text \<open>The linear bounds for folding and unescaping are consequences
of the already compiled local transformations. The remaining constant
per definition pays for the three empty list terminators and the two
pair constructors.\<close>

lemma definition_chargeW:
 obtains K where "1 \<le> K"
    "\<And>xs d ys. referenceDef t xs = Some (d,ys) \<Longrightarrow>
        costL (wire d) + K * refSizeW ys \<le> K * refSizeW xs + 3*K + 2"
proof -
 have key: "C wire (\<lambda>xs. refKeyW t xs)" by wire
 have esc: "C wire (unescape t)" by (rule C_unescape[OF C_id])
 obtain j where fold: "\<And>xs. refSizeW (refKeyW t xs) \<le> j * refSizeW xs"
   using wire_result_boundW[OF key] by blast
 obtain k where decode: "\<And>xs. refSizeW (unescape t xs) \<le> k * refSizeW xs"
   using wire_result_boundW[OF esc] by blast
 let ?K = "Suc (j+k)"
 show thesis
 proof (rule that[where K="?K"])
   show "1 \<le> ?K" by simp
   fix xs d ys assume h: "referenceDef t xs = Some (d,ys)"
   obtain a b c where r: "d=(refKeyW t a,unescape t b,unescape t c)"
        "refSizeW a + refSizeW b + refSizeW c + refSizeW ys \<le> refSizeW xs + 3"
     using definition_rawW[OF h] by blast
   have cost: "refSizeW (refKeyW t a) \<le> ?K * refSizeW a"
      "refSizeW (unescape t b) \<le> ?K * refSizeW b" "refSizeW (unescape t c) \<le> ?K * refSizeW c"
     by ((use fold[of a] decode[of b] decode[of c] in \<open>simp add: distrib_right; arith\<close>)+)
   have src: "?K * (refSizeW a + refSizeW b + refSizeW c + refSizeW ys) \<le> ?K * (refSizeW xs + 3)"
     by (rule mult_le_mono2[OF r(2)])
   show "costL (wire d) + ?K * refSizeW ys \<le> ?K * refSizeW xs + 3*?K + 2"
     using src cost by (simp add: r(1) distrib_left distrib_right; arith)
 qed
qed

subsection \<open>The definition loop\<close>

type_synonym definitionStateW = "nat \<times> tape \<times> glyphs"

definition definitionStepW :: "tables \<Rightarrow> definitionStateW \<Rightarrow> (tape \<times> glyphs) + definitionStateW" where
 "definitionStepW t = (\<lambda>(n,ds,xs).
    if n=0 then Inl (ds,trim xs)
    else case referenceDef t xs of None \<Rightarrow> Inl (ds,trim xs)
         | Some (d,ys) \<Rightarrow> Inr (n-1,d#ds,ys))"

definition definitionSpaceW :: "nat \<Rightarrow> definitionStateW \<Rightarrow> nat" where
 "definitionSpaceW K = (\<lambda>(n,ds,xs). (3+3*K)*n + costL (wire ds) + K * refSizeW xs + 3)"

lemma definition_sizeW:
 assumes k: "1 \<le> K"
 shows "costL (wire u) \<le> definitionSpaceW K u"
       "definitionSpaceW K u \<le> (3+3*K) * costL (wire u)"
proof -
 obtain n ds xs where eq: "u=(n,ds,xs)" by (cases u)
 have a: "1*refSizeW xs \<le> K*refSizeW xs" by (rule mult_le_mono1[OF k])
 show "costL (wire u) \<le> definitionSpaceW K u"
   using a by (simp add: eq definitionSpaceW_def wire_nat_def widthTree_cost distrib_right; arith)
 show "definitionSpaceW K u \<le> (3+3*K) * costL (wire u)"
   by (simp add: eq definitionSpaceW_def wire_nat_def widthTree_cost distrib_right distrib_left
       mult.assoc; arith)
qed

lemma definition_moreW:
 assumes h: "definitionStepW t u = Inr z"
 obtains n ds xs d ys where "u=(Suc n,ds,xs)" "z=(n,d#ds,ys)"
    "referenceDef t xs = Some (d,ys)"
proof -
 obtain m ds xs where eq: "u=(m,ds,xs)" by (cases u)
 obtain n where m: "m = Suc n" using h by (cases m) (auto simp: eq definitionStepW_def)
 obtain d ys where src: "referenceDef t xs = Some (d,ys)"
   using h by (cases "referenceDef t xs") (auto simp: eq m definitionStepW_def)
 have e: "z = (n,d#ds,ys)" using h by (simp add: eq m definitionStepW_def src)
 show thesis by (rule that[OF eq[unfolded m] e src])
qed

lemma C_definitions_loop: "C wire (\<lambda>(n,ds,xs). definitions n t ds xs)"
proof -
 obtain K where k: "1 \<le> K" and h: "\<And>xs d ys. referenceDef t xs = Some (d,ys) \<Longrightarrow>
     costL (wire d) + K * refSizeW ys \<le> K * refSizeW xs + 3*K + 2"
   using definition_chargeW[of t] by blast
 show ?thesis
   apply (rule C_tail_id[where step="definitionStepW t" and m=fst and V="definitionSpaceW K"
               and K="3+3*K"])
   subgoal unfolding definitionStepW_def by wire
   subgoal for u by (cases u, rename_tac n ds xs, case_tac n)
      (simp_all add: definitionStepW_def split: option.splits prod.splits)
   subgoal by (elim definition_moreW) simp
   subgoal by (rule definition_sizeW(1)[OF k])
   subgoal for u z
     apply (elim definition_moreW)
     subgoal for n ds xs d ys using h[of xs d ys] by (simp add: definitionSpaceW_def; arith)
     done
   by (rule definition_sizeW(2)[OF k])
qed

lemma C_definitions [wired]:
 assumes "C A n" "C A ds" "C A xs"
 shows "C A (\<lambda>s. definitions (n s) t (ds s) (xs s))"
 using C_comp[OF C_pair[OF assms(1) C_pair[OF assms(2,3)]] C_definitions_loop[of t]] by simp

lemma C_joinLines [wired]:
 "C A xs \<Longrightarrow> C A (\<lambda>s. joinLines (xs s))"
 unfolding joinLines_def by wire

lemma C_collectDefs [wired]:
 "C A ds \<Longrightarrow> C A xs \<Longrightarrow> C A (\<lambda>s. collectDefs t (ds s) (xs s))"
 unfolding collectDefs_def by wire

end
