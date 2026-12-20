theory Wire_Entity
imports Wire_Chars
begin

section \<open>Bounded folds for character references\<close>

text \<open>The number of digits is bounded by the grammar. Induction on
  that fixed bound gives a finite composition of digit steps, with no
  assumption on the values of the input characters.\<close>

lemma C_fold_boundedL:
 fixes op :: "'b::coded \<Rightarrow> 'a::coded \<Rightarrow> 'b"
 assumes act: "C wire (\<lambda>p. op (fst p) (snd p))"
     and z: "C A z" and xs: "C A xs" and bound: "\<And>s. length (xs s) \<le> k"
 shows "C A (\<lambda>s. foldl op (z s) (xs s))"
 using z xs bound
proof (induction k arbitrary: z xs)
 case 0
 have empty: "xs s = []" for s using 0(3)[of s] by simp
 show ?case using 0(1) by (simp add: empty)
next
 case (Suc k)
 have act1: "C A (\<lambda>s. op (z s) (hd (xs s)))"
   using C_comp[OF C_pair[OF Suc.prems(1) C_hd[OF Suc.prems(2)]] act] by simp
 have len: "length (tl (xs s)) \<le> k" for s using Suc.prems(3)[of s] by simp
 note rec = Suc.IH[OF act1 C_tl[OF Suc.prems(2)] len]
 show ?case
   apply (rule builds_change[OF C_if[OF C_null[OF Suc.prems(2)] Suc.prems(1) rec]])
   subgoal for s by (cases "xs s") auto
   done
qed

lemma C_ref_digitsL:
 fixes b :: nat and d :: "nat \<Rightarrow> nat"
 assumes digit: "C wire d" and xs: "C A xs"
     and bound: "\<And>s. length (xs s) \<le> k"
 shows "C A (\<lambda>s. foldl (\<lambda>v x. b*v + d x) 0 (xs s))"
 by (rule C_fold_boundedL[OF C_add[OF C_mult_const[OF C_fst[OF C_id]]
         C_comp[OF C_snd[OF C_id] digit]] C_const xs bound])

lemma entity_prefix_lengthL:
 "length (takeWhile p (take k xs)) \<le> k"
 by (rule order_trans[OF length_takeWhile_le]) simp

lemma C_numeric [wired]:
 assumes src: "C A xs"
 shows "C A (\<lambda>s. numeric base limit (xs s))"
proof -
 let ?ds = "\<lambda>s. takeWhile (\<lambda>d. hexDigit d < base) (take limit (xs s))"
 have digits: "C A ?ds" by (wire src)
 have num: "C A (\<lambda>s. number base (?ds s))"
   unfolding number_def
   by (rule C_ref_digitsL[OF C_hexDigit[OF C_id] digits entity_prefix_lengthL])
 show ?thesis unfolding numeric_def Let_def by (wire src num)
qed

lemma C_entity [wired]:
 assumes src: "C A xs"
 shows "C A (\<lambda>s. entity t (xs s))"
proof -
 let ?name = "\<lambda>s. takeWhile alnum (take 31 (xs s))"
 have chars: "C A ?name" by (wire src)
 have key: "C A (\<lambda>s. foldl (\<lambda>a c. 128*a+c) 0 (?name s))"
   by (rule C_ref_digitsL[OF C_id chars entity_prefix_lengthL])
 show ?thesis unfolding entity_def Let_def by (wire src key)
qed

section \<open>Escape decoding with an explicit fuel reserve\<close>

type_synonym escapeStateL = "nat \<times> glyphs \<times> glyphs"

definition escapeStepL :: "tables \<Rightarrow> escapeStateL \<Rightarrow> glyphs + escapeStateL" where
 "escapeStepL t u =
    (let n=fst u; xs=fst (snd u); acc=snd (snd u); j=n-1 in
     if n=0 then Inl (rev acc)
     else case xs of [] \<Rightarrow> Inl (rev acc) | c#cs \<Rightarrow>
       if c=slash \<and> punct (at0 cs) then Inr (j,tl cs,at0 cs#acc)
       else (case (if c=38 then entity t cs else None) of
         None \<Rightarrow> Inr (j,cs,c#acc)
       | Some (v,ys) \<Rightarrow> Inr (j,ys,rev v @ acc)))"

definition escapeRunL where
 "escapeRunL t u = decodeEsc (fst u) t (fst (snd u)) (snd (snd u))"

lemma escapeStepL_correct:
 "(case escapeStepL t u of Inl y \<Rightarrow> y | Inr v \<Rightarrow> escapeRunL t v) = escapeRunL t u"
proof -
 obtain n xs acc where u: "u=(n,xs,acc)" by (cases u) auto
 show ?thesis by (cases n; cases xs; auto simp: u escapeStepL_def escapeRunL_def Let_def
                           split: option.splits prod.splits if_splits)
qed

lemma escapeStepL_decrease:
 "escapeStepL t u = Inr v \<Longrightarrow> fst v < fst u"
 by (auto simp: escapeStepL_def Let_def split: if_splits list.splits option.splits prod.splits)

definition entityWidthL where
 "entityWidthL t = Suc (Suc (Max ((\<lambda>x. costL (wire x)) ` ref_chars t)) * refK t)"

lemma entity_value_costL:
 assumes ent: "entity t xs = Some (v,ys)"
 shows "costL (wire (rev v)) \<le> entityWidthL t"
proof -
 let ?w = "\<lambda>x::nat. costL (wire x)"
 let ?m = "Max (?w ` ref_chars t)"
 have each: "\<And>x. x \<in> set (rev v) \<Longrightarrow> ?w x \<le> ?m"
   by (rule Max_ge[OF finite_imageI[OF finite_ref_chars]], rule imageI)
      (use ref_entity_chars[OF ent] in auto)
 have h: "Suc ?m * length (rev v) \<le> Suc ?m * refK t"
   by (rule mult_le_mono2) (simp add: entity_bound[OF ent])
 show ?thesis unfolding wire_list_def entityWidthL_def
   by (rule order_trans[OF listL_upper[where xs="rev v" and C="?m"]],
       rule each, assumption, rule Suc_le_mono[THEN iffD2, OF h])
qed

lemma entity_transfer_costL:
 assumes ent: "entity t xs = Some (v,ys)"
 shows "costL (wire ys) + costL (wire (rev v @ acc)) \<le>
        costL (wire xs) + costL (wire acc) + entityWidthL t"
proof -
 obtain p where eq: "xs=p@ys" using entity_suffix[OF ent] by blast
 have h: "costL (wire ys) \<le> costL (wire xs)"
   using listL_append_cost[of wire p ys] bitsL_positive[of "listL wire p"]
   unfolding wire_list_def eq by arith
 show ?thesis using h entity_value_costL[OF ent] listL_append_cost[of wire "rev v" acc]
    unfolding wire_list_def by arith
qed

definition escapeSpaceL :: "tables \<Rightarrow> escapeStateL \<Rightarrow> nat" where
 "escapeSpaceL t u = costL (wire u) + entityWidthL t * fst u"

lemma escapeSpaceL_eq:
 "escapeSpaceL t (n,xs,acc) =
     3 + 2*n + costL (wire xs) + costL (wire acc) + entityWidthL t * n"
 by (simp add: escapeSpaceL_def wire_nat_def widthTree_cost; arith)

lemma escapeStepL_space:
 assumes move: "escapeStepL t u = Inr z"
 shows "escapeSpaceL t z \<le> escapeSpaceL t u"
proof -
 obtain n xs acc where u: "u=(n,xs,acc)" by (cases u) auto
 obtain j where n: "n=Suc j" using move by (cases n) (auto simp: u escapeStepL_def)
 obtain c cs where xs: "xs=c#cs" using move by (cases xs) (auto simp: u n escapeStepL_def Let_def)
 have plain: "escapeSpaceL t (j,cs,c#acc) \<le> escapeSpaceL t u"
   by (simp add: u n xs escapeSpaceL_eq; arith)
 have esc: "escapeSpaceL t (j,tl cs,at0 cs#acc) \<le> escapeSpaceL t u"
   by (cases cs; simp add: u n xs escapeSpaceL_eq; arith)
 have ent: "escapeSpaceL t (j,ys,rev v @ acc) \<le> escapeSpaceL t u"
   if "entity t cs=Some (v,ys)" for v ys
   using entity_transfer_costL[OF that, where acc=acc] by (simp add: u n xs escapeSpaceL_eq; arith)
 show ?thesis using move plain esc ent
   by (auto simp: u n xs escapeStepL_def Let_def split: if_splits option.splits prod.splits)
qed

lemma escapeSpaceL_bound:
 "escapeSpaceL t u \<le> (1 + entityWidthL t) * costL (wire u)"
proof -
 have h: "fst u \<le> costL (wire u)" by (cases u) (simp add: wire_nat_def widthTree_cost)
 show ?thesis unfolding escapeSpaceL_def distrib_right
   by (simp only: mult_1 add_le_cancel_left, rule mult_le_mono2[OF h])
qed

text \<open>A single entity can expand to several characters. Each fuel
  unit reserves enough space for the largest expansion over the fixed
  tables. Ordinary characters are moved from the input to the accumulator,
  so no upper bound on the original input character values is required.\<close>

lemma C_escapeRunL: "C wire (escapeRunL t)"
proof -
 have act: "C wire (escapeStepL t)" unfolding escapeStepL_def[abs_def] Let_def by wire
 show ?thesis
   apply (rule C_tail_id[where m=fst and V="escapeSpaceL t" and K="1+entityWidthL t", OF act])
   subgoal by (rule escapeStepL_correct)
   subgoal by (rule escapeStepL_decrease)
   subgoal by (simp add: escapeSpaceL_def)
   subgoal by (rule escapeStepL_space)
   subgoal by (rule escapeSpaceL_bound)
   done
qed

lemma C_decodeEsc [wired]:
 assumes "C A n" "C A xs" "C A acc"
 shows "C A (\<lambda>s. decodeEsc (n s) t (xs s) (acc s))"
 using C_comp[OF C_pair[OF assms(1) C_pair[OF assms(2,3)]] C_escapeRunL[of t]]
 by (simp add: escapeRunL_def)

lemma C_unescape [wired]:
 "C A xs \<Longrightarrow> C A (\<lambda>s. unescape t (xs s))"
 unfolding unescape_def by wire
end
