theory Wire_Markup
imports Wire_Chars
begin

section \<open>Regular pattern operations on the source word\<close>

text \<open>The pattern is fixed at compilation. Literal comparison uses just
one head test for each letter. Search advances over suffixes. Repetition
also carries fuel, so it terminates even if the body accepts the empty word.\<close>

lemma C_begins_lit:
 fixes p :: glyphs
 assumes src: "C A xs"
 shows "C A (\<lambda>s. begins p (xs s))"
 using src
proof (induction p arbitrary: xs)
 case Nil
 show ?case by (simp add: builds_const)
next
 case (Cons c p)
 have b: "C A (\<lambda>s. xs s \<noteq> [] \<and> hd (xs s)=c \<and> begins p (tl (xs s)))"
  by (rule C_and[OF C_not[OF C_null[OF Cons.prems]]
        C_and[OF C_eq_nat[OF C_hd[OF Cons.prems] C_const] Cons.IH[OF C_tl[OF Cons.prems]]]])
 show ?case by (rule builds_change[OF b], rename_tac s, case_tac "xs s") simp_all
qed

definition throughStepL :: "glyphs \<Rightarrow> glyphs \<Rightarrow> glyphs option + glyphs" where
 "throughStepL stop xs = (if xs=[] then Inl None else
    if begins stop xs then Inl (Some (drop (length stop) xs)) else Inr (tl xs))"

lemma C_through [wired]:
 assumes src: "C A xs"
 shows "C A (\<lambda>s. through (xs s) stop)"
proof -
 have step: "C wire (throughStepL stop)"
   unfolding throughStepL_def
   by (rule C_if[OF C_null[OF C_id] C_const
       C_if[OF C_begins_lit[OF C_id] C_Inl[OF C_Some[OF C_drop[OF C_const C_id]]]
         C_Inr[OF C_tl[OF C_id]]]])
 have loop: "C wire (\<lambda>ys. through ys stop)"
   apply (rule C_tail_id[OF step, where m=length and V="\<lambda>ys. costL (wire ys)" and K=1])
   subgoal for u by (cases u) (auto simp: throughStepL_def)
   subgoal for u z by (cases u) (auto simp: throughStepL_def split: if_splits)
   subgoal by simp
   subgoal for u z by (cases u) (auto simp: throughStepL_def split: if_splits)
   by simp
 show ?thesis by (rule C_comp[OF src loop])
qed

definition repeatStepL :: "(glyphs \<Rightarrow> glyphs option) \<Rightarrow> nat \<times> glyphs \<Rightarrow> glyphs + (nat \<times> glyphs)" where
 "repeatStepL f s = (if fst s=0 then Inl (snd s)
     else case f (snd s) of None \<Rightarrow> Inl (snd s) | Some ys \<Rightarrow> Inr (fst s-1,ys))"

lemma markup_suffix_cost:
 assumes "iRest xs ys"
 shows "costL (wire ys) \<le> costL (wire xs)"
proof -
 obtain zs where "xs = zs @ ys" using assms unfolding iRest_def by blast
 then show ?thesis
   using listL_append_cost[of wire zs ys] bitsL_positive[of "listL wire zs"]
   by (simp only: wire_list_def; arith)
qed

lemma C_repeatP:
 fixes f :: "glyphs \<Rightarrow> glyphs option"
 assumes count: "C A n" and src: "C A xs" and body: "C wire f"
     and suffix: "\<And>xs ys. f xs = Some ys \<Longrightarrow> iRest xs ys"
 shows "C A (\<lambda>s. repeatP (n s) f (xs s))"
proof -
 have step: "C wire (repeatStepL f)"
   unfolding repeatStepL_def
   by (wire C_comp[OF C_snd[OF C_id] body])
 have loop: "C wire (\<lambda>s. repeatP (fst s) f (snd s))"
 proof (rule C_tail_id[OF step, where m=fst and V="\<lambda>s. costL (wire s)" and K=1])
  fix u
  show "(case repeatStepL f u of Inl y \<Rightarrow> y | Inr z \<Rightarrow> repeatP (fst z) f (snd z))
        = repeatP (fst u) f (snd u)"
    by (cases "fst u") (auto simp: repeatStepL_def split: option.splits)
 next
  show "\<And>u z. repeatStepL f u = Inr z \<Longrightarrow> fst z < fst u"
    by (auto simp: repeatStepL_def split: if_splits option.splits)
 next
  fix u z assume run: "repeatStepL f u = Inr z"
  obtain k xs where u: "u=(Suc k,xs)" using run
    by (cases u, case_tac a) (auto simp: repeatStepL_def)
  obtain ys where f: "f xs = Some ys" and z: "z=(k,ys)" using run
    by (auto simp: u repeatStepL_def split: option.splits)
  show "costL (wire z) \<le> costL (wire u)"
    using markup_suffix_cost[OF suffix[OF f]] by (simp add: u z)
 qed simp_all
 show ?thesis using C_comp[OF C_pair[OF count src] loop] by simp
qed
lemma C_accepts [wired]: "C A c \<Longrightarrow> C A (\<lambda>s. accepts a (c s))"
 by (cases a; simp only: accepts.simps; wire)

lemma C_patternL: "C wire (\<lambda>xs. readP p xs)"
proof (induction p)
 case (Lit xs)
 show ?case unfolding readP.simps by (wire C_begins_lit)
next
 case (Test a)
 show ?case unfolding readP.simps by (wire)
next
 case (ThenP p q)
 have tail: "C wire (\<lambda>xs. readP q (the (readP p xs)))"
   by (rule C_comp[OF C_the[OF ThenP.IH(1)] ThenP.IH(2)])
 show ?case
   unfolding readP.simps by (rule C_bind, rule ThenP.IH(1), rule tail)
next
 case (EitherP p q)
 show ?case
   unfolding readP.simps by (rule C_retry, rule EitherP.IH(1), rule EitherP.IH(2))
next
 case (StarP p)
 show ?case
   unfolding readP.simps by (rule C_Some,
        rule C_repeatP[OF C_length[OF C_id] C_id StarP.IH iRest_pattern])
next
 case (Through stop)
 show ?case unfolding readP.simps by (rule C_through[OF C_id])
qed

lemma C_readP [wired]:
 "C A xs \<Longrightarrow> C A (\<lambda>s. readP p (xs s))"
 by (rule C_comp[OF _ C_patternL])

section \<open>Autolinks and the mail domain splitter\<close>

type_synonym splitGlyphStateL = "glyphs \<times> glyphs \<times> glyphs list"

definition splitGlyphStepL :: "nat \<Rightarrow> splitGlyphStateL \<Rightarrow> glyphs list + splitGlyphStateL" where
 "splitGlyphStepL sep s =
  (let xs = fst s; part = fst (snd s); acc = snd (snd s) in
   case xs of [] \<Rightarrow> Inl (rev (rev part # acc))
   | c#cs \<Rightarrow> if c=sep then Inr (cs,[],rev part # acc) else Inr (cs,c#part,acc))"

lemma markup_rev_cost:
 "costL (wire (rev xs)) = costL (wire xs)"
 unfolding wire_list_def
proof (induction xs)
 case Nil
 show ?case by simp
next
 case (Cons x xs)
 show ?case using Cons.IH listL_append_cost[of wire "rev xs" "[x]"] by (simp; arith)
qed

lemma splitGlyph_cost:
 assumes "splitGlyphStepL sep u = Inr z"
 shows "costL (wire z) \<le> costL (wire u)"
proof -
 obtain xs part acc where u: "u=(xs,part,acc)" by (cases u) auto
 show ?thesis
 proof (cases xs)
  case Nil
  then show ?thesis using assms by (simp add: splitGlyphStepL_def u)
 next
  case (Cons c cs)
  then show ?thesis using assms bitsL_positive[of "wire c"]
    by (cases "c=sep") (auto simp: splitGlyphStepL_def u markup_rev_cost Let_def intro: bitsL_positive[unfolded Suc_le_eq[symmetric]])
 qed
qed

lemma C_splitGlyphs [wired]:
 assumes src: "C A xs" and part: "C A ys" and rest: "C A zs"
 shows "C A (\<lambda>s. splitGlyphs (xs s) sep (ys s) (zs s))"
proof -
 let ?f = "\<lambda>s. splitGlyphs (fst s) sep (fst (snd s)) (snd (snd s))"
 have step: "C wire (splitGlyphStepL sep)" unfolding splitGlyphStepL_def by wire
 have loop: "C wire ?f"
 proof (rule C_tail_id[OF step, where m="\<lambda>s. length (fst s)" and V="\<lambda>s. costL (wire s)" and K=1])
  fix u
  show "(case splitGlyphStepL sep u of Inl y \<Rightarrow> y | Inr z \<Rightarrow> ?f z) = ?f u"
    by (cases "fst u") (simp_all add: splitGlyphStepL_def split: if_splits)
 next
  fix u z assume "splitGlyphStepL sep u = Inr z"
  then show "length (fst z) < length (fst u)"
    by (cases "fst u") (auto simp: splitGlyphStepL_def Let_def split: if_splits)
 next
  show "\<And>u z. splitGlyphStepL sep u = Inr z \<Longrightarrow> costL (wire z) \<le> costL (wire u)"
    by (rule splitGlyph_cost)
 qed simp_all
 show ?thesis using C_comp[OF C_pair[OF src C_pair[OF part rest]] loop] by simp
qed

lemma C_scheme [wired]:
 "C A xs \<Longrightarrow> C A (\<lambda>s. scheme (xs s))"
 unfolding scheme_def by wire

lemma C_dnsLabel [wired]:
 "C A xs \<Longrightarrow> C A (\<lambda>s. dnsLabel (xs s))"
 unfolding dnsLabel_def by wire

lemma C_email [wired]:
 "C A xs \<Longrightarrow> C A (\<lambda>s. email (xs s))"
 unfolding email_def by wire

theorem C_autoLink [wired]:
 "C A xs \<Longrightarrow> C A (\<lambda>s. autoLink (xs s))"
 unfolding autoLink_def by wire

end
