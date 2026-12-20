theory Wire_Tag
imports Wire_Auto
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

lemma C_tagView [wired]: "C A f \<Longrightarrow> C A (\<lambda>s. tagView (f s))"
 by (simp only: wire_tagB_def)

lemma C_HeadT [wired]: "C A n \<Longrightarrow> C A (\<lambda>s. HeadT (n s))"
 unfolding wire_tagB_def tagView.simps by wire

lemma C_ListT [wired]: "C A k \<Longrightarrow> C A b \<Longrightarrow> C A (\<lambda>s. ListT (k s) (b s))"
 unfolding wire_tagB_def tagView.simps by wire

lemma C_LetterT [wired]: "C A c \<Longrightarrow> C A (\<lambda>s. LetterT (c s))"
 unfolding wire_tagB_def tagView.simps by wire

lemma C_case_tagB [wired]:
 assumes tag: "C A t" and para: "C A p"
   and head: "C A (\<lambda>s. h s (fst (snd (tagView (t s)))))"
   and rule: "C A r" and code: "C A c" and raw: "C A v" and quote: "C A q"
   and list: "C A (\<lambda>s. l s (fst (snd (snd (tagView (t s))))) (snd (snd (snd (tagView (t s))))))"
   and more: "C A m" and last: "C A z"
   and letter: "C A (\<lambda>s. a s (fst (snd (tagView (t s)))))"
 shows "C A (\<lambda>s. case t s of ParaT \<Rightarrow> p s | HeadT n \<Rightarrow> h s n | RuleT \<Rightarrow> r s | CodeT \<Rightarrow> c s
    | RawT \<Rightarrow> v s | QuoteT \<Rightarrow> q s | ListT n b \<Rightarrow> l s n b | MoreT \<Rightarrow> m s | EndT \<Rightarrow> z s | LetterT n \<Rightarrow> a s n)"
proof -
 let ?j = "\<lambda>s. fst (tagView (t s))"
 have run: "C A (\<lambda>s.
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
 assumes src: "C A u"
 shows "C A (\<lambda>s. leftW (u s))"
proof -
 let ?flag = "\<lambda>s. case u s of Inl _ \<Rightarrow> NilL | Inr _ \<Rightarrow> PairL NilL NilL"
 let ?body = "\<lambda>s. case u s of Inl x \<Rightarrow> wire x | Inr y \<Rightarrow> wire y"
 have both: "builds (\<lambda>_. True) A (\<lambda>s. PairL (?flag s) (?body s))"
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
 assumes src: "C A u"
 shows "C A (\<lambda>s. rightW (u s))"
proof -
 let ?flag = "\<lambda>s. case u s of Inl _ \<Rightarrow> NilL | Inr _ \<Rightarrow> PairL NilL NilL"
 let ?body = "\<lambda>s. case u s of Inl x \<Rightarrow> wire x | Inr y \<Rightarrow> wire y"
 have both: "builds (\<lambda>_. True) A (\<lambda>s. PairL (?flag s) (?body s))"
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
 assumes src: "C A u" and l: "C A (\<lambda>s. f s (leftW (u s)))" and r: "C A (\<lambda>s. g s (rightW (u s)))"
 shows "C A (\<lambda>s. case u s of Inl a \<Rightarrow> f s a | Inr b \<Rightarrow> g s b)"
proof -
 let ?flag = "\<lambda>s. case u s of Inl _ \<Rightarrow> NilL | Inr _ \<Rightarrow> PairL NilL NilL"
 let ?body = "\<lambda>s. case u s of Inl x \<Rightarrow> wire x | Inr y \<Rightarrow> wire y"
 have both: "builds (\<lambda>_. True) A (\<lambda>s. PairL (?flag s) (?body s))"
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

end
