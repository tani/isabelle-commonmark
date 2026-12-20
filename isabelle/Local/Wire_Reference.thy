theory Wire_Reference
imports Wire_Entity
begin

section \<open>Reference labels and link targets\<close>

subsection \<open>Escaped fields\<close>

text \<open>The closing character, forbidden characters and the title flag
are data. The same scan therefore handles the varying quote marks in
titles and the fixed delimiters in labels and destinations.\<close>

type_synonym enclosedStateW = "glyphs \<times> nat \<times> glyphs \<times> bool \<times> bool \<times> glyphs"

definition enclosedStepW :: "enclosedStateW \<Rightarrow> glyphs reading + enclosedStateW" where
 "enclosedStepW = (\<lambda>(xs,stop,banned,title,esc,acc).
    case xs of [] \<Rightarrow> Inl None | c#cs \<Rightarrow>
     if esc \<and> punct c then Inr (cs,stop,banned,title,False,c#acc)
     else if c=stop then Inl (Some (rev acc,cs))
     else if has banned c \<or> (title \<and> c=lf \<and> at0 (dropWhile horizontal cs)=lf)
       then Inl None
     else Inr (cs,stop,banned,title,c=slash,c#acc))"

lemma C_enclosed_loop:
 "C wire (\<lambda>(xs,stop,banned,title,esc,acc). enclosed xs stop banned title esc acc)"
proof (rule C_tail_list[where step=enclosedStepW and D=2])
 show "C wire enclosedStepW" unfolding enclosedStepW_def by wire
next
 fix u
 show "(case enclosedStepW u of Inl y \<Rightarrow> y
        | Inr z \<Rightarrow> (\<lambda>(xs,stop,banned,title,esc,acc). enclosed xs stop banned title esc acc) z)
       = (\<lambda>(xs,stop,banned,title,esc,acc). enclosed xs stop banned title esc acc) u"
   by (cases u, rename_tac xs stop banned title esc acc, case_tac xs)
      (simp_all add: enclosedStepW_def split: if_splits)
next
 show "\<And>u z. enclosedStepW u = Inr z \<Longrightarrow> length (fst z) < length (fst u)"
   by (auto simp: enclosedStepW_def split: if_splits prod.splits list.splits)
next
 show "\<And>u z. enclosedStepW u = Inr z \<Longrightarrow> costL (wire z) \<le> costL (wire u) + 2"
   by (auto simp: enclosedStepW_def wire_bool_def split: if_splits prod.splits list.splits; arith)
qed

lemma C_enclosed [wired]:
 assumes "C A xs" "C A stop" "C A banned" "C A title" "C A esc" "C A acc"
 shows "C A (\<lambda>s. enclosed (xs s) (stop s) (banned s) (title s) (esc s) (acc s))"
proof -
 have src: "C A (\<lambda>s. (xs s,stop s,banned s,title s,esc s,acc s))" by (wire assms)
 show ?thesis using C_comp[OF src C_enclosed_loop] by simp
qed

subsection \<open>Label normalization\<close>

text \<open>A deferred space has unary cost 65, plus one cell for the list
constructor. Two further cells cover a change to the pending flag.\<close>

type_synonym collapseStateW = "glyphs \<times> bool \<times> glyphs"

definition collapseStepW :: "collapseStateW \<Rightarrow> glyphs + collapseStateW" where
 "collapseStepW = (\<lambda>(xs,pending,acc).
    case xs of [] \<Rightarrow> Inl (rev acc) | c#cs \<Rightarrow>
      if white c then Inr (cs,acc\<noteq>[],acc)
      else Inr (cs,False,c # (if pending then sp#acc else acc)))"

lemma C_collapse_loop:
 "C wire (\<lambda>(xs,pending,acc). collapse xs pending acc)"
 apply (rule C_tail_list[where step=collapseStepW and D=68])
 subgoal unfolding collapseStepW_def by wire
 subgoal for u by (cases u, rename_tac xs p acc, case_tac xs)
   (simp_all add: collapseStepW_def split: if_splits)
 subgoal by (auto simp: collapseStepW_def split: if_splits prod.splits list.splits)
 by (auto simp: collapseStepW_def wire_bool_def wire_nat_def widthTree_cost
           split: if_splits prod.splits list.splits; arith)

lemma C_collapse [wired]:
 assumes "C A xs" "C A pending" "C A acc"
 shows "C A (\<lambda>s. collapse (xs s) (pending s) (acc s))"
 using C_comp[OF C_pair[OF assms(1) C_pair[OF assms(2,3)]] C_collapse_loop] by simp

lemma C_label [wired]: "C A xs \<Longrightarrow> C A (\<lambda>s. label t (xs s))"
 unfolding label_def by wire

subsection \<open>Balanced parentheses in destinations\<close>

text \<open>Transferring a character permits one extra unit of nesting and
a change to the escape flag. Each costs two cells.\<close>

type_synonym balancedStateW = "glyphs \<times> nat \<times> bool \<times> glyphs"

definition balancedStepW :: "balancedStateW \<Rightarrow> glyphs reading + balancedStateW" where
 "balancedStepW = (\<lambda>(xs,d,esc,acc).
   case xs of [] \<Rightarrow> Inl (if d=0 then Some (rev acc,[]) else None)
   | c#cs \<Rightarrow>
     if esc \<and> punct c then Inr (cs,d,False,c#acc)
     else if c \<le> 32 \<or> c=127 \<or> (c=41 \<and> d=0) then
        Inl (if d=0 then Some (rev acc,c#cs) else None)
     else Inr (cs,if c=40 then d+1 else if c=41 then d-1 else d,c=slash,c#acc))"

lemma C_balanced_loop:
 "C wire (\<lambda>(xs,d,esc,acc). balanced xs d esc acc)"
 apply (rule C_tail_list[where step=balancedStepW and D=4])
 subgoal unfolding balancedStepW_def by wire
 subgoal for u by (cases u, rename_tac xs d esc acc, case_tac xs)
   (simp_all add: balancedStepW_def split: if_splits)
 subgoal by (auto simp: balancedStepW_def split: if_splits prod.splits list.splits)
 by (auto simp: balancedStepW_def wire_bool_def wire_nat_def widthTree_cost
           split: if_splits prod.splits list.splits; arith)

lemma C_balanced [wired]:
 assumes "C A xs" "C A d" "C A esc" "C A acc"
 shows "C A (\<lambda>s. balanced (xs s) (d s) (esc s) (acc s))"
 using C_comp[OF C_pair[OF assms(1) C_pair[OF assms(2) C_pair[OF assms(3,4)]]]
                 C_balanced_loop] by simp

subsection \<open>Link targets and definitions\<close>

lemma C_finish [wired]:
 assumes src: "C A xs" shows "C A (\<lambda>s. finish e (xs s))"
proof (cases e)
 case RightParen show ?thesis unfolding RightParen finish.simps by (wire src)
next
 case LineEnd show ?thesis unfolding LineEnd finish.simps by (wire src)
qed

lemma C_destination [wired]:
 "C A xs \<Longrightarrow> C A (\<lambda>s. destination t (xs s))"
 unfolding destination_def by wire

lemma C_titled [wired]:
 "C A url \<Longrightarrow> C A xs \<Longrightarrow> C A (\<lambda>s. titled t e (url s) (xs s))"
 unfolding titled_def by wire

lemma C_linkBody [wired]:
 "C A xs \<Longrightarrow> C A (\<lambda>s. linkBody t e (xs s))"
 unfolding linkBody_def by wire

lemma C_inlineTarget [wired]:
 "C A xs \<Longrightarrow> C A (\<lambda>s. inlineTarget t (xs s))"
 unfolding inlineTarget_def by wire

lemma C_referenceDef [wired]:
 "C A xs \<Longrightarrow> C A (\<lambda>s. referenceDef t (xs s))"
 unfolding referenceDef_def by wire

end
