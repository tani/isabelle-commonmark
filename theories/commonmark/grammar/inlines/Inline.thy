theory Inline
  imports Inline_Ops Inline_Front Inline_Find Inline_Wrap
begin

section \<open>Inline pass over a source field and the definition archive\<close>

definition i_ordinary :: in_phrase where
  "i_ordinary = (i_lex ;; use_b b_join)"

definition i_begin :: "bool \<Rightarrow> in_phrase" where
  "i_begin img = (i_eat (if img then 2 else 1) (scalar_of 91) ;;
     Store i_acc (IStack (BO img True)) ;; use_ck ck_open)"

definition i_hit :: "bool \<Rightarrow> bool \<Rightarrow> in_phrase" where
  "i_hit img cite = (use_b (b_commit img) ;; use_e e_resolve ;; i_wrap_join img cite)"

definition i_close :: "bool \<Rightarrow> bool \<Rightarrow> in_phrase" where
  "i_close img act = (use_ck ck_close ;; i_eat 1 (scalar_of 93) ;;
      (if img \<or> act then i_find (use_b (b_fail img)) (i_hit img)
       else clear_stack (IC CkOut) ;; use_b (b_fail img)))"

definition i_right :: in_phrase where
  "i_right = (use_b b_split ;; Predict (\<lambda>v. case v i_acc of
     Some (IStack (BO img act)) \<Rightarrow> i_close img act | _ \<Rightarrow> use_b b_join ;; i_ordinary))"

text \<open>The selection made by the first two source cells is a tag. The tag is the
  only place where the dispatch is decided; the phrase and every description of a
  local scan step are eliminations of it.\<close>

datatype i_tag = TagNone | TagOpen bool | TagClose | TagPlain

fun i_tag_of :: "in_cell list \<Rightarrow> i_tag" where
  "i_tag_of [] = TagNone"
| "i_tag_of (x#xs) = (if x = ISrc (scalar_of 91) then TagOpen False
     else if x = ISrc (scalar_of 33) \<and> xs = [ISrc (scalar_of 91)] then TagOpen True
     else if x = ISrc (scalar_of 93) then TagClose else TagPlain)"

definition i_alt :: "i_tag \<Rightarrow> in_phrase" where
  "i_alt t = (case t of TagNone \<Rightarrow> Silent | TagOpen img \<Rightarrow> i_begin img
     | TagClose \<Rightarrow> i_right | TagPlain \<Rightarrow> i_ordinary)"

definition i_pick :: "in_cell list \<Rightarrow> in_phrase" where
  "i_pick xs = i_alt (i_tag_of xs)"

lemma i_pick_Nil [simp]: "i_pick [] = Silent"
  by (simp add: i_pick_def i_alt_def)

lemma i_pick_Cons [simp]: "i_pick (x#xs) = (if x = ISrc (scalar_of 91) then i_begin False
     else if x = ISrc (scalar_of 33) \<and> xs = [ISrc (scalar_of 91)] then i_begin True
     else if x = ISrc (scalar_of 93) then i_right else i_ordinary)"
  by (simp add: i_pick_def i_alt_def split: if_splits)

lemmas i_pick_simps = i_pick_Nil i_pick_Cons

definition i_step :: in_phrase where "i_step = window i_src 2 i_pick"

definition i_scan :: in_phrase where "i_scan = Repeat (Consume i_src) (\<lambda>v. v i_src \<noteq> None) i_step"

definition i_finish :: in_phrase where
  "i_finish = (i_clean ;; use_b b_finish ;; use_e e_resolve)"

definition inline_field :: in_phrase where
  "inline_field = (use_ck ck_start ;; i_scan ;; i_finish)"

end
