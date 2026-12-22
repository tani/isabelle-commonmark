theory Tape_Inline
  imports Tape_Inline_Ops Tape_Inline_Front Tape_Inline_Find Tape_Inline_Wrap
begin

section \<open>Inline pass over a source field and the definition archive\<close>

definition i_ordinary :: in_script where
  "i_ordinary = (i_lex ;; use_b b_join)"

definition i_begin :: "bool \<Rightarrow> in_script" where
  "i_begin img = (i_eat (if img then 2 else 1) (scalar_of 91) ;;
     Put i_acc (IStack (BO img True)) ;; use_ck ck_open)"

definition i_hit :: "bool \<Rightarrow> bool \<Rightarrow> in_script" where
  "i_hit img cite = (use_b (b_commit img) ;; use_e e_resolve ;; i_wrap_join img cite)"

definition i_close :: "bool \<Rightarrow> bool \<Rightarrow> in_script" where
  "i_close img act = (use_ck ck_close ;; i_eat 1 (scalar_of 93) ;;
      (if img \<or> act then i_find (use_b (b_fail img)) (i_hit img)
       else clear_stack (IC CkOut) ;; use_b (b_fail img)))"

definition i_right :: in_script where
  "i_right = (use_b b_split ;; Inspect (\<lambda>v. case v i_acc of
     Some (IStack (BO img act)) \<Rightarrow> i_close img act | _ \<Rightarrow> use_b b_join ;; i_ordinary))"

fun i_pick :: "in_cell list \<Rightarrow> in_script" where
  "i_pick [] = Skip"
| "i_pick (x#xs) = (if x = ISrc (scalar_of 91) then i_begin False
     else if x = ISrc (scalar_of 33) \<and> xs = [ISrc (scalar_of 91)] then i_begin True
     else if x = ISrc (scalar_of 93) then i_right else i_ordinary)"

definition i_step :: in_script where "i_step = window i_src 2 i_pick"

definition i_scan :: in_script where "i_scan = Loop (Consume i_src) (\<lambda>v. v i_src \<noteq> None) i_step"

definition i_finish :: in_script where
  "i_finish = (i_clean ;; use_b b_finish ;; use_e e_resolve)"

definition inline_field :: in_script where
  "inline_field = (use_ck ck_start ;; i_scan ;; i_finish)"

end
