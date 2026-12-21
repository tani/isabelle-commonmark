theory CM_Tape_Inline_Find
  imports CM_Tape_Inline_Bank CM_Tape_Tail_Fields
begin

definition i_find :: "in_script \<Rightarrow> (bool \<Rightarrow> in_script) \<Rightarrow> in_script" where
  "i_find failure hit = window (IC CkOut) 2998 (\<lambda>cs.
    let candidate = ck_unresult (map i_get_ck cs) in
    clear_stack (IC CkOut) ;; use_ft (find_tail candidate) ;;
    Inspect (\<lambda>h. if h i_flag \<noteq> None then use_ft ft_direct_fields ;; hit False
      else if h (IFt FtHit) \<noteq> None then use_ft ft_cite_fields ;; hit True
      else failure))"

end
