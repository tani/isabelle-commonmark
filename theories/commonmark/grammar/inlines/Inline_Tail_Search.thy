theory Inline_Tail_Search
  imports RTG.RTG_Syntax Inline_Bank Link_Tail_Fields
begin

rtg_fragment i_find :: "in_phrase \<Rightarrow> (bool \<Rightarrow> in_phrase) \<Rightarrow> in_phrase" where
  "i_find failure hit" ::=
    bind_top "window (IC CkOut) 2998" "cs" (
      let_top "candidate" "ck_unresult (map i_get_ck cs)" (
        \<open>clear_stack (IC CkOut)\<close>
        \<open>use_ft (find_tail candidate)\<close>
        inspect "h" (
          when_top "h i_flag \<noteq> None"
            (\<open>use_ft ft_direct_fields\<close> \<open>hit False\<close>)
          otherwise_top (
            when_top "h (IFt FtHit) \<noteq> None"
              (\<open>use_ft ft_cite_fields\<close> \<open>hit True\<close>)
            otherwise_top (failure)))))
rtg_end

end
