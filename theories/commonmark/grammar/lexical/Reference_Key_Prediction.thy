theory Reference_Key_Prediction
  imports Reference_Choice RTG.RTG_Syntax
begin

rtg_render prediction :: "source \<Rightarrow> (source \<times> nat) option" where
  "prediction src" ::=
    "map_option (\<lambda>(key,n). (key,n-2)) (label_decision (scalar_of (ASCII ''['') # src))"
rtg_end

rtg_render verify_prediction :: "(source \<times> nat) option \<Rightarrow> nat \<Rightarrow> source option" where
  "verify_prediction p n" ::=
    "(case p of None \<Rightarrow> None | Some (key,k) \<Rightarrow> if k = n then Some key else None)"
rtg_end

rtg_render choose_after :: "source option \<Rightarrow> source \<Rightarrow> (source \<times> nat) option" where
  "choose_after key after" ::=
    "(if choice_collapsed after then map_option (\<lambda>k. (k,2)) key
      else (case label_decision after of Some x \<Rightarrow> Some x
      | None \<Rightarrow> map_option (\<lambda>k. (k,0)) key))"
rtg_end

end
