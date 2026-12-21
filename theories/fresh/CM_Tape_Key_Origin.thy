theory CM_Tape_Key_Origin
  imports CM_Tape_Reference_Choice
begin

definition prediction :: "source \<Rightarrow> (source \<times> nat) option" where
  "prediction src = map_option (\<lambda>(key,n). (key,n-2)) (label_decision (scalar_of 91 # src))"

definition verify_prediction :: "(source \<times> nat) option \<Rightarrow> nat \<Rightarrow> source option" where
  "verify_prediction p n = (case p of None \<Rightarrow> None | Some (key,k) \<Rightarrow> if k = n then Some key else None)"

definition choose_after :: "source option \<Rightarrow> source \<Rightarrow> (source \<times> nat) option" where
  "choose_after key after =
    (if choice_collapsed after then map_option (\<lambda>k. (k,2)) key
     else (case label_decision after of Some x \<Rightarrow> Some x
       | None \<Rightarrow> map_option (\<lambda>k. (k,0)) key))"

end
