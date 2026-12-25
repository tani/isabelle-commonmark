theory LBT_Machine
  imports Main
begin

section \<open>Local, finite-alphabet bounded transducers\<close>

text \<open>A transition reads only the control state and the scanned cell. It
  writes one symbol, moves at most one cell and appends at most one output
  symbol. A blocked move has no successor. The types need not be finite:
  the chosen control set and alphabets must be finite and closed under
  the local transition table.\<close>

datatype motion = MoveLeft | Stay | MoveRight

datatype ('q,'a,'b) instruction = Write 'q 'a motion "'b option"

type_synonym ('q,'a,'b) transition = "'q \<Rightarrow> 'a \<Rightarrow> ('q,'a,'b) instruction option"

definition finite_control :: "'q set \<Rightarrow> 'a set \<Rightarrow> 'b set \<Rightarrow> ('q,'a,'b) transition \<Rightarrow> bool" where
 "finite_control Q A B d =
    (finite Q \<and> finite A \<and> finite B \<and>
     (\<forall>q\<in>Q. \<forall>a\<in>A. \<forall>p b m outOpt.
       d q a = Some (Write p b m outOpt) \<longrightarrow>
       p\<in>Q \<and> b\<in>A \<and> (case outOpt of None \<Rightarrow> True | Some z \<Rightarrow> z\<in>B)))"

definition finite_table where
 "finite_table Q A d = {(q,a,d q a) |q a. q\<in>Q \<and> a\<in>A}"

lemma local_table_finite:
 "finite_control Q A B d \<Longrightarrow> finite (finite_table Q A d)"
 unfolding finite_control_def finite_table_def
 by (subgoal_tac "{(q,a,d q a) |q a. q\<in>Q \<and> a\<in>A} = (\<lambda>(q,a). (q,a,d q a)) ` (Q \<times> A)") auto

end
