theory Tree_Red_Dispatch
imports Tree_Red_Other Tree_Red_Find
begin

section \<open>Branching on the phase of delimiter reduction\<close>

theorem builds_redActionL:
 "builds small_red (redDataL t) (redActionL t)"
proof -
 let ?tag = "\<lambda>s. case redDataL t s of NilL \<Rightarrow> NilL | PairL a b \<Rightarrow> a"
 let ?fields = "\<lambda>s. case redDataL t s of NilL \<Rightarrow> NilL | PairL a b \<Rightarrow> b"
 have tag: "builds P (redDataL t) ?tag" for P
   by (rule builds_left[where C="?fields"], rule builds_change[OF builds_id],
       rename_tac s, case_tac s) simp_all
 show ?thesis
   apply (rule builds_equal[OF tag, where a=NilL])
   subgoal by (rule builds_weaken[OF builds_scanL], rename_tac s, case_tac s)
              (auto simp: numeral_eq_Suc)
   apply (rule builds_equal[OF tag, where a="widthTree 1"])
   subgoal by (rule builds_weaken[OF builds_closeL], rename_tac s, case_tac s)
              (auto simp: numeral_eq_Suc)
   apply (rule builds_equal[OF tag, where a="widthTree 2"])
   subgoal by (rule builds_weaken[OF builds_findL], rename_tac s, case_tac s)
              (auto simp: numeral_eq_Suc)
   by (rule builds_weaken[OF builds_doneL], rename_tac s, case_tac s)
      (auto simp: numeral_eq_Suc)
qed

end
