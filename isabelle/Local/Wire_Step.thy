theory Wire_Step
imports Wire_Machine Wire_Decision
begin

section \<open>Stepping a block machine\<close>

text \<open>Unfold the control dispatch once, leaving each call to a leaf,
the path projection and the return to a parent as a separate expression.
The natural predecessor is used only in the positive-fuel branch.\<close>

lemma block_stepW:
 "block_step t b =
   (case b of
      InvokeB n fl e c ks \<Rightarrow>
       (if n=0 then Some (YieldB 0 c ks)
        else case decision t (stack_path ks) fl e c of
           StopB \<Rightarrow> Some (YieldB n c ks)
         | AdvanceB a z \<Rightarrow> Some (InvokeB (n-1) None a z (Spent#ks))
         | DescendB r s p a z \<Rightarrow> Some (InvokeB (n-1) (Some p) a z (Saved r s#ks)))
    | YieldB n c ks \<Rightarrow>
       (case ks of [] \<Rightarrow> None | k#rest \<Rightarrow>
         (case k of Spent \<Rightarrow> Some (YieldB (Suc n) c rest)
          | Saved r s \<Rightarrow> Some (InvokeB n None False (resumeB r s c) (Spent#rest)))))"
proof (cases b)
 case (InvokeB n fl e c ks)
 show ?thesis unfolding InvokeB by (cases n) (simp_all split: decisionB.splits)
next
 case (YieldB n c ks)
 show ?thesis unfolding YieldB by (cases ks) (simp, case_tac a, simp_all)
qed

theorem C_block_step: "C wire (\<lambda>b. block_step t b)"
 unfolding block_stepW by wire

end
