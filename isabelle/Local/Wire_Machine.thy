theory Wire_Machine
imports Wire_Cursor
begin

section \<open>A structured representation of the live block machine\<close>

definition machineViewW where
 "machineViewW b = (modeB b, active_fuel b, firstB b, currentB b, callsB b)"

instantiation block_machine :: coded
begin
definition wire_block_machine where "wire b = wire (machineViewW b)"
instance ..
end

lemma wire_machine [simp]:
 "wire (InvokeB n fl e c ks) = wire (Some e,n,fl,c,ks)"
 "wire (YieldB n c ks) = wire (None::bool option,n,None::line option,c,ks)"
 by (simp_all add: wire_block_machine_def machineViewW_def)

lemma C_machineViewW [wired]:
 "C A f \<Longrightarrow> C A (\<lambda>s. machineViewW (f s))"
 unfolding wire_block_machine_def by assumption

lemma C_InvokeB [wired]:
 "C A n \<Longrightarrow> C A fl \<Longrightarrow> C A e \<Longrightarrow> C A c \<Longrightarrow> C A ks \<Longrightarrow>
    C A (\<lambda>s. InvokeB (n s) (fl s) (e s) (c s) (ks s))"
 by (simp only: wire_machine, wire)

lemma C_YieldB [wired]:
 "C A n \<Longrightarrow> C A c \<Longrightarrow> C A ks \<Longrightarrow> C A (\<lambda>s. YieldB (n s) (c s) (ks s))"
 by (simp only: wire_machine, wire)

lemma C_modeB [wired]:
 "C A f \<Longrightarrow> C A (\<lambda>s. modeB (f s))"
 using C_fst[OF C_machineViewW] by (simp add: machineViewW_def)

lemma C_active_fuel [wired]:
 "C A f \<Longrightarrow> C A (\<lambda>s. active_fuel (f s))"
 using C_fst[OF C_snd[OF C_machineViewW]] by (simp add: machineViewW_def)

lemma C_firstB [wired]:
 "C A f \<Longrightarrow> C A (\<lambda>s. firstB (f s))"
 using C_fst[OF C_snd[OF C_snd[OF C_machineViewW]]] by (simp add: machineViewW_def)

lemma C_currentB [wired]:
 "C A f \<Longrightarrow> C A (\<lambda>s. currentB (f s))"
 using C_fst[OF C_snd[OF C_snd[OF C_snd[OF C_machineViewW]]]] by (simp add: machineViewW_def)

lemma C_callsB [wired]:
 "C A f \<Longrightarrow> C A (\<lambda>s. callsB (f s))"
 using C_snd[OF C_snd[OF C_snd[OF C_snd[OF C_machineViewW]]]] by (simp add: machineViewW_def)

lemma C_case_machineW [wired]:
 assumes "C A f"
     "C A (\<lambda>s. i s (active_fuel (f s)) (firstB (f s)) (the (modeB (f s))) (currentB (f s)) (callsB (f s)))"
     "C A (\<lambda>s. y s (active_fuel (f s)) (currentB (f s)) (callsB (f s)))"
 shows "C A (\<lambda>s. case f s of InvokeB n fl e c ks \<Rightarrow> i s n fl e c ks | YieldB n c ks \<Rightarrow> y s n c ks)"
 by (rule builds_change[OF C_if[OF C_none[OF C_modeB[OF assms(1)]] assms(3) assms(2)]],
     rename_tac s, case_tac "f s") simp_all

end
