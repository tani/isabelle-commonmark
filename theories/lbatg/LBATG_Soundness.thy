theory LBATG_Soundness
  imports LBATG_Productions.Composition_G CommonMark_Local.Bounded_Stream
begin

definition scaleG where
 "scaleG S g = widthG g * Suc (symbol_widthL S)"

theorem runG:
 assumes "finite S" "set xs \<subseteq> S" "derivesG g (sourceL S xs) w"
 shows "successfulL (stackStates (statesS (compileG g))) (compileG g)
    (scaleG S g * Suc (length xs)) (sourceBitsL S xs) w"
 unfolding scaleG_def mult.assoc
 by (rule conjunct2[OF execS_correct], rule compileG_correct[OF assms(3)],
     rule mult_le_mono2[OF source_lengthL[OF assms(1,2)]])

theorem LBATG_sound:
 assumes fin: "finite S" and spec: "realizesG (\<lambda>xs. set xs \<subseteq> S) (sourceL S) g F"
 shows "wordMachineL S F"
proof -
 have h: "\<And>xs. set xs \<subseteq> S \<Longrightarrow> derivesG g (sourceL S xs) (F xs)"
   using spec unfolding realizesG_def by blast
 let ?Q = "stackStates (statesS (compileG g))"
 have ctl: "finite_control ?Q UNIV UNIV machineS" by (rule stack_finite[OF controlS_finite])
 show ?thesis unfolding wordMachineL_def
   by (intro exI[where x="compileG g"] exI[where x="scaleG S g"] exI[where x="?Q"]
       conjI ctl local_table_finite[OF ctl] allI impI runG[OF fin] h)
qed

theorem LBATG_to_table:
 "finite S \<Longrightarrow> realizesG (\<lambda>xs. set xs \<subseteq> S) (sourceL S) g F \<Longrightarrow> tableComputesW S F"
 by (rule LBATG_to_LBT)

end
