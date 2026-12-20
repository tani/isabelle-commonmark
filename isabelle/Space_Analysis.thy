theory Space_Analysis
imports Paper Linear_Tape Bracket_Space Delimiter_Space
begin

section \<open>The verified bounded prefix of the document production\<close>

theorem normalize_stage_LBT:
 assumes "set xs \<subseteq> {..1114111}"
 shows "\<exists>s. reachL normDelta (normStart xs) s \<and>
             control s = Finished \<and>
             stepL normDelta s = None \<and>
             evaluate t Normalize (SourceD xs) = Some (SourceD (result s)) \<and>
             tape_size s = Suc (length xs)"
proof -
 obtain s where s: "reachL normDelta (normStart xs) s" "control s = Finished" "result s = normalize xs"
   using normalization_LBT[OF assms] by blast
 have halt: "stepL normDelta s = None"
 proof (cases s)
  case (Conf q l r out)
  with s(2) have qq: "q = Finished" by simp
  show ?thesis unfolding Conf qq by (cases r) simp_all
 qed
 have size: "tape_size s = Suc (length xs)"
   using tape_invariant[OF s(1)] by (simp add: normStart_def)
 show ?thesis by (rule exI[of _ s]) (simp add: s halt size)
qed

text \<open>Normalization has a local, single-cell implementation. The subsequent
theories refine the complete document production at grammar transitions.
CommonMark_Space combines the finite-track bounds and exports the resulting
machine separately.\<close>

export_code normDelta normStart stepL tape_size result control in Scala
 module_name LinearTape file_prefix "LinearTape"

end
