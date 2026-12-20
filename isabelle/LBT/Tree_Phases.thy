theory Tree_Phases
imports Tree_Entry Tree_Events Tree_Finish
begin

section \<open>Routing by the outer constructor\<close>

definition blockDomainL where
 "blockDomainL t b \<equiv> reachableL t (BlockStore (machine_code b))"

abbreviation blockInputL where
 "blockInputL t b \<equiv> sourceL (machine_alphabet t) (machine_code b)"

definition blockTickL where
 "blockTickL t b =
   (case block_step t b of
      Some u \<Rightarrow> PairL (outL t []) (storeL t (BlockStore (machine_code u)))
    | None \<Rightarrow> PairL (outL t (fst (handover b))) (storeL t (saveCM (snd (handover b)))))"

lemma blockTickL_correct:
 "decisionL t (BlockStore (machine_code b)) = blockTickL t b"
 unfolding decisionL_def blockTickL_def
 by (cases "handover b") (simp split: option.splits)

lemma builds_blocks:
 assumes block: "builds (blockDomainL t) (blockInputL t) (blockTickL t)"
 shows "builds (\<lambda>u. reachableL t u \<and> (\<exists>w. u=BlockStore w)) (storeL t) (decisionL t)"
proof -
 let ?P = "\<lambda>u. reachableL t u \<and> (\<exists>w. u=BlockStore w)"
 let ?f = "\<lambda>u. case u of BlockStore w \<Rightarrow> unpack_machine w | _ \<Rightarrow> startBlock []"
 have code: "u = BlockStore (machine_code (?f u))" if cond: "?P u" for u
 proof -
  obtain q where q: "u = saveCM q" using reachableL_task[OF conjunct1[OF cond]] by blast
  show ?thesis using q cond by (cases q) auto
 qed
 have sub: "blockDomainL t (?f u)" if "?P u" for u
    unfolding blockDomainL_def using code[OF that] that by metis
 have get: "builds ?P (storeL t) (\<lambda>u. blockInputL t (?f u))"
 proof -
  have b: "builds ?P (storeL t) (\<lambda>u. PairL NilL (blockInputL t (?f u)))"
  proof (rule builds_replace[OF builds_id])
   fix u assume a: "?P u"
   show "storeL t u = PairL NilL (blockInputL t (?f u))"
    using arg_cong[OF code[OF a], of "storeL t"] by (simp only: storeL.simps)
  qed
  show ?thesis by (rule builds_right[OF b])
 qed
 show ?thesis
 proof (rule builds_replace[OF builds_seq[OF get block sub]])
  fix u assume a: "?P u"
  show "blockTickL t (?f u) = decisionL t u"
   using arg_cong[OF code[OF a], of "decisionL t"] by (simp only: blockTickL_correct)
 qed
qed

theorem builds_phases:
 assumes block: "builds (blockDomainL t) (blockInputL t) (blockTickL t)"
     and scan: "builds (scannerDomain t) (storeL t) (decisionL t)"
 shows "builds (reachableL t) (storeL t) (decisionL t)"
proof -
 let ?tag = "\<lambda>u. case storeL t u of NilL \<Rightarrow> NilL | PairL a b \<Rightarrow> a"
 let ?rest = "\<lambda>u. case storeL t u of NilL \<Rightarrow> NilL | PairL a b \<Rightarrow> b"
 have tag: "builds P (storeL t) ?tag" for P
   by (rule builds_left[where C="?rest"], rule builds_replace[OF builds_id],
       rename_tac u, case_tac u) simp_all
 show ?thesis
   apply (rule builds_equal[OF tag, where a=NilL])
   subgoal by (rule builds_weaken[OF builds_blocks[OF block]], rename_tac u, case_tac u) auto
   apply (rule builds_equal[OF tag, where a="doneL NilL"])
   subgoal by (rule builds_weaken[OF builds_events], rename_tac u, case_tac u)
     (auto intro: reachableL_event)
   by (rule builds_weaken[OF scan], rename_tac u, case_tac u)
     (auto simp: scannerDomain_def)
qed
end
