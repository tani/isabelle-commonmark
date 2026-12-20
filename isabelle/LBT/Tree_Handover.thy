theory Tree_Handover
imports Tree_Block_View Tree_Ref_Fields
begin

section \<open>Changing from block construction to inline traversal\<close>

definition activeBlockL where
 "activeBlockL t b \<equiv> blockDomainL t b \<and> block_step t b \<noteq> None"

abbreviation activeResultL where
 "activeResultL t b \<equiv> blockInputL t (the (block_step t b))"

lemma builds_handover_via_rev:
 assumes refs: "builds (tape_valid t)
           (\<lambda>ds. sourceL (ref_alphabet t) (encode_refs ds))
           (\<lambda>ds. sourceL (ref_alphabet t) (encode_refs (rev ds)))"
     and sibs: "builds (\<lambda>bs. set (pack_blocks bs) \<subseteq> block_cells t)
          (\<lambda>bs. sourceL (block_cells t) (pack_blocks bs))
          (\<lambda>bs. sourceL (block_cells t) (pack_blocks (rev bs)))"
 shows "builds (\<lambda>s. blockDomainL t (endBlockL s)) (\<lambda>s. blockInputL t (endBlockL s))
      (\<lambda>s. blockTickL t (endBlockL s))"
proof -
 let ?A = "\<lambda>s. blockInputL t (endBlockL s)"
 let ?P = "\<lambda>s. blockDomainL t (endBlockL s)"
 let ?ds = "\<lambda>s. rev (fst (snd (snd s)))"
 let ?bs = "\<lambda>s. rev (flushB (fst (snd s)))"
 have ds: "builds ?P ?A (\<lambda>s. sourceL (ref_alphabet t) (encode_refs (?ds s)))"
   by (rule builds_seq[where f="\<lambda>s. fst (snd (snd s))", OF builds_refsL refs])
      (rule conjunct2[OF end_validL], assumption)
 have bs: "builds ?P ?A (\<lambda>s. sourceL (block_cells t) (pack_blocks (?bs s)))"
   by (rule builds_seq[where f="\<lambda>s. flushB (fst (snd s))", OF builds_siblingsL sibs])
      (rule conjunct1[OF end_validL], assumption)
 have conv: "builds (\<lambda>x. x \<in> ref_alphabet t) (symbolL (ref_alphabet t))
        (\<lambda>x. symbolL (output_cells t) (Inl x))"
   by (rule builds_finite[OF finite_ref_alphabet inj_symbolL[OF finite_ref_alphabet]])
 have emit: "builds ?P ?A (\<lambda>s. outL t (map Inl (encode_refs (?ds s))))"
   by (rule builds_map[where h=Inl and f="symbolL (output_cells t)", OF ds conv])
      (meson ref_reverse_validL end_validL subsetD)
 have out: "builds ?P ?A (\<lambda>s. outL t (writeRefs (?ds s)))"
   unfolding writeRefs_def by (rule builds_append[OF emit builds_const])
 have res: "builds ?P ?A (\<lambda>s. PairL (outL t (writeRefs (?ds s)))
          (storeL t (EventStore (encode_refs (?ds s)) (pack_blocks (?bs s)))))"
   unfolding storeL.simps by (rule builds_fork[OF out builds_fork[OF builds_const builds_fork[OF ds bs]]])
 show ?thesis by (rule builds_replace[OF res]) (simp add: blockTickL_def pack_blocks_def)
qed

lemma builds_blockTick:
 assumes active: "builds (activeBlockL t) (blockInputL t) (activeResultL t)"
     and endp: "builds (\<lambda>s. blockDomainL t (endBlockL s)) (\<lambda>s. blockInputL t (endBlockL s))
        (\<lambda>s. blockTickL t (endBlockL s))"
 shows "builds (blockDomainL t) (blockInputL t) (blockTickL t)"
proof (rule builds_test[OF builds_block_guardL])
 let ?P = "\<lambda>b. blockDomainL t b \<and> (if block_step t b = None then NilL else doneL NilL) \<noteq> NilL"
 have run: "builds ?P (blockInputL t) (activeResultL t)"
   by (rule builds_weaken[OF active]) (auto simp: activeBlockL_def split: if_splits)
 show "builds ?P (blockInputL t) (blockTickL t)"
   by (rule builds_replace[OF builds_fork[OF builds_nil builds_fork[OF builds_nil run]]])
      (auto simp: blockTickL_def split: option.splits)
next
 let ?Q = "\<lambda>b. blockDomainL t b \<and> (if block_step t b = None then NilL else doneL NilL) = NilL"
 let ?fields = "\<lambda>b. (active_fuel b, case currentB b of Cursor s ds rows \<Rightarrow> (s,ds,rows))"
 have eq: "endBlockL (?fields b) = b" if h: "?Q b" for b
 proof -
  have "block_step t b = None" using h by (auto split: if_splits)
  then show ?thesis
  proof (cases b)
   case (InvokeB n fl e c ks)
   then show ?thesis using \<open>block_step t b = None\<close> by (cases n) (auto split: decisionB.splits)
  next
   case (YieldB n c ks)
   then show ?thesis using \<open>block_step t b = None\<close> by (cases ks rule: slots_code.cases; cases c) auto
  qed
 qed
 show "builds ?Q (blockInputL t) (blockTickL t)"
   apply (rule builds_cong[OF endp, where f="?fields"])
   subgoal for u by (subst eq[of u], assumption, erule conjunct1)
   subgoal for u by (rule arg_cong, rule sym, rule eq, assumption)
   subgoal for u by (rule arg_cong, rule sym, rule eq, assumption)
   done
qed
end
