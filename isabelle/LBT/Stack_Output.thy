theory Stack_Output
imports Stack_Tape Stack_Control Tree_Bits
begin

section \<open>Streaming the result of a stack program\<close>

text \<open>The first stack contains the first output bit at its top.  A final
loop emits each bit before popping it.  It neither allocates another copy
on the work tape nor reads the append-only output.\<close>

definition drainS :: progS where
 "drainS = WhileS (\<lambda>t. t W \<noteq> None)
    (SeqS (IfS (\<lambda>t. t W = Some True) (DoS (EmitS True)) (DoS (EmitS False)))
          (DoS (PopS W)))"

definition outputS :: "progS \<Rightarrow> progS" where
 "outputS p = SeqS p drainS"

lemma emitS_top:
 assumes fit: "Suc (length bs) \<le> k"
 shows "execS k (IfS (\<lambda>t. t W = Some True) (DoS (EmitS True)) (DoS (EmitS False)))
         (bank (b#bs)) [b] (bank (b#bs))"
proof -
 have emit: "execS k (DoS (EmitS b)) (bank (b#bs)) [b] (bank (b#bs))"
   using execS.act[where k=k and a="EmitS b" and m="bank (b#bs)"] fit by simp
 show ?thesis
 proof (cases b)
  case True
  show ?thesis
   by (rule execS.yes) (simp add: topsS_def bank_def True, use emit True in simp)
 next
  case False
  show ?thesis
   by (rule execS.no) (simp add: topsS_def bank_def False, use emit False in simp)
 qed
qed

lemma drainS_exec:
 assumes "length bs \<le> k"
 shows "execS k drainS (bank bs) bs (bank [])"
 using assms
proof (induction bs)
 case Nil
 show ?case unfolding drainS_def
   by (rule execS.stop) (simp_all add: topsS_def bank_def fitsS_def)
next
 case (Cons b bs)
 have fit: "Suc (length bs) \<le> k" using Cons.prems by simp
 have rest: "execS k drainS (bank bs) bs (bank [])" using Cons.IH fit by simp
 have body: "execS k (SeqS (IfS (\<lambda>t. t W = Some True) (DoS (EmitS True)) (DoS (EmitS False)))
             (DoS (PopS W))) (bank (b#bs)) [b] (bank bs)"
   using execS.seq[OF emitS_top[OF fit, where b=b] popL[OF fit, where b=b]] by simp
 show ?case unfolding drainS_def
   using execS.loop[OF _ body rest[unfolded drainS_def]]
   by (simp add: topsS_def bank_def)
qed

theorem outputS_exec:
 assumes run: "actsL k p xs ys"
 shows "execS k (outputS p) (bank xs) ys (bank [])"
proof -
 have "length ys \<le> k" using execS_fits[OF run] by simp
 then show ?thesis using execS.seq[OF run drainS_exec[of ys k]] by (simp add: outputS_def)
qed

section \<open>Deterministic local execution\<close>

lemma reachL_first:
 assumes path: "reachL d s t" and first: "stepL d s = Some u"
 shows "s=t \<or> reachL d u t"
 using path first
proof (induction rule: reachL.induct)
 case refl
 then show ?case by simp
next
 case (extend s r v)
 show ?case
 proof (cases "s=r")
  case True
  then have "u=v" using extend.prems extend.hyps(2) by simp
  then show ?thesis by (simp add: reachL.refl)
 next
  case False
  then have tail: "reachL d u r" using extend.IH extend.prems by blast
  show ?thesis using reachL.extend[OF tail extend.hyps(2)] by blast
 qed
qed

lemma reachL_to_halt:
 assumes halt: "reachL d s t" "stepL d t = None" and path: "reachL d s u"
 shows "reachL d u t"
 using path halt(1)
proof (induction rule: reachL.induct)
 case refl
 then show ?case by simp
next
 case (extend s r v)
 show ?case using reachL_first[OF extend.IH[OF extend.prems] extend.hyps(2)] halt(2) extend.hyps(2) by auto
qed

lemma reachL_from_halt:
 assumes "reachL d s t" "stepL d s = None"
 shows "s=t"
 using assms by (induction rule: reachL.induct) auto

abbreviation machineS where "machineS \<equiv> stackDelta controlS"

text \<open>Every reachable configuration has the prescribed size and uses
the fixed alphabets. From every such configuration the same terminal
configuration is reachable, excluding spurious stops at tape boundaries.\<close>

definition successfulL where
 "successfulL Q p k xs ys \<longleftrightarrow>
   (let s = stackConfig k [p] (bank xs) [] in
     length xs \<le> k \<and> alphabet_ok Q UNIV UNIV s \<and>
     (\<exists>t. reachL machineS s t \<and> stepL machineS t = None \<and> control t = ([],AtTop) \<and> result t = ys \<and>
       (\<forall>u. reachL machineS s u \<longrightarrow>
         tape_size u = Suc k \<and> alphabet_ok Q UNIV UNIV u \<and>
         reachL machineS u t \<and> (stepL machineS u = None \<longrightarrow> u=t))))"

theorem outputS_correct:
 assumes run: "actsL k p xs ys"
 shows "finite_control (stackStates (statesS (outputS p))) UNIV UNIV machineS \<and>
        successfulL (stackStates (statesS (outputS p))) (outputS p) k xs ys"
proof -
 let ?Q = "stackStates (statesS (outputS p))"
 let ?s = "stackConfig k [outputS p] (bank xs) []"
 let ?t = "stackConfig k [] (bank []) (rev ys)"
 have fin: "finite_control ?Q UNIV UNIV machineS"
   by (rule stack_finite[OF controlS_finite])
 have init: "alphabet_ok ?Q UNIV UNIV ?s" by simp
 have lim: "length xs \<le> k" using execS_fits[OF run] by simp
 have path: "reachL machineS ?s ?t"
   using stack_run[OF controlS_correct[OF outputS_exec[OF run]], where out="[]"] by simp
 have stop: "stepL machineS ?t = None" by (rule stack_stop) simp
 have inv: "\<forall>u. reachL machineS ?s u \<longrightarrow>
    tape_size u = Suc k \<and> alphabet_ok ?Q UNIV UNIV u \<and>
    reachL machineS u ?t \<and> (stepL machineS u = None \<longrightarrow> u=?t)"
 proof (intro allI impI)
  fix u assume h: "reachL machineS ?s u"
  have tail: "reachL machineS u ?t" by (rule reachL_to_halt[OF path stop h])
  show "tape_size u = Suc k \<and> alphabet_ok ?Q UNIV UNIV u \<and>
        reachL machineS u ?t \<and> (stepL machineS u = None \<longrightarrow> u=?t)"
    using tape_invariant[OF h] local_alphabet_invariant[OF h fin init] tail
          reachL_from_halt[OF tail] by simp
 qed
 show ?thesis unfolding successfulL_def Let_def
   by (intro conjI fin lim init exI[where x="?t"] path stop inv) (simp_all add: stackConfig_def)
qed

lemma successfulL_raw:
 assumes run: "successfulL Q p k xs ys"
 defines "s \<equiv> Conf ([p],AtTop) []
      (markFirst True (map bitColumn xs @ replicate (Suc k - length xs) blankColumn)) []"
 shows "\<exists>t. reachL machineS s t \<and> stepL machineS t = None \<and> control t = ([],AtTop) \<and> result t = ys \<and>
   (\<forall>u. reachL machineS s u \<longrightarrow> tape_size u = Suc k \<and> alphabet_ok Q UNIV UNIV u)"
proof -
 have fit: "length xs \<le> k" using run unfolding successfulL_def Let_def by blast
 have init: "stackConfig k [p] (bank xs) [] = s"
   unfolding bank_def s_def by (rule stack_input[OF fit])
 show ?thesis using run unfolding successfulL_def Let_def init by blast
qed

section \<open>One finite machine for all inputs\<close>

definition classicalL :: "('a \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> bool list) \<Rightarrow> ('a \<Rightarrow> bool list) \<Rightarrow> bool" where
 "classicalL P A f \<longleftrightarrow> (\<exists>p K Q.
   finite_control Q UNIV UNIV machineS \<and> finite (finite_table Q UNIV machineS) \<and>
   (\<forall>x. P x \<longrightarrow> successfulL Q p (K * length (A x)) (A x) (f x)))"

theorem actsL_classical:
 assumes run: "\<And>x. P x \<Longrightarrow> actsL (K * length (A x)) p (A x) (f x)"
 shows "classicalL P A f"
proof -
 let ?Q = "stackStates (statesS (outputS p))"
 have fin: "finite_control ?Q UNIV UNIV machineS"
   by (rule stack_finite[OF controlS_finite])
 show ?thesis unfolding classicalL_def
   by (intro exI[where x="outputS p"] exI[where x=K] exI[where x="?Q"]
             conjI fin local_table_finite[OF fin] allI impI)
      (rule conjunct2[OF outputS_correct], rule run, assumption)
qed

theorem classicalL_intro:
 assumes "\<exists>p K. \<forall>x. P x \<longrightarrow> actsL (K * length (A x)) p (A x) (f x)"
 shows "classicalL P A f"
 using assms by (blast intro: actsL_classical)

end
