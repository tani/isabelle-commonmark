theory Tree_Red_Run
imports Tree_Red_Bound Tree_Finish Tree_Classical
begin

section \<open>Executing the emphasis machine at a fixed capacity\<close>

lemma red_to_loopL:
 assumes steps: "red_steps B r y"
  and end_state: "y = RDone vs"
  and small: "small_red r"
  and step: "\<And>s. small_red s \<Longrightarrow> reduction_mass s \<le> B \<Longrightarrow>
            evalL k p (redDataL t s) (redActionL t s)"
 shows "evalL k (LoopL p) (redDataL t r) (bodyL t vs)"
 using steps end_state small
proof (induction rule: red_steps.induct)
 case (stop s)
 have h: "evalL k p (redDataL t s) (doneL (bodyL t vs))"
  using step[OF stop.prems(2) stop.hyps] by (simp add: redActionL_def stop.prems(1))
 show ?case by (rule evalL.stop[OF h])
next
 case (advance s u y)
 have h: "evalL k p (redDataL t s) (moreL (redDataL t u))"
  using step[OF advance.prems(2) advance.hyps(1)] by (simp add: redActionL_def advance.hyps(2))
 show ?case by (rule evalL.again[OF h advance.IH[OF advance.prems(1)
            small_red_next[OF advance.prems(2) advance.hyps(2)]]])
qed

lemma builds_reduceL:
 assumes read: "builds (resolveDomainL t) (\<lambda>ps. tokensL t (enc_stack ps))
      (\<lambda>ps. stackL t (rev (map compact_piece ps)))"
 and tick: "builds small_red (redDataL t) (redActionL t)"
 shows "builds (resolveDomainL t) (\<lambda>ps. tokensL t (enc_stack ps))
          (\<lambda>ps. bodyL t (resolveRuns ps))"
proof -
 let ?init = "\<lambda>ps. RScan [] (rev (map compact_piece ps))"
 let ?A = "\<lambda>ps. tokensL t (enc_stack ps)"
 have init: "builds (resolveDomainL t) ?A (\<lambda>ps. redDataL t (?init ps))"
   unfolding redDataL.simps by (rule builds_fork[OF builds_const builds_fork[OF builds_const read]])
 obtain p a where first: "\<And>ps. resolveDomainL t ps \<Longrightarrow>
         evalL (a * costL (?A ps)) p (?A ps) (redDataL t (?init ps))"
   using init by (elim buildsE) blast
 obtain q b where tick_eval: "\<And>r. small_red r \<Longrightarrow>
      evalL (b * costL (redDataL t r)) q (redDataL t r) (redActionL t r)"
   using tick by (elim buildsE) blast
 obtain c where cost: "\<And>r. costL (redDataL t r) \<le> c * Suc (reduction_mass r)"
   using redData_bound[of t] by blast
 let ?K = "a + b * c * 3"
 show ?thesis
 proof (rule buildsI[where p="ThenL p (LoopL q)" and c="?K"])
  fix ps assume dom: "resolveDomainL t ps"
  let ?k = "?K * costL (?A ps)"
  have marks: "mark d = 42 \<or> mark d = 95" if "Run d k \<in> set ps" for d k
   using that dom unfolding resolveDomainL_def by auto
  have small: "small_red (?init ps)"
   by (rule conjunct1[OF reduction_prefix_bound[OF marks red_reaches.start]])
  have start: "evalL ?k p (?A ps) (redDataL t (?init ps))"
   by (rule evalL_mono[OF first[OF dom]]) (simp add: add_mult_distrib)
  have one: "evalL ?k q (redDataL t s) (redActionL t s)"
     if h: "small_red s" "reduction_mass s \<le> 3 * stack_mass ps" for s
  proof -
   have l: "Suc (reduction_mass s) \<le> 3 * costL (?A ps)"
     using h(2) stack_mass_lowerL[of ps t] by arith
   have z: "b * costL (redDataL t s) \<le> b * (c * (3 * costL (?A ps)))"
    by (rule mult_le_mono2, rule order_trans[OF cost mult_le_mono2[OF l]])
   show ?thesis apply (rule evalL_mono[OF tick_eval[OF h(1)]], rule order_trans[OF z])
       unfolding add_mult_distrib mult.assoc by (rule le_add2)
  qed
  show "evalL ?k (ThenL p (LoopL q)) (?A ps) (bodyL t (resolveRuns ps))"
   by (rule evalL.seq[OF start red_to_loopL[OF reduction_execution HOL.refl small one]])
 qed
qed
end
