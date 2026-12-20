theory Tree_Driver
imports Tree_Step Tree_Classical
begin

section \<open>A space-bounded driver for the grammar transitions\<close>

type_synonym driver_state = "storeCM \<times> syntax_cell list"

definition frameL :: "tables \<Rightarrow> driver_state \<Rightarrow> datumL" where
 "frameL t s = PairL (storeL t (fst s)) (outL t (snd s))"

definition driverL where
 "driverL t s = (case word_step t (fst s) of
    None \<Rightarrow> doneL (outL t (snd s))
  | Some (w,v) \<Rightarrow> moreL (frameL t (v,snd s @ w)))"

lemma builds_replace:
 assumes "builds P A B" "\<And>x. P x \<Longrightarrow> B x = C x"
 shows "builds P A C"
 by (rule builds_cong[OF assms(1), where f=id]) (simp_all add: assms(2))

lemma builds_driver:
 assumes step: "builds (reachableL t) (storeL t) (decisionL t)"
 shows "builds (\<lambda>s. reachableL t (fst s)) (frameL t) (driverL t)"
proof -
 let ?R = "\<lambda>s::driver_state. reachableL t (fst s)"
 let ?G = "\<lambda>s::driver_state. decisionL t (fst s)"
 have src: "builds P (frameL t) (\<lambda>s. storeL t (fst s))" for P
   unfolding frameL_def by (rule builds_left[OF builds_id])
 have acc: "builds P (frameL t) (\<lambda>s. outL t (snd s))" for P
   unfolding frameL_def by (rule builds_right[OF builds_id])
 have guard: "builds ?R (frameL t) ?G" by (rule builds_seq[OF src step]) simp
 show ?thesis
 proof (rule builds_test[OF guard])
  let ?Q = "\<lambda>s. ?R s \<and> ?G s \<noteq> NilL"
  let ?wv = "\<lambda>s::driver_state. the (word_step t (fst s))"
  have get: "builds ?Q (frameL t)
      (\<lambda>s. PairL (outL t (fst (?wv s))) (storeL t (snd (?wv s))))"
   by (rule builds_replace[OF builds_weaken[OF guard]]) (auto simp: decisionL_def split: option.splits)
  have save: "builds ?Q (frameL t) (\<lambda>s. moreL
     (PairL (storeL t (snd (?wv s))) (outL t (snd s @ fst (?wv s)))))"
   by (rule builds_fork[OF builds_const builds_fork[OF builds_right[OF get]
           builds_append[OF acc builds_left[OF get]]]])
  show "builds ?Q (frameL t) (driverL t)"
   by (rule builds_replace[OF save]) (auto simp: driverL_def frameL_def decisionL_def split: option.splits)
 next
  show "builds (\<lambda>s. ?R s \<and> ?G s = NilL) (frameL t) (driverL t)"
   by (rule builds_replace[OF builds_fork[OF builds_nil acc]])
      (auto simp: driverL_def decisionL_def split: option.splits)
 qed
qed

lemma word_extendL:
 "word_at t a r b \<Longrightarrow> word_step t b = Some (w,c) \<Longrightarrow> word_at t a (r@w) c"
proof (induction rule: word_at.induct)
 case (start u)
 show ?case using word_at.advance[OF start.prems word_at.start] by simp
next
 case (advance u part v rest z)
 show ?case using word_at.advance[OF advance.hyps(1) advance.IH[OF advance.prems]] by simp
qed

lemma frame_bound:
 "\<exists>C. \<forall>xs w u. word_at t (word_start xs) w u \<longrightarrow>
      costL (frameL t (u,w)) \<le> C * Suc (length xs)"
proof -
 obtain c where h: "\<And>u. validCM t u \<Longrightarrow> costL (storeL t u) \<le> c * Suc (cellsCM u)"
   using storeL_bound[of t] by blast
 let ?d = "Suc (symbol_widthL (output_cells t))"
 let ?C = "2 + c * Suc (parseK t) + ?d * parseK t"
 show ?thesis
 proof (intro exI[where x="?C"] allI impI)
  fix xs w u assume a: "word_at t (word_start xs) w u"
  note live = word_live[OF a]
  have l: "costL (storeL t u) \<le> c * (Suc (parseK t) * Suc (length xs))"
   by (rule order_trans[OF h[OF live(1)]], rule mult_le_mono2)
      (use live(3) in \<open>simp; arith\<close>)
  have r: "costL (outL t w) \<le> Suc (?d * (parseK t * Suc (length xs)))"
   by (rule order_trans[OF symbol_list_bound[OF output_finite order_refl live(2)]])
      (rule Suc_le_mono[THEN iffD2], rule mult_le_mono2[OF live(4)])
  show "costL (frameL t (u,w)) \<le> ?C * Suc (length xs)"
   unfolding frameL_def fst_conv snd_conv bitsL.simps length_Cons length_append
     add_mult_distrib mult.assoc
   using l r by arith
 qed
qed

lemma driver_execute:
 assumes run: "word_run t k u w"
     and start: "word_at t (word_start xs) acc u"
     and step: "\<And>v r. word_at t (word_start xs) r v \<Longrightarrow>
       evalL l p (frameL t (v,r)) (driverL t (v,r))"
 shows "evalL l (LoopL p) (frameL t (u,acc)) (outL t (acc @ w))"
 using run start
proof (induction arbitrary: acc rule: word_run.induct)
 case (halt u)
 have h: "evalL l p (frameL t (u,acc)) (doneL (outL t acc))"
   using step[OF halt.prems] by (simp add: driverL_def halt.hyps)
 show ?case using evalL.stop[OF h] by simp
next
 case (more u part v rest)
 have h: "evalL l p (frameL t (u,acc)) (moreL (frameL t (v,acc@part)))"
   using step[OF more.prems] by (simp add: driverL_def more.hyps)
 have a: "word_at t (word_start xs) (acc@part) v"
   by (rule word_extendL[OF more.prems more.hyps(3)])
 show ?case using evalL.again[OF h more.IH[OF a]] by simp
qed

theorem builds_document:
 assumes init: "builds P (listL e) (\<lambda>xs. storeL t (word_start xs))"
     and step: "builds (reachableL t) (storeL t) (decisionL t)"
 shows "builds P (listL e) (\<lambda>xs. outL t (encodeDoc (parse t xs)))"
proof -
 obtain c where size: "\<And>xs w u. word_at t (word_start xs) w u \<Longrightarrow>
      costL (frameL t (u,w)) \<le> c * Suc (length xs)"
   using frame_bound[of t] by blast
 obtain p a where start: "\<And>xs. P xs \<Longrightarrow>
     evalL (a * costL (listL e xs)) p (listL e xs) (frameL t (word_start xs,[]))"
 proof -
  have b: "builds P (listL e) (\<lambda>xs. frameL t (word_start xs,[]))"
    unfolding frameL_def fst_conv snd_conv by (rule builds_fork[OF init builds_const])
  show ?thesis using b by (elim buildsE) (blast intro: that)
 qed
 obtain q b where tick: "\<And>s. reachableL t (fst s) \<Longrightarrow>
     evalL (b * costL (frameL t s)) q (frameL t s) (driverL t s)"
   using builds_driver[OF step] by (elim buildsE) blast
 show ?thesis
 proof (rule buildsI[where c="a+b*c" and p="ThenL p (LoopL q)"])
  fix xs assume x: "P xs"
  let ?l = "(a+b*c)*costL (listL e xs)"
  have st: "evalL ?l p (listL e xs) (frameL t (word_start xs,[]))"
   by (rule evalL_mono[OF start[OF x]]) (simp add: add_mult_distrib)
  have one: "evalL ?l q (frameL t (u,w)) (driverL t (u,w))"
   if h: "word_at t (word_start xs) w u" for u w
  proof -
   have r: "reachableL t (fst (u,w))" unfolding reachableL_def using h by auto
   have l: "costL (frameL t (u,w)) \<le> c * costL (listL e xs)"
     by (rule order_trans[OF size[OF h] mult_le_mono2[OF listL_length_bound]])
   show ?thesis by (rule evalL_mono[OF tick[OF r]], rule order_trans[OF mult_le_mono2[OF l]])
      (simp add: add_mult_distrib mult.assoc)
  qed
  have loop: "evalL ?l (LoopL q) (frameL t (word_start xs,[])) (outL t (encodeDoc (parse t xs)))"
   using driver_execute[OF word_machine_correct[of t xs] word_at.start one] by simp
  show "evalL ?l (ThenL p (LoopL q)) (listL e xs) (outL t (encodeDoc (parse t xs)))"
    by (rule evalL.seq[OF st loop])
 qed
qed
end
