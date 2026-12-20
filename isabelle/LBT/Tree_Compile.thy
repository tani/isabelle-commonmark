theory Tree_Compile
imports Tree_Language Tree_Ops
begin

section \<open>Compiling binary data operations to bounded stacks\<close>

text \<open>Only the top tree of W is an argument. All suffixes are preserved
exactly, and the other three stacks are empty at every expression boundary.
The extra copy in a fork saves the original argument for the second branch.\<close>

abbreviation dropL where "dropL \<equiv> DoS (PopS W)"
abbreviation putL where "putL b \<equiv> DoS (PushS W b)"
definition topL :: testS where "topL ts = (ts W = Some True)"
lemma topL_bank [simp]: "topL (topsS (bank (b#xs))) = b"
 by (simp add: topL_def topsS_def bank_def)

definition cycleL :: "progS \<Rightarrow> progS" where
 "cycleL a = WhileS topL
   (SeqS dropL (SeqS dropL (SeqS dropL (SeqS a dropL))))"
definition wrapL :: "progS \<Rightarrow> progS" where
 "wrapL a = SeqS (putL False) (SeqS (putL False)
    (SeqS (putL True) (SeqS (cycleL a) dropL)))"

primrec compileL :: "expL \<Rightarrow> progS" where
 "compileL IdL = SkipS"
| "compileL UnitL = SeqS eraseL (putL False)"
| "compileL LeftL = SeqS dropL (SeqS swapL eraseL)"
| "compileL RightL = SeqS dropL eraseL"
| "compileL (ForkL p q) = SeqS dupL
    (SeqS (compileL p) (SeqS swapL (SeqS (compileL q) (SeqS swapL (putL True)))))"
| "compileL (ThenL p q) = SeqS (compileL p) (compileL q)"
| "compileL (TestL g p q) = SeqS dupL (SeqS (compileL g)
    (IfS topL (SeqS eraseL (compileL p)) (SeqS eraseL (compileL q))))"
| "compileL (LoopL p) = wrapL (compileL p)"

primrec widthL :: "expL \<Rightarrow> nat" where
 "widthL IdL = 1"
| "widthL UnitL = 1"
| "widthL LeftL = 1"
| "widthL RightL = 1"
| "widthL (ForkL p q) = 2 + widthL p + widthL q"
| "widthL (ThenL p q) = widthL p + widthL q"
| "widthL (TestL g p q) = 2 + widthL g + widthL p + widthL q"
| "widthL (LoopL p) = 4 + widthL p"

section \<open>The loop invariant\<close>

text \<open>At the head of the while loop, a continuation is marked by the
three bits encoding a pair of leaves, and an exit by one leaf. A body
call returns a pair whose first bit is removed before the next test.\<close>

lemma actsL_sizes:
 "actsL l p xs ys \<Longrightarrow> length xs \<le> l \<and> length ys \<le> l"
 using execS_fits[where k=l and p=p and m="bank xs" and n="bank ys" and w="[]"] by simp

lemma wrapL_correct:
 assumes h: "actsL l (cycleL a) (True#False#False#xs) (False#ys)"
 shows "actsL l (wrapL a) xs ys"
proof -
 have size: "Suc (Suc (Suc (length xs))) \<le> l" "Suc (length ys) \<le> l"
   using actsL_sizes[OF h] by simp_all
 have a: "actsL l (putL False) xs (False#xs)" by (rule pushL, use size in linarith)
 have b: "actsL l (putL False) (False#xs) (False#False#xs)"
   by (rule pushL, simp, use size in linarith)
 have c: "actsL l (putL True) (False#False#xs) (True#False#False#xs)"
   by (rule pushL, simp add: size)
 show ?thesis unfolding wrapL_def
   by (rule seqL[OF a seqL[OF b seqL[OF c seqL[OF h popL]]]], rule size(2))
qed

lemma cycleL_step:
 assumes m: "Suc (Suc (Suc (length xs))) \<le> l"
     and act: "actsL l a xs (True#zs)"
     and tail: "actsL l (cycleL a) zs ys"
 shows "actsL l (cycleL a) (True#False#False#xs) ys"
proof -
 have tail_size: "Suc (length zs) \<le> l" using actsL_sizes[OF act] by simp
 have body: "actsL l (SeqS dropL (SeqS dropL (SeqS dropL (SeqS a dropL))))
                   (True#False#False#xs) zs"
   by (rule seqL[OF popL], simp add: m, rule seqL[OF popL], simp, use m in linarith,
       rule seqL[OF popL], use m in linarith, rule seqL[OF act popL], rule tail_size)
 show ?thesis unfolding cycleL_def
   using execS.loop[OF _ body tail[unfolded cycleL_def]] by simp
qed

fun runningL :: "expL \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> bool list \<Rightarrow> bool" where
 "runningL (LoopL p) l xs ys =
   actsL l (cycleL (compileL p)) (True#False#False#xs) (False#ys)"
| "runningL p l xs ys = actsL l (compileL p) xs ys"

definition compiledL :: "nat \<Rightarrow> expL \<Rightarrow> datumL \<Rightarrow> datumL \<Rightarrow> bool" where
 "compiledL k p x y = (\<forall>w l. widthL p * k + length w \<le> l \<longrightarrow>
    runningL p l (bitsL x @ w) (bitsL y @ w))"

lemma compiledL_intro:
 "(\<And>w l. widthL p * k + length w \<le> l \<Longrightarrow> runningL p l (bitsL x @ w) (bitsL y @ w)) \<Longrightarrow>
  compiledL k p x y"
 by (simp add: compiledL_def)

lemma compiledL_use:
 assumes h: "compiledL k p x y" and b: "widthL p * k + length w \<le> l"
 shows "actsL l (compileL p) (bitsL x @ w) (bitsL y @ w)"
proof -
 have r: "runningL p l (bitsL x @ w) (bitsL y @ w)"
   using h b unfolding compiledL_def by blast
 show ?thesis using r by (cases p) (auto intro: wrapL_correct)
qed

lemma compiledL_cycle:
 assumes h: "compiledL k (LoopL p) x y" and b: "widthL (LoopL p) * k + length w \<le> l"
 shows "actsL l (cycleL (compileL p)) (True#False#False#bitsL x@w) (False#bitsL y@w)"
 using h b unfolding compiledL_def by (meson runningL.simps(1))

section \<open>Space-preserving simulation\<close>

lemma compiledL_test:
 assumes g: "evalL k g x t" and c: "compiledL k g x t"
     and one: "t \<noteq> NilL \<Longrightarrow> compiledL k p x y"
     and zero: "t = NilL \<Longrightarrow> compiledL k q x y"
 shows "compiledL k (TestL g p q) x y"
proof (rule compiledL_intro)
 fix w :: "bool list" and l :: nat assume b: "widthL (TestL g p q) * k + length w \<le> l"
 have lim: "2*k + widthL g*k + widthL p*k + widthL q*k + length w \<le> l"
   using b by (simp add: add_mult_distrib)
 note bounds = evalL_cost[OF g]
 have a: "actsL l dupL (bitsL x @ w) (bitsL x @ bitsL x @ w)"
   by (rule dupL_correct, use bounds lim in linarith)
 have d: "actsL l (compileL g) (bitsL x @ bitsL x @ w) (bitsL t @ bitsL x @ w)"
   by (rule compiledL_use[OF c], simp, use bounds lim in linarith)
 have e: "actsL l eraseL (bitsL t @ bitsL x @ w) (bitsL x @ w)"
   by (rule eraseL_correct, simp, use bounds lim in linarith)
 let ?test = "IfS topL (SeqS eraseL (compileL p)) (SeqS eraseL (compileL q))"
 have branch: "actsL l ?test (bitsL t @ bitsL x @ w) (bitsL y @ w)"
 proof (cases "t = NilL")
   case True
   show ?thesis
     by (rule execS.no, simp add: True, rule seqL[OF e compiledL_use[OF zero[OF True]]],
         use lim in linarith)
 next
   case False
   have h: "topL (topsS (bank (bitsL t @ bitsL x @ w)))" using False by (cases t) simp_all
   show ?thesis
     by (rule execS.yes, rule h, rule seqL[OF e compiledL_use[OF one[OF False]]], use lim in linarith)
 qed
 show "runningL (TestL g p q) l (bitsL x @ w) (bitsL y @ w)"
   using seqL[OF a seqL[OF d branch]] by simp
qed

lemma compileL_induct: "evalL k p x y \<Longrightarrow> compiledL k p x y"
proof (induction rule: evalL.induct)
 case (id x)
 then show ?case by (auto simp: compiledL_def intro: execS.skip)
next
 case (unit x)
 show ?case
 proof (rule compiledL_intro)
   fix w :: "bool list" and l :: nat assume b: "widthL UnitL * k + length w \<le> l"
   have d: "costL x + length w \<le> l" using unit b by (simp; linarith)
   have s: "Suc (length w) \<le> l" using d bitsL_positive[of x] by linarith
   show "runningL UnitL l (bitsL x @ w) (bitsL NilL @ w)"
     using seqL[OF eraseL_correct[OF d] pushL[OF s, where b=False]] by simp
 qed
next
 case (left x y)
 show ?case
 proof (rule compiledL_intro)
   fix w :: "bool list" and l :: nat assume b: "widthL LeftL * k + length w \<le> l"
   have d: "Suc (costL x + costL y) + length w \<le> l" using left b by (simp; linarith)
   show "runningL LeftL l (bitsL (PairL x y) @ w) (bitsL x @ w)"
     unfolding runningL.simps compileL.simps bitsL.simps append.simps append_assoc
     by (rule seqL[OF popL], simp, use d in linarith,
         rule seqL[OF swapL_correct eraseL_correct], use d in linarith,
         simp, use d in linarith)
 qed
next
 case (right x y)
 show ?case
 proof (rule compiledL_intro)
   fix w :: "bool list" and l :: nat assume b: "widthL RightL * k + length w \<le> l"
   have d: "Suc (costL x + costL y) + length w \<le> l" using right b by (simp; linarith)
   show "runningL RightL l (bitsL (PairL x y) @ w) (bitsL y @ w)"
     unfolding runningL.simps compileL.simps bitsL.simps append.simps append_assoc
     by (rule seqL[OF popL eraseL_correct], simp, use d in linarith,
         simp, use d in linarith)
 qed
next
 case (fork p x y q z)
 show ?case
 proof (rule compiledL_intro)
   fix w :: "bool list" and l :: nat assume b: "widthL (ForkL p q) * k + length w \<le> l"
   have bounds: "costL x \<le> k" "Suc (costL y + costL z) \<le> k"
     using evalL_cost[OF fork.hyps(1)] fork.hyps(3) by simp_all
   have lim: "2*k + widthL p*k + widthL q*k + length w \<le> l"
     using b by (simp add: add_mult_distrib)
   have a: "actsL l dupL (bitsL x @ w) (bitsL x @ bitsL x @ w)"
     by (rule dupL_correct, use bounds lim in linarith)
   have c: "actsL l (compileL p) (bitsL x @ bitsL x @ w) (bitsL y @ bitsL x @ w)"
     by (rule compiledL_use[OF fork.IH(1)], simp, use bounds lim in linarith)
   have d: "actsL l swapL (bitsL y @ bitsL x @ w) (bitsL x @ bitsL y @ w)"
     by (rule swapL_correct, use bounds lim in linarith)
   have e: "actsL l (compileL q) (bitsL x @ bitsL y @ w) (bitsL z @ bitsL y @ w)"
     by (rule compiledL_use[OF fork.IH(2)], simp, use bounds lim in linarith)
   have f: "actsL l swapL (bitsL z @ bitsL y @ w) (bitsL y @ bitsL z @ w)"
     by (rule swapL_correct, use bounds lim in linarith)
   have g: "actsL l (putL True) (bitsL y @ bitsL z @ w) (True#bitsL y@bitsL z@w)"
     by (rule pushL, simp, use bounds lim in linarith)
   show "runningL (ForkL p q) l (bitsL x @ w) (bitsL (PairL y z) @ w)"
     using seqL[OF a seqL[OF c seqL[OF d seqL[OF e seqL[OF f g]]]]] by simp
 qed
next
 case (seq p x y q z)
 show ?case
 proof (rule compiledL_intro)
   fix w :: "bool list" and l :: nat assume b: "widthL (ThenL p q) * k + length w \<le> l"
   have lim: "widthL p*k + widthL q*k + length w \<le> l"
     using b by (simp add: add_mult_distrib)
   show "runningL (ThenL p q) l (bitsL x @ w) (bitsL z @ w)"
     unfolding runningL.simps compileL.simps
     by (rule seqL[OF compiledL_use[OF seq.IH(1)] compiledL_use[OF seq.IH(2)]],
         use lim in linarith, use lim in linarith)
 qed
next
 case yes
 show ?case by (rule compiledL_test[OF yes.hyps(1) yes.IH(1)]) (simp_all add: yes.IH)
next
 case no
 show ?case by (rule compiledL_test[OF no.hyps(1) no.IH(1)]) (simp_all add: no.IH)
next
 case (stop p x y)
 show ?case
 proof (rule compiledL_intro)
   fix w :: "bool list" and l :: nat assume b: "widthL (LoopL p) * k + length w \<le> l"
   have lim: "4*k + widthL p*k + length w \<le> l" using b by (simp add: add_mult_distrib)
   note bounds = evalL_cost[OF stop.hyps]
   have size: "Suc (Suc (Suc (length (bitsL x @ w)))) \<le> l"
     using lim bounds bitsL_positive[of x] by (simp; linarith)
   have body: "actsL l (compileL p) (bitsL x @ w) (True#False#bitsL y@w)"
     using compiledL_use[OF stop.IH, where w=w and l=l] lim by (simp; linarith)
   have out: "fitsS l (bank (False#bitsL y@w))"
     using actsL_sizes[OF body] by (simp; linarith)
   have tail: "actsL l (cycleL (compileL p)) (False#bitsL y@w) (False#bitsL y@w)"
     unfolding cycleL_def by (rule execS.stop, simp, rule out)
   show "runningL (LoopL p) l (bitsL x @ w) (bitsL y @ w)"
     using cycleL_step[OF size body tail] by simp
 qed
next
 case (again p x z y)
 show ?case
 proof (rule compiledL_intro)
   fix w :: "bool list" and l :: nat assume b: "widthL (LoopL p) * k + length w \<le> l"
   have lim: "4*k + widthL p*k + length w \<le> l" using b by (simp add: add_mult_distrib)
   note bounds = evalL_cost[OF again.hyps(1)]
   have size: "Suc (Suc (Suc (length (bitsL x @ w)))) \<le> l"
     using lim bounds bitsL_positive[of x] by (simp; linarith)
   have body: "actsL l (compileL p) (bitsL x @ w) (True#True#False#False#bitsL z@w)"
     using compiledL_use[OF again.IH(1), where w=w and l=l] lim by (simp; linarith)
   show "runningL (LoopL p) l (bitsL x @ w) (bitsL y @ w)"
     using cycleL_step[OF size body compiledL_cycle[OF again.IH(2) b]] by simp
 qed
qed

theorem compileL_correct:
 "evalL k p x y \<Longrightarrow> widthL p * k + length w \<le> l \<Longrightarrow>
   actsL l (compileL p) (bitsL x @ w) (bitsL y @ w)"
 by (rule compiledL_use[OF compileL_induct]) assumption+
end
