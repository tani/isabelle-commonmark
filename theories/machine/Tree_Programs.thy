theory Tree_Programs
imports Stack_Machine
begin

text \<open>Give tree operations a common space budget and compile them to stack actions. The
  suffix invariant lets a subprogram work above data saved by its caller.\<close>

section \<open>First-order programs with an explicit space judgement\<close>

text \<open>Describe tree programs using structural operations, tests and bounded evaluation of
  loops.\<close>
datatype expL = IdL | UnitL | LeftL | RightL | ForkL expL expL | ThenL expL expL
              | TestL expL expL expL | LoopL expL

text \<open>Mark a loop result as the next state to process.\<close>
abbreviation moreL where "moreL x \<equiv> PairL (PairL NilL NilL) x"

text \<open>Mark a loop result as the value to return.\<close>
abbreviation doneL where "doneL x \<equiv> PairL NilL x"

text \<open>Under a single budget, evaluate a tree program on the given argument
  to obtain its result.\<close>

text \<open>Require the input, result and intermediate trees of an evaluation to fit one
  budget.\<close>
inductive evalL ::
  "nat \<Rightarrow> expL \<Rightarrow> datumL \<Rightarrow> datumL \<Rightarrow> bool"
  ("_ \<turnstile>\<^sub>E _ : _ \<Down> _" [51, 51, 51, 51] 50)
  for k where
  id:
   "\<parallel>x\<parallel> \<le> k \<Longrightarrow>
    k \<turnstile>\<^sub>E IdL : x \<Down> x"
| unit:
   "\<parallel>x\<parallel> \<le> k \<Longrightarrow>
    k \<turnstile>\<^sub>E UnitL : x \<Down> NilL"
| left:
   "\<parallel>PairL x y\<parallel> \<le> k \<Longrightarrow>
    k \<turnstile>\<^sub>E LeftL : (PairL x y) \<Down> x"
| right:
   "\<parallel>PairL x y\<parallel> \<le> k \<Longrightarrow>
    k \<turnstile>\<^sub>E RightL : (PairL x y) \<Down> y"
| fork:
   "k \<turnstile>\<^sub>E p : x \<Down> y \<Longrightarrow>
    k \<turnstile>\<^sub>E q : x \<Down> z \<Longrightarrow>
    \<parallel>PairL y z\<parallel> \<le> k \<Longrightarrow>
    k \<turnstile>\<^sub>E (ForkL p q) : x \<Down> (PairL y z)"
| seq:
   "k \<turnstile>\<^sub>E p : x \<Down> y \<Longrightarrow>
    k \<turnstile>\<^sub>E q : y \<Down> z \<Longrightarrow>
    k \<turnstile>\<^sub>E (ThenL p q) : x \<Down> z"
| yes:
   "k \<turnstile>\<^sub>E g : x \<Down> (PairL a b) \<Longrightarrow>
    k \<turnstile>\<^sub>E p : x \<Down> y \<Longrightarrow>
    k \<turnstile>\<^sub>E (TestL g p q) : x \<Down> y"
| no:
   "k \<turnstile>\<^sub>E g : x \<Down> NilL \<Longrightarrow>
    k \<turnstile>\<^sub>E q : x \<Down> y \<Longrightarrow>
    k \<turnstile>\<^sub>E (TestL g p q) : x \<Down> y"
| stop:
   "k \<turnstile>\<^sub>E p : x \<Down> (doneL y) \<Longrightarrow>
    k \<turnstile>\<^sub>E (LoopL p) : x \<Down> y"
| again:
   "k \<turnstile>\<^sub>E p : x \<Down> (moreL z) \<Longrightarrow>
    k \<turnstile>\<^sub>E (LoopL p) : z \<Down> y \<Longrightarrow>
    k \<turnstile>\<^sub>E (LoopL p) : x \<Down> y"

text \<open>Recover size bounds on the input and result from a derivation of bounded
  evaluation. Used in build_pipeline.\<close>
lemma evalL_cost: "k \<turnstile>\<^sub>E p : x \<Down> y \<Longrightarrow> \<parallel>x\<parallel> \<le> k \<and> \<parallel>y\<parallel> \<le> k"
 by (induction rule: evalL.induct) (auto intro: order_trans[OF bitsL_positive[unfolded Suc_le_eq[symmetric]]] )

text \<open>Increase an evaluation budget without changing the computed tree. Used in
  builds_document.\<close>
lemma evalL_mono: "k \<turnstile>\<^sub>E p : x \<Down> y \<Longrightarrow> k \<le> l \<Longrightarrow> l \<turnstile>\<^sub>E p : x \<Down> y"
 by (induction rule: evalL.induct) (auto intro: evalL.intros)

text \<open>Demand a single program and linear factor for every input in a specified domain.\<close>
definition builds :: "('a \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> datumL) \<Rightarrow> ('a \<Rightarrow> datumL) \<Rightarrow> bool" where
 "builds P A B \<equiv> (\<exists>p c. \<forall>x. P x \<longrightarrow> (c * \<parallel>A x\<parallel>) \<turnstile>\<^sub>E p : (A x) \<Down> (B x))"

text \<open>On the domain to the left of the turnstile, one program realizes the
  indicated map in linear space.\<close>

text \<open>Introduce notation for a program with a uniform linear bound on a specified domain
  so that the operands are visible in the surrounding judgements.\<close>
notation builds ("_ \<turnstile>\<^sub>L _ \<longmapsto> _" [51, 51, 51] 50)

text \<open>Encode lists as nested pairs ending in a leaf.\<close>
primrec listL where
 "listL e [] = NilL"
| "listL e (x#xs) = PairL (e x) (listL e xs)"

section \<open>Stack programs for moving a prefix tree\<close>

text \<open>W holds the input and X and Y collect bits in reverse order. Z
counts pending child positions in unary. Each pair replaces one pending
position by two, each leaf consumes one position.\<close>

text \<open>Describe the contents of all four registers during the compilation proof.\<close>
fun stacksL :: "bool list \<Rightarrow> bool list \<Rightarrow> bool list \<Rightarrow> bool list \<Rightarrow> mem" where
 "stacksL w x y z W = w"
| "stacksL w x y z X = x"
| "stacksL w x y z Y = y"
| "stacksL w x y z Z = z"

text \<open>Express a fresh bank using the four explicit stack contents. Used in
  eraseL_correct.\<close>
lemma bank_stacksL: "bank w = stacksL w [] [] []"
 by (rule ext, rename_tac r, case_tac r) (simp_all add: bank_def)

text \<open>Reduce the common capacity condition to four length bounds. The simplifier applies
  this rule automatically.\<close>
lemma fits_stacksL [simp]:
 "fitsS k (stacksL w x y z) \<longleftrightarrow>
     length w \<le> k \<and> length x \<le> k \<and> length y \<le> k \<and> length z \<le> k"
 unfolding fitsS_def
 apply (rule iffI)
 subgoal by (metis stacksL.simps)
 subgoal by (rule allI, rename_tac r, case_tac r) simp_all
 done

text \<open>Calculate the effect of primitive updates on the four registers. Used in placeX.\<close>
lemma stack_actionsL:
 "actS (PushS W b) (stacksL w x y z) = stacksL (b#w) x y z"
 "actS (PushS X b) (stacksL w x y z) = stacksL w (b#x) y z"
 "actS (PushS Y b) (stacksL w x y z) = stacksL w x (b#y) z"
 "actS (PushS Z b) (stacksL w x y z) = stacksL w x y (b#z)"
 "actS (PopS W) (stacksL (b#w) x y z) = stacksL w x y z"
 "actS (PopS X) (stacksL w (b#x) y z) = stacksL w x y z"
 "actS (PopS Y) (stacksL w x (b#y) z) = stacksL w x y z"
 "actS (PopS Z) (stacksL w x y (b#z)) = stacksL w x y z"
 by (rule ext, rename_tac r, case_tac r, simp_all)+

text \<open>Lift a silent primitive update to a structured execution under the capacity bounds.
  Used in placeX.\<close>
lemma actionL:
 "actS a m = n \<Longrightarrow> bitsS a = [] \<Longrightarrow> fitsS k m \<Longrightarrow> fitsS k n \<Longrightarrow> k \<turnstile>\<^sub>S (DoS a) : m \<midarrow> [] \<rightarrow> n" by (metis execS.act)

text \<open>Join consecutive program executions while retaining their output order. Used in
  moveBitL_correct.\<close>
lemma chainL:
 "k \<turnstile>\<^sub>S p : m \<midarrow> [] \<rightarrow> n \<Longrightarrow> k \<turnstile>\<^sub>S q : n \<midarrow> [] \<rightarrow> l \<Longrightarrow> k \<turnstile>\<^sub>S (SeqS p q) : m \<midarrow> [] \<rightarrow> l"
 using execS.seq[where u="[]" and v="[]"] by simp

text \<open>Use the loop guard and one body execution to extend an iteration. Used in
  moveLoopL_step.\<close>
lemma loopL:
 "g (topsS m) \<Longrightarrow> k \<turnstile>\<^sub>S p : m \<midarrow> [] \<rightarrow> n \<Longrightarrow> k \<turnstile>\<^sub>S (WhileS g p) : n \<midarrow> [] \<rightarrow> l \<Longrightarrow>
  k \<turnstile>\<^sub>S (WhileS g p) : m \<midarrow> [] \<rightarrow> l"
 using execS.loop[where u="[]" and v="[]"] by simp

text \<open>Optionally push a bit to a selected destination when transferring a tree.\<close>
definition placeL where
 "placeL d r b = (if d then DoS (PushS r b) else SkipS)"

text \<open>Process one tree bit and update the auxiliary stacks that record pending children.\<close>
definition moveBitL where
 "moveBitL dx dy b =
   SeqS (placeL dx X b)
    (SeqS (placeL dy Y b)
     (SeqS (DoS (PopS W))
           (if b then DoS (PushS Z False) else DoS (PopS Z))))"

text \<open>Continue reading until the outstanding tree has been fully consumed.\<close>
definition moveLoopL where
 "moveLoopL dx dy =
  WhileS (\<lambda>ts. ts Z \<noteq> None)
   (IfS (\<lambda>ts. ts W = Some True) (moveBitL dx dy True) (moveBitL dx dy False))"

text \<open>Move exactly one self-delimiting tree to the chosen temporary stacks.\<close>
definition moveTreeL where
 "moveTreeL dx dy = SeqS (DoS (PushS Z False)) (moveLoopL dx dy)"

text \<open>Describe the reversed prefix retained by an enabled destination stack.\<close>
definition collectL :: "bool \<Rightarrow> bool list \<Rightarrow> bool list \<Rightarrow> bool list" where
 "collectL d ws x = (if d then rev ws @ x else x)"

text \<open>Count the bits retained by a selected temporary destination. Used in
  moveBitL_correct.\<close>
lemma collectL_length: "length (collectL d ws x) \<le> length ws + length x" by (simp add: collectL_def)

text \<open>Track the conditional copy of a bit onto register X. Used in moveBitL_correct.\<close>
lemma placeX:
 "length w \<le> k \<Longrightarrow> Suc (length x) \<le> k \<Longrightarrow> length y \<le> k \<Longrightarrow> length z \<le> k \<Longrightarrow>
  k \<turnstile>\<^sub>S (placeL d X b) : (stacksL w x y z) \<midarrow> [] \<rightarrow> (stacksL w (collectL d [b] x) y z)"
 by (cases d, simp_all add: placeL_def collectL_def)
    (auto intro!: actionL[OF stack_actionsL(2)] execS.skip)

text \<open>Track the conditional copy of a bit onto register Y. Used in moveBitL_correct.\<close>
lemma placeY:
 "length w \<le> k \<Longrightarrow> length x \<le> k \<Longrightarrow> Suc (length y) \<le> k \<Longrightarrow> length z \<le> k \<Longrightarrow>
  k \<turnstile>\<^sub>S (placeL d Y b) : (stacksL w x y z) \<midarrow> [] \<rightarrow> (stacksL w x (collectL d [b] y) z)"
 by (cases d, simp_all add: placeL_def collectL_def)
    (auto intro!: actionL[OF stack_actionsL(3)] execS.skip)

text \<open>Account for the stack changes made by one transferred bit. Used in moveLoopL_step.\<close>
lemma moveBitL_correct:
 assumes "Suc (length w) \<le> k" "Suc (length x) \<le> k" "Suc (length y) \<le> k"
         "Suc (length z) \<le> k" "b \<Longrightarrow> Suc (Suc (length z)) \<le> k"
 shows "k \<turnstile>\<^sub>S (moveBitL dx dy b) :
  (stacksL (b#w) x y (False#z)) \<midarrow> [] \<rightarrow>
  (stacksL w (collectL dx [b] x) (collectL dy [b] y) (if b then False#False#z else z))"
proof -
 have xx: "length (collectL dx [b] x) \<le> k"
   using collectL_length[of dx "[b]" x] assms by simp
 have yy: "length (collectL dy [b] y) \<le> k"
   using collectL_length[of dy "[b]" y] assms by simp
 have yk: "length y \<le> k" using assms by simp
 show ?thesis
   unfolding moveBitL_def
   apply (rule chainL, rule placeX, ((simp_all add: assms yk)[4]))
   apply (rule chainL, rule placeY, ((simp_all add: assms yk xx)[4]))
   apply (rule chainL, rule actionL[OF stack_actionsL(5)])
   using assms yk xx yy
   by (auto split: if_splits intro!: actionL[OF stack_actionsL(4)] actionL[OF stack_actionsL(8)])
qed

text \<open>Advance the outstanding-child counter while processing a single tree bit. Used in
  moveLoopL_tree.\<close>
lemma moveLoopL_step:
 assumes "Suc (length w) \<le> k" "Suc (length x) \<le> k" "Suc (length y) \<le> k"
         "Suc (length z) \<le> k" "b \<Longrightarrow> Suc (Suc (length z)) \<le> k"
         "k \<turnstile>\<^sub>S (moveLoopL dx dy) :
          (stacksL w (collectL dx [b] x) (collectL dy [b] y) (if b then False#False#z else z)) \<midarrow> [] \<rightarrow> m"
 shows "k \<turnstile>\<^sub>S (moveLoopL dx dy) : (stacksL (b#w) x y (False#z)) \<midarrow> [] \<rightarrow> m"
proof -
 note step = moveBitL_correct[where b=b and dx=dx and dy=dy, OF assms(1-5)]
 show ?thesis
   unfolding moveLoopL_def
   apply (rule loopL[OF _ _ assms(6)[unfolded moveLoopL_def]])
   subgoal by (simp add: topsS_def)
   apply (cases b)
   subgoal by (rule execS.yes, insert step, simp_all add: topsS_def)
   subgoal by (rule execS.no, insert step, simp_all add: topsS_def)
   done
qed

text \<open>The final premise is a continuation. It allows the same loop to
process the left and right subtrees without storing a call stack.\<close>

text \<open>Process exactly one tree while preserving the following bits. Used in
  moveTreeL_correct.\<close>
lemma moveLoopL_tree:
 "\<parallel>a\<parallel> + length w \<le> k \<Longrightarrow> \<parallel>a\<parallel> + length x \<le> k \<Longrightarrow> \<parallel>a\<parallel> + length y \<le> k \<Longrightarrow>
  \<parallel>a\<parallel> + length z \<le> k \<Longrightarrow>
  k \<turnstile>\<^sub>S (moveLoopL dx dy) :
   (stacksL w (collectL dx (bitsL a) x) (collectL dy (bitsL a) y) z) \<midarrow> [] \<rightarrow> m \<Longrightarrow>
  k \<turnstile>\<^sub>S (moveLoopL dx dy) : (stacksL (bitsL a @ w) x y (False#z)) \<midarrow> [] \<rightarrow> m"
proof (induction a arbitrary: w x y z)
 case NilL
 show ?case
   apply (simp only: bitsL.simps append_Cons append_Nil)
   apply (rule moveLoopL_step)
   using NilL by simp_all
next
 case (PairL a b)
 let ?x = "collectL dx [True] x"
 let ?y = "collectL dy [True] y"
 let ?xs = "collectL dx (bitsL a) ?x"
 let ?ys = "collectL dy (bitsL a) ?y"
 have X: "length ?x \<le> Suc (length x)" by (simp add: collectL_def)
 have Y: "length ?y \<le> Suc (length y)" by (simp add: collectL_def)
 note sizes = PairL.prems(1-4)[simplified] bitsL_positive[of b]
 have right: "k \<turnstile>\<^sub>S (moveLoopL dx dy) : (stacksL (bitsL b @ w) ?xs ?ys (False#z)) \<midarrow> [] \<rightarrow> m"
   apply (rule PairL.IH(2))
   subgoal using sizes by arith
   subgoal using sizes X collectL_length[of dx "bitsL a" ?x] by arith
   subgoal using sizes Y collectL_length[of dy "bitsL a" ?y] by arith
   subgoal using sizes by arith
   using PairL.prems(5) by (cases dx; cases dy; simp add: collectL_def)
 have left: "k \<turnstile>\<^sub>S (moveLoopL dx dy) :
    (stacksL (bitsL a @ bitsL b @ w) ?x ?y (False#False#z)) \<midarrow> [] \<rightarrow> m"
   apply (rule PairL.IH(1)[OF _ _ _ _ right])
   subgoal using sizes by (simp; arith)
   subgoal using sizes X by arith
   subgoal using sizes Y by arith
   using sizes by (simp; arith)
 show ?case
   apply (simp only: bitsL.simps append_Cons append_assoc)
   apply (rule moveLoopL_step)
   subgoal using sizes by (simp; arith)
   subgoal using sizes by arith
   subgoal using sizes by arith
   subgoal using sizes by arith
   subgoal using sizes by arith
   using left by simp
qed

text \<open>Establish the full transfer contract for the selected destinations. Used in
  eraseL_correct.\<close>
lemma moveTreeL_correct:
 assumes "\<parallel>a\<parallel> + length w \<le> k" "\<parallel>a\<parallel> + length x \<le> k" "\<parallel>a\<parallel> + length y \<le> k"
 shows "k \<turnstile>\<^sub>S (moveTreeL dx dy) : (stacksL (bitsL a @ w) x y []) \<midarrow> [] \<rightarrow>
   (stacksL w (collectL dx (bitsL a) x) (collectL dy (bitsL a) y) [])"
 unfolding moveTreeL_def
 apply (rule chainL, rule actionL[OF stack_actionsL(4)])
 subgoal by simp
 subgoal using assms by (simp; arith)
 subgoal using assms bitsL_positive[of a] by (simp; arith)
 apply (rule moveLoopL_tree[OF assms])
 subgoal using assms by (simp; arith)
 unfolding moveLoopL_def
 apply (rule execS.stop)
 subgoal by (simp add: topsS_def)
 using assms collectL_length[of dx "bitsL a" x] collectL_length[of dy "bitsL a" y]
 by (simp; arith)

subsection \<open>Transferring a reversed stack back to W\<close>

text \<open>Transfer the stored bits back to the main stack in their original order.\<close>
definition restoreL where
 "restoreL r = WhileS (\<lambda>ts. ts r \<noteq> None)
    (SeqS (IfS (\<lambda>ts. ts r = Some True) (DoS (PushS W True)) (DoS (PushS W False)))
          (DoS (PopS r)))"

text \<open>Copy an observed register bit onto the main stack without changing the source
  register. Used in restoreX.\<close>
lemma readL:
 assumes "peekS (stacksL w x y z r) = Some b"
   and "Suc (length w) \<le> k" "length x \<le> k" "length y \<le> k" "length z \<le> k"
 shows "k \<turnstile>\<^sub>S (IfS (\<lambda>ts. ts r = Some True) (DoS (PushS W True)) (DoS (PushS W False))) :
          (stacksL w x y z) \<midarrow> [] \<rightarrow> (stacksL (b#w) x y z)"
proof -
 have push: "k \<turnstile>\<^sub>S (DoS (PushS W b)) : (stacksL w x y z) \<midarrow> [] \<rightarrow> (stacksL (b#w) x y z)"
   by (rule actionL[OF stack_actionsL(1)], insert assms, auto)
 show ?thesis
   apply (cases b)
   subgoal by (rule execS.yes, insert assms push, simp_all add: topsS_def)
   subgoal by (rule execS.no, insert assms push, simp_all add: topsS_def)
   done
qed

text \<open>Return the reversed temporary contents of X to the main stack. Used in restoreXY.\<close>
lemma restoreX:
 "length x + length w \<le> k \<Longrightarrow> length y \<le> k \<Longrightarrow>
  k \<turnstile>\<^sub>S (restoreL X) : (stacksL w x y []) \<midarrow> [] \<rightarrow> (stacksL (rev x @ w) [] y [])"
proof (induction x arbitrary: w)
 case Nil
 then show ?case by (auto simp: restoreL_def topsS_def intro!: execS.stop)
next
 case (Cons b x)
 show ?case
   unfolding restoreL_def
   apply (rule loopL)
   subgoal by (simp add: topsS_def)
   apply (rule chainL, rule readL[where b=b])
   subgoal by simp
   subgoal using Cons.prems by (simp; arith)
   subgoal using Cons.prems by (simp; arith)
   subgoal using Cons.prems by simp
   subgoal by simp
   apply (rule actionL[OF stack_actionsL(6)])
   subgoal by simp
   subgoal using Cons.prems by (simp; arith)
   subgoal using Cons.prems by (simp; arith)
   using Cons.prems Cons.IH[of "b#w"] by (simp add: restoreL_def)
qed

text \<open>Return the reversed temporary contents of Y to the main stack. Used in restoreXY.\<close>
lemma restoreY:
 "length y + length w \<le> k \<Longrightarrow> length x \<le> k \<Longrightarrow>
  k \<turnstile>\<^sub>S (restoreL Y) : (stacksL w x y []) \<midarrow> [] \<rightarrow> (stacksL (rev y @ w) x [] [])"
proof (induction y arbitrary: w)
 case Nil
 then show ?case by (auto simp: restoreL_def topsS_def intro!: execS.stop)
next
 case (Cons b y)
 show ?case
   unfolding restoreL_def
   apply (rule loopL)
   subgoal by (simp add: topsS_def)
   apply (rule chainL, rule readL[where b=b])
   subgoal by simp
   subgoal using Cons.prems by (simp; arith)
   subgoal using Cons.prems by (simp; arith)
   subgoal using Cons.prems by (simp; arith)
   subgoal by simp
   apply (rule actionL[OF stack_actionsL(7)])
   subgoal by simp
   subgoal using Cons.prems by (simp; arith)
   subgoal using Cons.prems by (simp; arith)
   using Cons.prems Cons.IH[of "b#w"] by (simp add: restoreL_def)
qed

text \<open>Restore both temporary registers in the required order. Used in dupL_correct.\<close>
lemma restoreXY:
 assumes "length x + length y + length w \<le> k"
 shows "k \<turnstile>\<^sub>S (SeqS (restoreL X) (restoreL Y)) : (stacksL w (rev x) (rev y) []) \<midarrow> [] \<rightarrow>
          (stacksL (y @ x @ w) [] [] [])"
 apply (rule chainL, rule restoreX)
 subgoal using assms by (simp; arith)
 subgoal using assms by (simp; arith)
 apply simp
 apply (rule restoreY[where y="rev y", simplified])
 subgoal using assms by (simp; arith)
 by simp

subsection \<open>The tree operations\<close>

text \<open>The operations preserve any remaining suffix of W and return the
other three stacks empty. Duplication collects one copy on each of X and
Y in a single traversal. Swapping collects the first tree on X and the
second on Y. Restoring X before Y puts the second tree on top.\<close>

text \<open>Consume one whole tree without keeping a copy.\<close>
definition eraseL where
 "eraseL = moveTreeL False False"

text \<open>Reconstruct two copies of the top tree for operations that share an input.\<close>
definition dupL where
 "dupL = SeqS (moveTreeL True True) (SeqS (restoreL X) (restoreL Y))"

text \<open>Exchange the top two encoded trees while preserving the suffix.\<close>
definition swapL where
 "swapL = SeqS (moveTreeL True False)
    (SeqS (moveTreeL False True) (SeqS (restoreL X) (restoreL Y)))"

text \<open>Discard one whole tree without disturbing the suffix. Used in compiledL_test.\<close>
theorem eraseL_correct:
 "\<parallel>a\<parallel> + length w \<le> k \<Longrightarrow> k \<turnstile>\<^sub>A eraseL : (bitsL a @ w) \<Down> w"
 unfolding eraseL_def bank_stacksL
 by (rule moveTreeL_correct[where dx=False and dy=False, unfolded collectL_def, simplified]; simp; arith)

text \<open>Duplicate a tree at the head of the main word. Used in compiledL_test.\<close>
theorem dupL_correct:
 assumes "2 * \<parallel>a\<parallel> + length w \<le> k"
 shows "k \<turnstile>\<^sub>A dupL : (bitsL a @ w) \<Down> (bitsL a @ bitsL a @ w)"
 unfolding dupL_def bank_stacksL
 apply (rule chainL, rule moveTreeL_correct[where dx=True and dy=True, unfolded collectL_def, simplified])
 subgoal using assms by arith
 subgoal using assms by (simp; arith)
 subgoal using assms by (simp; arith)
 apply simp
 apply (rule restoreXY)
 using assms by arith

text \<open>Exchange two encoded trees without disturbing the suffix. Used in compileL_induct.\<close>
theorem swapL_correct:
 assumes "\<parallel>a\<parallel> + \<parallel>b\<parallel> + length w \<le> k"
 shows "k \<turnstile>\<^sub>A swapL : (bitsL a @ bitsL b @ w) \<Down> (bitsL b @ bitsL a @ w)"
 unfolding swapL_def bank_stacksL
 apply (rule chainL, rule moveTreeL_correct[where dx=True and dy=False, unfolded collectL_def, simplified])
 subgoal using assms by (simp; arith)
 subgoal using assms by (simp; arith)
 subgoal using assms by (simp; arith)
 apply (rule chainL, rule moveTreeL_correct[where dx=False and dy=True, unfolded collectL_def, simplified])
 subgoal using assms by arith
 subgoal using assms by (simp; arith)
 subgoal using assms by (simp; arith)
 apply simp
 apply (rule restoreXY)
 using assms by arith

section \<open>Compiling binary data operations to bounded stacks\<close>

text \<open>Only the top tree of W is an argument. All suffixes are preserved
exactly, and the other three stacks are empty at every expression boundary.
The extra copy in a fork saves the original argument for the second branch.\<close>

text \<open>Discard one bit from the main stack when removing a constructor tag.\<close>
abbreviation dropL where "dropL \<equiv> DoS (PopS W)"

text \<open>Push a chosen constructor bit onto the main stack.\<close>
abbreviation putL where "putL b \<equiv> DoS (PushS W b)"

text \<open>Test whether the main stack begins with a pair marker.\<close>
definition topL :: testS where "topL ts = (ts W = Some True)"

text \<open>Read the leading tag of a tree from the initial bank. The simplifier applies this
  rule automatically.\<close>
lemma topL_bank [simp]: "topL (topsS (bank (b#xs))) = b" by (simp add: topL_def topsS_def bank_def)

text \<open>Repeat the compiled loop body while its result requests another iteration.\<close>
definition cycleL :: "progS \<Rightarrow> progS" where
 "cycleL a = WhileS topL
   (SeqS dropL (SeqS dropL (SeqS dropL (SeqS a dropL))))"

text \<open>Install the boundary markers needed to run a compiled iteration.\<close>
definition wrapL :: "progS \<Rightarrow> progS" where
 "wrapL a = SeqS (putL False) (SeqS (putL False)
    (SeqS (putL True) (SeqS (cycleL a) dropL)))"

text \<open>Translate tree constructors into structured programs on the four stacks.\<close>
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

text \<open>Assign a syntax-dependent multiplier for the stack capacity of compiled code.\<close>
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

text \<open>Extract the input and output length bounds of a silent action. Used in
  wrapL_correct.\<close>
lemma actsL_sizes:
 "l \<turnstile>\<^sub>A p : xs \<Down> ys \<Longrightarrow> length xs \<le> l \<and> length ys \<le> l"
 using execS_fits[where k=l and p=p and m="bank xs" and n="bank ys" and w="[]"] by simp

text \<open>Account for the initialization markers of a compiled loop. Used in compiledL_use.\<close>
lemma wrapL_correct:
 assumes h: "l \<turnstile>\<^sub>A (cycleL a) : (True#False#False#xs) \<Down> (False#ys)"
 shows "l \<turnstile>\<^sub>A (wrapL a) : xs \<Down> ys"
proof -
 have size: "Suc (Suc (Suc (length xs))) \<le> l" "Suc (length ys) \<le> l"
   using actsL_sizes[OF h] by simp_all
 have a: "l \<turnstile>\<^sub>A (putL False) : xs \<Down> (False#xs)" by (rule pushL, use size in linarith)
 have b: "l \<turnstile>\<^sub>A (putL False) : (False#xs) \<Down> (False#False#xs)"
   by (rule pushL, simp, use size in linarith)
 have c: "l \<turnstile>\<^sub>A (putL True) : (False#False#xs) \<Down> (True#False#False#xs)"
   by (rule pushL, simp add: size)
 show ?thesis unfolding wrapL_def
   by (rule seqL[OF a seqL[OF b seqL[OF c seqL[OF h popL]]]], rule size(2))
qed

text \<open>Relate one cycle of compiled code to the next tagged loop state. Used in
  compileL_induct.\<close>
lemma cycleL_step:
 assumes m: "Suc (Suc (Suc (length xs))) \<le> l"
     and act: "l \<turnstile>\<^sub>A a : xs \<Down> (True#zs)"
     and tail: "l \<turnstile>\<^sub>A (cycleL a) : zs \<Down> ys"
 shows "l \<turnstile>\<^sub>A (cycleL a) : (True#False#False#xs) \<Down> ys"
proof -
 have tail_size: "Suc (length zs) \<le> l" using actsL_sizes[OF act] by simp
 have body: "l \<turnstile>\<^sub>A (SeqS dropL (SeqS dropL (SeqS dropL (SeqS a dropL)))) :
                   (True#False#False#xs) \<Down> zs"
   by (rule seqL[OF popL], simp add: m, rule seqL[OF popL], simp, use m in linarith,
       rule seqL[OF popL], use m in linarith, rule seqL[OF act popL], rule tail_size)
 show ?thesis unfolding cycleL_def
   using execS.loop[OF _ body tail[unfolded cycleL_def]] by simp
qed

text \<open>Specify how the compiled operation acts on the main stack, including loop control.\<close>
fun runningL :: "expL \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> bool list \<Rightarrow> bool" where
 "runningL (LoopL p) l xs ys =
   (l \<turnstile>\<^sub>A (cycleL (compileL p)) : (True#False#False#xs) \<Down> (False#ys))"
| "runningL p l xs ys = (l \<turnstile>\<^sub>A (compileL p) : xs \<Down> ys)"

text \<open>Require correct execution for every preserved suffix and adequate stack capacity.\<close>
definition compiledL :: "nat \<Rightarrow> expL \<Rightarrow> datumL \<Rightarrow> datumL \<Rightarrow> bool" where
 "compiledL k p x y = (\<forall>w l. widthL p * k + length w \<le> l \<longrightarrow>
    runningL p l (bitsL x @ w) (bitsL y @ w))"

text \<open>Introduce the suffix-preserving compilation contract at an arbitrary capacity. Used
  in compiledL_test.\<close>
lemma compiledL_intro:
 "(\<And>w l. widthL p * k + length w \<le> l \<Longrightarrow> runningL p l (bitsL x @ w) (bitsL y @ w)) \<Longrightarrow>
  compiledL k p x y" by (simp add: compiledL_def)

text \<open>Apply the compilation contract at a particular suffix and capacity. Used in
  compiledL_test.\<close>
lemma compiledL_use:
 assumes h: "compiledL k p x y" and b: "widthL p * k + length w \<le> l"
 shows "l \<turnstile>\<^sub>A (compileL p) : (bitsL x @ w) \<Down> (bitsL y @ w)"
proof -
 have r: "runningL p l (bitsL x @ w) (bitsL y @ w)"
   using h b unfolding compiledL_def by blast
 show ?thesis using r by (cases p) (auto intro: wrapL_correct)
qed

text \<open>Establish the compilation contract for the iteration cycle. Used in
  compileL_induct.\<close>
lemma compiledL_cycle:
 assumes h: "compiledL k (LoopL p) x y" and b: "widthL (LoopL p) * k + length w \<le> l"
 shows "l \<turnstile>\<^sub>A (cycleL (compileL p)) : (True#False#False#bitsL x@w) \<Down> (False#bitsL y@w)"
 using h b unfolding compiledL_def by (meson runningL.simps(1))

section \<open>Space-preserving simulation\<close>

text \<open>Select the correct compiled branch by inspecting the test tree. Used in
  compileL_induct.\<close>
lemma compiledL_test:
 assumes g: "k \<turnstile>\<^sub>E g : x \<Down> t" and c: "compiledL k g x t"
     and one: "t \<noteq> NilL \<Longrightarrow> compiledL k p x y"
     and zero: "t = NilL \<Longrightarrow> compiledL k q x y"
 shows "compiledL k (TestL g p q) x y"
proof (rule compiledL_intro)
 fix w :: "bool list" and l :: nat assume b: "widthL (TestL g p q) * k + length w \<le> l"
 have lim: "2*k + widthL g*k + widthL p*k + widthL q*k + length w \<le> l"
   using b by (simp add: add_mult_distrib)
 note bounds = evalL_cost[OF g]
 have a: "l \<turnstile>\<^sub>A dupL : (bitsL x @ w) \<Down> (bitsL x @ bitsL x @ w)"
   by (rule dupL_correct, use bounds lim in linarith)
 have d: "l \<turnstile>\<^sub>A (compileL g) : (bitsL x @ bitsL x @ w) \<Down> (bitsL t @ bitsL x @ w)"
   by (rule compiledL_use[OF c], simp, use bounds lim in linarith)
 have e: "l \<turnstile>\<^sub>A eraseL : (bitsL t @ bitsL x @ w) \<Down> (bitsL x @ w)"
   by (rule eraseL_correct, simp, use bounds lim in linarith)
 let ?test = "IfS topL (SeqS eraseL (compileL p)) (SeqS eraseL (compileL q))"
 have branch: "l \<turnstile>\<^sub>A ?test : (bitsL t @ bitsL x @ w) \<Down> (bitsL y @ w)"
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

text \<open>Prove the compiler invariant by induction over bounded evaluation. Used in
  compileL_correct.\<close>
lemma compileL_induct: "k \<turnstile>\<^sub>E p : x \<Down> y \<Longrightarrow> compiledL k p x y"
proof (induction rule: evalL.induct)
 case (id x)
 then show ?case by (auto simp: compiledL_def intro: execS.skip)
next
 case (unit x)
 show ?case
 proof (rule compiledL_intro)
   fix w :: "bool list" and l :: nat assume b: "widthL UnitL * k + length w \<le> l"
   have d: "\<parallel>x\<parallel> + length w \<le> l" using unit b by (simp; linarith)
   have s: "Suc (length w) \<le> l" using d bitsL_positive[of x] by linarith
   show "runningL UnitL l (bitsL x @ w) (bitsL NilL @ w)"
     using seqL[OF eraseL_correct[OF d] pushL[OF s, where b=False]] by simp
 qed
next
 case (left x y)
 show ?case
 proof (rule compiledL_intro)
   fix w :: "bool list" and l :: nat assume b: "widthL LeftL * k + length w \<le> l"
   have d: "Suc (\<parallel>x\<parallel> + \<parallel>y\<parallel>) + length w \<le> l" using left b by (simp; linarith)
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
   have d: "Suc (\<parallel>x\<parallel> + \<parallel>y\<parallel>) + length w \<le> l" using right b by (simp; linarith)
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
   have bounds: "\<parallel>x\<parallel> \<le> k" "Suc (\<parallel>y\<parallel> + \<parallel>z\<parallel>) \<le> k"
     using evalL_cost[OF fork.hyps(1)] fork.hyps(3) by simp_all
   have lim: "2*k + widthL p*k + widthL q*k + length w \<le> l"
     using b by (simp add: add_mult_distrib)
   have a: "l \<turnstile>\<^sub>A dupL : (bitsL x @ w) \<Down> (bitsL x @ bitsL x @ w)"
     by (rule dupL_correct, use bounds lim in linarith)
   have c: "l \<turnstile>\<^sub>A (compileL p) : (bitsL x @ bitsL x @ w) \<Down> (bitsL y @ bitsL x @ w)"
     by (rule compiledL_use[OF fork.IH(1)], simp, use bounds lim in linarith)
   have d: "l \<turnstile>\<^sub>A swapL : (bitsL y @ bitsL x @ w) \<Down> (bitsL x @ bitsL y @ w)"
     by (rule swapL_correct, use bounds lim in linarith)
   have e: "l \<turnstile>\<^sub>A (compileL q) : (bitsL x @ bitsL y @ w) \<Down> (bitsL z @ bitsL y @ w)"
     by (rule compiledL_use[OF fork.IH(2)], simp, use bounds lim in linarith)
   have f: "l \<turnstile>\<^sub>A swapL : (bitsL z @ bitsL y @ w) \<Down> (bitsL y @ bitsL z @ w)"
     by (rule swapL_correct, use bounds lim in linarith)
   have g: "l \<turnstile>\<^sub>A (putL True) : (bitsL y @ bitsL z @ w) \<Down> (True#bitsL y@bitsL z@w)"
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
   have body: "l \<turnstile>\<^sub>A (compileL p) : (bitsL x @ w) \<Down> (True#False#bitsL y@w)"
     using compiledL_use[OF stop.IH, where w=w and l=l] lim by (simp; linarith)
   have out: "fitsS l (bank (False#bitsL y@w))"
     using actsL_sizes[OF body] by (simp; linarith)
   have tail: "l \<turnstile>\<^sub>A (cycleL (compileL p)) : (False#bitsL y@w) \<Down> (False#bitsL y@w)"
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
   have body: "l \<turnstile>\<^sub>A (compileL p) : (bitsL x @ w) \<Down> (True#True#False#False#bitsL z@w)"
     using compiledL_use[OF again.IH(1), where w=w and l=l] lim by (simp; linarith)
   show "runningL (LoopL p) l (bitsL x @ w) (bitsL y @ w)"
     using cycleL_step[OF size body compiledL_cycle[OF again.IH(2) b]] by simp
 qed
qed

text \<open>Compile a bounded tree evaluation into a stack action that preserves an arbitrary
  suffix. This allows an enclosing computation to keep its data below the operand.
  Used in build_pipeline.\<close>
theorem compileL_correct:
 "k \<turnstile>\<^sub>E p : x \<Down> y \<Longrightarrow> widthL p * k + length w \<le> l \<Longrightarrow>
   l \<turnstile>\<^sub>A (compileL p) : (bitsL x @ w) \<Down> (bitsL y @ w)"
 by (rule compiledL_use[OF compileL_induct]) assumption+

section \<open>Linear space closure rules for represented data\<close>

text \<open>Introduce a program witness with its uniform linear factor. Used in
  builds_document.\<close>
lemma buildsI:
 assumes "\<And>x. P x \<Longrightarrow> (c * \<parallel>A x\<parallel>) \<turnstile>\<^sub>E p : (A x) \<Down> (B x)"
 shows "P \<turnstile>\<^sub>L A \<longmapsto> B"
 using assms unfolding builds_def by blast

text \<open>Extract one witness that works throughout the specified domain. Used in
  build_pipeline.\<close>
lemma buildsE:
 assumes "P \<turnstile>\<^sub>L A \<longmapsto> B"
 obtains p c where "\<And>x. P x \<Longrightarrow> (c * \<parallel>A x\<parallel>) \<turnstile>\<^sub>E p : (A x) \<Down> (B x)"
 using assms unfolding builds_def by blast

text \<open>Pass the input tree through unchanged as the base program for composition. Used in
  builds_pack_rev_via_fieldsL.\<close>
lemma builds_id: "P \<turnstile>\<^sub>L A \<longmapsto> A" by (rule buildsI[where c=1 and p=IdL]) (simp add: evalL.id)

text \<open>Return a leaf on every input to initialize empty data structures. Used in
  builds_blockTick.\<close>
lemma builds_nil: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>_. NilL)"
 by (rule buildsI[where c=1 and p=UnitL]) (simp add: evalL.unit)

text \<open>Transport a program along a change of input parameters preserving the chosen codes.
  Used in builds_rev_refs_via_fieldsL.\<close>
lemma builds_cong:
 assumes "Q \<turnstile>\<^sub>L B \<longmapsto> C" "\<And>x. P x \<Longrightarrow> Q (f x)"
   "\<And>x. P x \<Longrightarrow> A x = B (f x)" "\<And>x. P x \<Longrightarrow> D x = C (f x)"
 shows "P \<turnstile>\<^sub>L A \<longmapsto> D"
proof -
 obtain p c where h: "\<And>x. Q x \<Longrightarrow> (c * \<parallel>B x\<parallel>) \<turnstile>\<^sub>E p : (B x) \<Down> (C x)"
   using assms(1) by (elim buildsE) blast
 show ?thesis by (rule buildsI[where c=c and p=p]) (simp add: h assms)
qed

text \<open>Restrict an implementation to a smaller domain without changing its witness. Used
  in builds_blockTick.\<close>
lemma builds_weaken: "Q \<turnstile>\<^sub>L A \<longmapsto> B \<Longrightarrow> (\<And>x. P x \<Longrightarrow> Q x) \<Longrightarrow> P \<turnstile>\<^sub>L A \<longmapsto> B"
 unfolding builds_def by blast

text \<open>Compose two implementations using the intermediate tree size to choose a common
  bound. Used in builds_pack_rev_via_fieldsL.\<close>
lemma builds_seq:
 assumes "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. B (f s))" "Q \<turnstile>\<^sub>L B \<longmapsto> C" "\<And>s. P s \<Longrightarrow> Q (f s)"
 shows "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. C (f s))"
proof -
 obtain p c where h: "\<And>x. P x \<Longrightarrow> (c * \<parallel>A x\<parallel>) \<turnstile>\<^sub>E p : (A x) \<Down> (B (f x))"
   using assms(1) by (elim buildsE) blast
 obtain q d where g: "\<And>x. Q x \<Longrightarrow> (d * \<parallel>B x\<parallel>) \<turnstile>\<^sub>E q : (B x) \<Down> (C x)"
   using assms(2) by (elim buildsE) blast
 show ?thesis
 proof (rule buildsI[where c="c+d*c" and p="ThenL p q"])
  fix x assume px: "P x"
  have le: "d * \<parallel>B (f x)\<parallel> \<le> d * (c * \<parallel>A x\<parallel>)"
   using evalL_cost[OF h[OF px]] by (simp add: mult_le_mono1)
  show "((c+d*c)*\<parallel>A x\<parallel>) \<turnstile>\<^sub>E (ThenL p q) : (A x) \<Down> (C (f x))"
   apply (rule evalL.seq[OF evalL_mono[OF h[OF px]] evalL_mono[OF g[OF assms(3)[OF px]]]])
   unfolding add_mult_distrib mult.assoc by (arith, rule order_trans[OF le], arith)
 qed
qed

text \<open>Compute two results from the same input and reserve space for their pairing node.
  Used in builds_handover_via_rev.\<close>
lemma builds_fork:
 assumes "P \<turnstile>\<^sub>L A \<longmapsto> B" "P \<turnstile>\<^sub>L A \<longmapsto> C"
 shows "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>x. PairL (B x) (C x))"
proof -
 obtain p c where h: "\<And>x. P x \<Longrightarrow> (c * \<parallel>A x\<parallel>) \<turnstile>\<^sub>E p : (A x) \<Down> (B x)"
   using assms(1) by (elim buildsE) blast
 obtain q d where g: "\<And>x. P x \<Longrightarrow> (d * \<parallel>A x\<parallel>) \<turnstile>\<^sub>E q : (A x) \<Down> (C x)"
   using assms(2) by (elim buildsE) blast
 show ?thesis
 proof (rule buildsI[where c="Suc (c+d)" and p="ForkL p q"])
  fix x assume px: "P x"
  show "(Suc (c+d)*\<parallel>A x\<parallel>) \<turnstile>\<^sub>E (ForkL p q) : (A x) \<Down> (PairL (B x) (C x))"
   apply (rule evalL.fork[OF evalL_mono[OF h[OF px]] evalL_mono[OF g[OF px]]])
   apply (simp add: add_mult_distrib; arith)
   apply (simp add: add_mult_distrib; arith)
   using evalL_cost[OF h[OF px]] evalL_cost[OF g[OF px]] bitsL_positive[of "A x"]
   by (simp_all add: add_mult_distrib; arith)
 qed
qed

text \<open>Build any fixed tree from leaves and pairs with an input-independent program. Used
  in builds_pack_rev_via_fieldsL.\<close>
lemma builds_const: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>_. a)" by (induction a) (auto intro: builds_nil builds_fork)

text \<open>Project the first field of a computed pair. Used in builds_scannerTickL.\<close>
lemma builds_left:
 assumes "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>x. PairL (B x) (C x))"
 shows "P \<turnstile>\<^sub>L A \<longmapsto> B"
proof -
 obtain p c where h: "\<And>x. P x \<Longrightarrow> (c * \<parallel>A x\<parallel>) \<turnstile>\<^sub>E p : (A x) \<Down> (PairL (B x) (C x))"
   using assms by (elim buildsE) blast
 show ?thesis by (rule buildsI[where c=c and p="ThenL p LeftL"])
   (auto intro!: evalL.seq[OF h evalL.left] dest: evalL_cost[OF h])
qed

text \<open>Project the second field of a computed pair. Used in builds_strip_lastL.\<close>
lemma builds_right:
 assumes "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>x. PairL (B x) (C x))"
 shows "P \<turnstile>\<^sub>L A \<longmapsto> C"
proof -
 obtain p c where h: "\<And>x. P x \<Longrightarrow> (c * \<parallel>A x\<parallel>) \<turnstile>\<^sub>E p : (A x) \<Down> (PairL (B x) (C x))"
   using assms by (elim buildsE) blast
 show ?thesis by (rule buildsI[where c=c and p="ThenL p RightL"])
   (auto intro!: evalL.seq[OF h evalL.right] dest: evalL_cost[OF h])
qed

text \<open>Choose between two implementations by testing for a leaf. Used in builds_blockTick.\<close>
lemma builds_test:
 assumes "P \<turnstile>\<^sub>L A \<longmapsto> G" "(\<lambda>x. P x \<and> G x \<noteq> NilL) \<turnstile>\<^sub>L A \<longmapsto> B" "(\<lambda>x. P x \<and> G x = NilL) \<turnstile>\<^sub>L A \<longmapsto> B"
 shows "P \<turnstile>\<^sub>L A \<longmapsto> B"
proof -
 obtain r e where a: "\<And>x. P x \<Longrightarrow> (e * \<parallel>A x\<parallel>) \<turnstile>\<^sub>E r : (A x) \<Down> (G x)"
   using assms(1) by (elim buildsE) blast
 obtain p c where h: "\<And>x. P x \<and> G x \<noteq> NilL \<Longrightarrow> (c * \<parallel>A x\<parallel>) \<turnstile>\<^sub>E p : (A x) \<Down> (B x)"
   using assms(2) by (elim buildsE) blast
 obtain q d where g: "\<And>x. P x \<and> G x = NilL \<Longrightarrow> (d * \<parallel>A x\<parallel>) \<turnstile>\<^sub>E q : (A x) \<Down> (B x)"
   using assms(3) by (elim buildsE) blast
 show ?thesis
 proof (rule buildsI[where c="e+c+d" and p="TestL r p q"])
  fix x assume px: "P x"
  let ?k = "(e+c+d)*\<parallel>A x\<parallel>"
  have r: "?k \<turnstile>\<^sub>E r : (A x) \<Down> (G x)" by (rule evalL_mono[OF a[OF px]]) (simp add: add_mult_distrib)
  show "?k \<turnstile>\<^sub>E (TestL r p q) : (A x) \<Down> (B x)"
  proof (cases "G x")
   case NilL show ?thesis by (rule evalL.no[OF r[unfolded NilL] evalL_mono[OF g]])
     (simp_all add: px NilL add_mult_distrib)
  next
   case (PairL u v) show ?thesis by (rule evalL.yes[OF r[unfolded PairL] evalL_mono[OF h]])
     (simp_all add: px PairL add_mult_distrib)
  qed
 qed
qed

section \<open>Finite decisions over represented data\<close>

text \<open>Comparison with a fixed datum is a finite decision tree.
In the nonempty branch both children can safely be projected.
The recursive calls inspect strictly smaller parts of the constant.\<close>

text \<open>Compile equality with a fixed tree into a branch on the result. Used in
  builds_phases.\<close>
lemma builds_equal:
 assumes "P \<turnstile>\<^sub>L A \<longmapsto> G"
   "(\<lambda>s. P s \<and> G s = a) \<turnstile>\<^sub>L A \<longmapsto> B"
   "(\<lambda>s. P s \<and> G s \<noteq> a) \<turnstile>\<^sub>L A \<longmapsto> B"
 shows "P \<turnstile>\<^sub>L A \<longmapsto> B"
 using assms
proof (induction a arbitrary: P G)
 case NilL
 show ?case by (rule builds_test[OF NilL.prems(1,3,2)])
next
 case (PairL u v)
 let ?L = "\<lambda>s. case G s of NilL \<Rightarrow> NilL | PairL a b \<Rightarrow> a"
 let ?R = "\<lambda>s. case G s of NilL \<Rightarrow> NilL | PairL a b \<Rightarrow> b"
 let ?nonempty = "\<lambda>s. P s \<and> G s \<noteq> NilL"
 let ?left = "\<lambda>s. ?nonempty s \<and> ?L s = u"
 have decomp: "\<And>s. G s \<noteq> NilL \<Longrightarrow> PairL (?L s) (?R s) = G s" by (rename_tac s, case_tac "G s") auto
 have parts: "?nonempty \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. PairL (?L s) (?R s))"
   by (rule builds_cong[OF PairL.prems(1), where f=id]) (auto intro: decomp)
 have left: "?nonempty \<turnstile>\<^sub>L A \<longmapsto> ?L" by (rule builds_left[OF parts])
 have right: "?left \<turnstile>\<^sub>L A \<longmapsto> ?R" by (rule builds_weaken[OF builds_right[OF parts]]) simp
 have eq: "\<And>s. G s = PairL u v \<longleftrightarrow> G s \<noteq> NilL \<and> ?L s = u \<and> ?R s = v"
   by (rename_tac s, case_tac "G s") auto
 have both: "?left \<turnstile>\<^sub>L A \<longmapsto> B"
 proof (rule PairL.IH(2)[OF right])
  show "(\<lambda>s. ?left s \<and> ?R s = v) \<turnstile>\<^sub>L A \<longmapsto> B"
    by (rule builds_weaken[OF PairL.prems(2)]) (auto simp: eq)
  show "(\<lambda>s. ?left s \<and> ?R s \<noteq> v) \<turnstile>\<^sub>L A \<longmapsto> B"
    by (rule builds_weaken[OF PairL.prems(3)]) (auto simp: eq)
 qed
 have nonempty: "?nonempty \<turnstile>\<^sub>L A \<longmapsto> B"
 proof (rule PairL.IH(1)[OF left both])
  show "(\<lambda>s. ?nonempty s \<and> ?L s \<noteq> u) \<turnstile>\<^sub>L A \<longmapsto> B"
    by (rule builds_weaken[OF PairL.prems(3)]) (auto simp: eq)
 qed
 show ?case
   by (rule builds_test[OF PairL.prems(1) nonempty], rule builds_weaken[OF PairL.prems(3)]) simp
qed

text \<open>Only the discriminator needs a finite range. Branches may use the
entire input, including any values outside the finite code.\<close>

text \<open>Dispatch on a finite family of coded cases using fixed equality tests. Used in
  builds_event_word.\<close>
theorem builds_cases:
 assumes guard: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. e (x s))"
     and fin: "finite S"
     and inj: "inj_on e S"
     and cover: "\<And>s. P s \<Longrightarrow> x s\<in>S"
     and branch: "\<And>i. i\<in>S \<Longrightarrow> (\<lambda>s. P s \<and> x s=i) \<turnstile>\<^sub>L A \<longmapsto> B"
 shows "P \<turnstile>\<^sub>L A \<longmapsto> B"
 using fin guard inj cover branch
proof (induction S arbitrary: P rule: finite_induct)
 case empty
 show ?case by (rule buildsI[where p=IdL and c=1]) (use empty.prems(3) in blast)
next
 case (insert i S)
 let ?other = "\<lambda>s. P s \<and> e (x s) \<noteq> e i"
 have yes: "(\<lambda>s. P s \<and> e (x s) = e i) \<turnstile>\<^sub>L A \<longmapsto> B"
 proof (rule builds_weaken[OF insert.prems(4)[of i]])
  show "i \<in> insert i S" by simp
  fix s assume a: "P s \<and> e (x s) = e i"
  have "x s = i" by (rule inj_onD[OF insert.prems(2)]) (use a insert.prems(3) in auto)
  then show "P s \<and> x s = i" using a by simp
 qed
 have no: "?other \<turnstile>\<^sub>L A \<longmapsto> B"
 proof (rule insert.IH)
  show "?other \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. e (x s))" by (rule builds_weaken[OF insert.prems(1)]) simp
  show "inj_on e S" by (rule inj_on_subset[OF insert.prems(2)]) auto
  show "\<And>s. ?other s \<Longrightarrow> x s \<in> S" using insert.prems(3) by auto
  fix j assume "j \<in> S"
  then have br: "(\<lambda>s. P s \<and> x s=j) \<turnstile>\<^sub>L A \<longmapsto> B" by (rule insert.prems(4)[OF insertI2])
  show "(\<lambda>s. ?other s \<and> x s=j) \<turnstile>\<^sub>L A \<longmapsto> B" by (rule builds_weaken[OF br]) simp
 qed
 show ?case by (rule builds_equal[OF insert.prems(1) yes no])
qed

text \<open>Implement a finite table of outputs by case analysis. Used in
  builds_handover_via_rev.\<close>
theorem builds_finite:
 assumes "finite S" "inj_on e S"
 shows "(\<lambda>x. x\<in>S) \<turnstile>\<^sub>L e \<longmapsto> f"
proof (rule builds_cases[where S=S and e=e and x="\<lambda>x. x"])
 show "(\<lambda>x. x\<in>S) \<turnstile>\<^sub>L e \<longmapsto> e" by (rule builds_id)
 show "finite S" "inj_on e S" using assms by auto
 show "\<And>x. x\<in>S \<Longrightarrow> x\<in>S" by simp
 fix i assume "i\<in>S"
 show "(\<lambda>x. x\<in>S \<and> x=i) \<turnstile>\<^sub>L e \<longmapsto> f"
   by (rule builds_cong[OF builds_const[where P="\<lambda>_. True" and A=e and a="f i"], where f=id]) auto
qed

section \<open>Linear-space traversal of lists\<close>

text \<open>A single loop transfers the elements of its left list, applying
  the element program as it goes, onto the front of the right list.
  We charge each unprocessed element for its image in advance.\<close>

text \<open>Accumulate mapped elements in reverse during a bounded traversal.\<close>
definition revmap_step where
 "revmap_step p =
    TestL LeftL
      (ForkL (ForkL UnitL UnitL)
         (ForkL (ThenL LeftL RightL)
           (ForkL (ThenL (ThenL LeftL LeftL) p) RightL)))
      (ForkL UnitL RightL)"

text \<open>Evaluate a traversal with a reversed map accumulator. Used in builds_revmap.\<close>
lemma eval_revmap:
 assumes h: "\<And>x. x \<in> set xs \<Longrightarrow> (c * \<parallel>e x\<parallel>) \<turnstile>\<^sub>E p : (e x) \<Down> (f x)"
 and b: "Suc c * \<parallel>listL e xs\<parallel> + \<parallel>listL f ys\<parallel> + 5 \<le> k"
 shows "k \<turnstile>\<^sub>E (LoopL (revmap_step p)) : (PairL (listL e xs) (listL f ys)) \<Down>
        (listL f (rev xs @ ys))"
 using h b
proof (induction xs arbitrary: ys)
 case Nil
 have cap: "\<parallel>doneL (listL f ys)\<parallel> \<le> k" using Nil.prems(2) by simp
 show ?case
   unfolding revmap_step_def
   apply (simp only: listL.simps rev.simps append.simps)
   by (rule evalL.stop[OF evalL.no[OF evalL.left[OF cap]
       evalL.fork[OF evalL.unit[OF cap] evalL.right[OF cap] cap]]])
next
 case (Cons x xs)
 let ?es = "listL e xs"
 let ?fs = "listL f ys"
 let ?in = "PairL (PairL (e x) ?es) ?fs"
 let ?out = "PairL ?es (PairL (f x) ?fs)"
 have hx: "(c * \<parallel>e x\<parallel>) \<turnstile>\<^sub>E p : (e x) \<Down> (f x)" by (rule Cons.prems(1)) simp
 have bound: "Suc c * \<parallel>?es\<parallel> + \<parallel>listL f (x#ys)\<parallel> + 5 \<le> k"
   using Cons.prems(2) evalL_cost[OF hx] by (simp add: distrib_left; arith)
 have inp: "\<parallel>?in\<parallel> \<le> k" and obj: "c * \<parallel>e x\<parallel> \<le> k"
   by ((use Cons.prems(2) in \<open>simp add: distrib_left; arith\<close>)+)
 have fst: "k \<turnstile>\<^sub>E LeftL : ?in \<Down> (PairL (e x) ?es)" by (rule evalL.left[OF inp])
 have tail: "k \<turnstile>\<^sub>E (ThenL LeftL RightL) : ?in \<Down> ?es"
   by (rule evalL.seq[OF fst evalL.right]) (use inp in simp)
 have head: "k \<turnstile>\<^sub>E (ThenL (ThenL LeftL LeftL) p) : ?in \<Down> (f x)"
   by (rule evalL.seq[OF evalL.seq[OF fst evalL.left] evalL_mono[OF hx obj]])
     (use inp in simp)
 have step: "k \<turnstile>\<^sub>E (revmap_step p) : ?in \<Down> (moreL ?out)"
   unfolding revmap_step_def
   apply (rule evalL.yes[OF fst])
   apply (rule evalL.fork[OF evalL.fork[OF evalL.unit[OF inp] evalL.unit[OF inp]]
     evalL.fork[OF tail evalL.fork[OF head evalL.right[OF inp]]]])
   by ((use bound in \<open>simp; arith\<close>)+)
 have rec: "k \<turnstile>\<^sub>E (LoopL (revmap_step p)) : ?out \<Down> (listL f (rev xs @ x#ys))"
   using Cons.IH[OF _ bound] Cons.prems(1) by simp
 show ?case using evalL.again[OF step rec] by simp
qed

text \<open>Map encoded elements into a reversed accumulator under a linear bound. Used in
  builds_rev.\<close>
lemma builds_revmap:
 assumes xs: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. listL e (xs s))"
 and ys: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. listL f (ys s))"
 and conv: "Q \<turnstile>\<^sub>L e \<longmapsto> f"
 and valid: "\<And>s x. P s \<Longrightarrow> x \<in> set (xs s) \<Longrightarrow> Q x"
 shows "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. listL f (rev (xs s) @ ys s))"
proof -
 obtain p c where act: "\<And>x. Q x \<Longrightarrow> (c * \<parallel>e x\<parallel>) \<turnstile>\<^sub>E p : (e x) \<Down> (f x)"
   using conv by (elim buildsE) blast
 obtain q d where init: "\<And>s. P s \<Longrightarrow> (d * \<parallel>A s\<parallel>) \<turnstile>\<^sub>E q : (A s) \<Down>
      (PairL (listL e (xs s)) (listL f (ys s)))"
   using builds_fork[OF xs ys] by (elim buildsE) blast
 show ?thesis
 proof (rule buildsI[where p="ThenL q (LoopL (revmap_step p))" and c="(c+6)*d"])
  fix s assume st: "P s"
  let ?es = "listL e (xs s)"
  let ?fs = "listL f (ys s)"
  have cap: "\<parallel>PairL ?es ?fs\<parallel> \<le> d * \<parallel>A s\<parallel>"
    using evalL_cost[OF init[OF st]] by simp
  have up: "(c+6) * \<parallel>PairL ?es ?fs\<parallel> \<le> (c+6)*(d*\<parallel>A s\<parallel>)" by (rule mult_le_mono2[OF cap])
  show "((c+6)*d*\<parallel>A s\<parallel>) \<turnstile>\<^sub>E (ThenL q (LoopL (revmap_step p))) : (A s) \<Down>
           (listL f (rev (xs s) @ ys s))"
   unfolding mult.assoc
   apply (rule evalL.seq[OF evalL_mono[OF init[OF st]] eval_revmap[where c=c]])
   subgoal by (simp add: distrib_right)
   subgoal by (rule act) (auto intro: valid[OF st])
   subgoal by (rule order_trans[OF _ up]) (simp add: distrib_left distrib_right; arith)
   done
 qed
qed

text \<open>Reverse a list by specializing the reverse-map program. Used in builds_strip_lastL.\<close>
lemma builds_rev:
 assumes xs: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. listL e (xs s))"
 shows "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. listL e (rev (xs s)))"
 using builds_revmap[OF xs, where ys="\<lambda>_. []" and Q="\<lambda>_. True" and f=e]
 by (simp add: builds_id builds_nil)

text \<open>Concatenate encoded lists without changing the order of either operand. Used in
  builds_pack_rev_via_fieldsL.\<close>
lemma builds_append:
 assumes xs: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. listL e (xs s))"
 and ys: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. listL e (ys s))"
 shows "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. listL e (xs s @ ys s))"
 using builds_revmap[OF builds_rev[OF xs] ys builds_id, where Q="\<lambda>_. True"] by simp

text \<open>Lift an elementwise change of representation to a whole list without changing its
  values or order. Used in builds_map.\<close>
lemma builds_listL:
 assumes xs: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. listL e (xs s))"
 and conv: "Q \<turnstile>\<^sub>L e \<longmapsto> f"
 and valid: "\<And>s x. P s \<Longrightarrow> x \<in> set (xs s) \<Longrightarrow> Q x"
 shows "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. listL f (xs s))"
 using builds_revmap[OF builds_rev[OF xs] _ conv, where ys="\<lambda>_. []"]
 by (simp add: builds_nil valid)

text \<open>Distribute element coding through a list transformation. Used in pieceChunkL_data.\<close>
lemma listL_map:
 "listL f (map h xs) = listL (\<lambda>x. f (h x)) xs" by (induction xs) simp_all

text \<open>Use the element program to map a function over a list and encode the resulting
  elements in order. Used in builds_handover_via_rev.\<close>
lemma builds_map:
 assumes "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. listL e (xs s))"
 and "Q \<turnstile>\<^sub>L e \<longmapsto> (\<lambda>x. f (h x))"
 and "\<And>s x. P s \<Longrightarrow> x \<in> set (xs s) \<Longrightarrow> Q x"
 shows "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. listL f (map h (xs s)))"
 unfolding listL_map by (rule builds_listL[OF assms])

text \<open>Compute how appending encoded lists combines their storage costs. Used in
  eval_mealy.\<close>
lemma listL_append_cost:
 "\<parallel>listL e (xs@ys)\<parallel> + 1 = \<parallel>listL e xs\<parallel> + \<parallel>listL e ys\<parallel>"
 by (induction xs) (simp_all add: add.assoc)

text \<open>Bound the number of elements by the tree size of the list. Used in builds_document.\<close>
lemma listL_length_bound:
 "Suc (length xs) \<le> \<parallel>listL e xs\<parallel>" by (induction xs; simp; arith)

text \<open>Turn a per-element code bound into an overall list bound. Used in
  symbol_list_bound.\<close>
lemma listL_upper:
 "(\<And>x. x \<in> set xs \<Longrightarrow> \<parallel>e x\<parallel> \<le> C) \<Longrightarrow> \<parallel>listL e xs\<parallel> \<le> Suc (Suc C * length xs)"
proof (induction xs)
 case Nil then show ?case by simp
next
 case (Cons x xs)
 have tail: "\<parallel>listL e xs\<parallel> \<le> Suc (Suc C * length xs)" by (rule Cons.IH) (simp add: Cons.prems)
 have head: "\<parallel>e x\<parallel> \<le> C" by (rule Cons.prems) simp
 show ?case using tail head by (simp; arith)
qed

section \<open>Finite-state transducers with final output\<close>

text \<open>Interpret a finite-state pass with output on transitions and at end of input.\<close>
fun mealyL :: "('q \<Rightarrow> 'a \<Rightarrow> 'q \<times> 'b list) \<Rightarrow> ('q \<Rightarrow> 'b list) \<Rightarrow> 'q \<Rightarrow> 'a list \<Rightarrow> 'b list" where
 "mealyL d h q [] = h q"
| "mealyL d h q (x#xs) = snd (d q x) @ mealyL d h (fst (d q x)) xs"

text \<open>The code of a state can be chosen by induction over the finite
state set. The encoding of the output symbols need not be injective.\<close>

text \<open>Relate finite control codes to the representation of a transducer state. Used in
  builds_word_start.\<close>
lemma mealy_code:
 assumes "finite Q"
 shows "\<exists>u. inj_on (u :: 'q \<Rightarrow> datumL) (Q :: 'q set)"
 using assms
proof (induction Q rule: finite_induct)
 case empty
 show ?case by simp
next
 case (insert q Q)
 obtain u :: "'q \<Rightarrow> datumL" where inj: "inj_on u Q" using insert.IH by blast
 show ?case
   by (rule exI[where x="\<lambda>r. if r=q then NilL else PairL NilL (u r)"])
      (use inj in \<open>auto simp: inj_on_def split: if_splits\<close>)
qed

text \<open>Encode the control, unread word and accumulator of the finite-state pass.\<close>
definition mealyData where
 "mealyData u e g s =
    PairL (u (fst s)) (PairL (listL e (fst (snd s))) (listL g (snd (snd s))))"

text \<open>Implement the next iteration of the finite-state pass as a tagged result.\<close>
definition mealyNext where
 "mealyNext u e g d h s =
  (let q = fst s; xs = fst (snd s); ys = snd (snd s) in
    if xs=[] then doneL (listL g (ys @ h q))
    else moreL (mealyData u e g (fst (d q (hd xs)), tl xs, ys @ snd (d q (hd xs)))))"

text \<open>Expose the components needed for one finite-state transition. Used in mealy_output.\<close>
lemma mealy_parts:
 "P \<turnstile>\<^sub>L (mealyData u e g) \<longmapsto> (\<lambda>s. u (fst s))"
 "P \<turnstile>\<^sub>L (mealyData u e g) \<longmapsto> (\<lambda>s. listL e (fst (snd s)))"
 "P \<turnstile>\<^sub>L (mealyData u e g) \<longmapsto> (\<lambda>s. listL g (snd (snd s)))"
 unfolding mealyData_def
 by (rule builds_left[OF builds_id],
     rule builds_left[OF builds_right[OF builds_id]],
     rule builds_right[OF builds_right[OF builds_id]])

text \<open>Relate the output accumulator to the remaining transduction. Used in mealy_emit.\<close>
lemma mealy_output:
 "P \<turnstile>\<^sub>L (mealyData u e g) \<longmapsto> (\<lambda>s. listL g (snd (snd s) @ w))"
 by (rule builds_append[OF mealy_parts(3) builds_const])

text \<open>Unfold a finite-state computation on a leading symbol. Used in mealy_emit.\<close>
lemma mealy_cons:
 assumes nz: "\<And>s. P s \<Longrightarrow> fst (snd s) \<noteq> []"
 shows "P \<turnstile>\<^sub>L (mealyData u e g) \<longmapsto>
    (\<lambda>s. PairL (e (hd (fst (snd s)))) (listL e (tl (fst (snd s)))))"
proof (rule builds_cong[OF mealy_parts(2), where f=id and P=P])
 fix s assume "P s"
 then show "P (id s)" by simp
next
 fix s assume "P s"
 show "mealyData u e g s = mealyData u e g (id s)" by simp
next
 fix s assume "P s"
 then show "PairL (e (hd (fst (snd s)))) (listL e (tl (fst (snd s)))) =
       listL e (fst (snd (id s)))" using nz[of s] by (cases "fst (snd s)") auto
qed

text \<open>Account for the output appended by one finite-state step. Used in
  builds_mealy_step.\<close>
lemma mealy_emit:
 assumes nz: "\<And>s. P s \<Longrightarrow> fst (snd s) \<noteq> []"
     and state: "\<And>s. P s \<Longrightarrow> fst s=q"
     and sym: "\<And>s. P s \<Longrightarrow> hd (fst (snd s))=x"
 shows "P \<turnstile>\<^sub>L (mealyData u e g) \<longmapsto> (mealyNext u e g d h)"
proof -
 have raw: "P \<turnstile>\<^sub>L (mealyData u e g) \<longmapsto>
     (\<lambda>s. moreL (PairL (u (fst (d q x)))
       (PairL (listL e (tl (fst (snd s)))) (listL g (snd (snd s) @ snd (d q x))))))"
   by (rule builds_fork[OF builds_const builds_fork[OF builds_const
       builds_fork[OF builds_right[OF mealy_cons[OF nz]] mealy_output]]])
 show ?thesis by (rule builds_cong[OF raw, where f=id])
   (simp_all add: mealyNext_def Let_def mealyData_def state nz sym)
qed

text \<open>Implement the transition and terminal cases of a finite-state pass. Used in
  builds_mealy.\<close>
lemma builds_mealy_step:
 assumes syms: "finite S" and dec: "inj_on e S"
     and states: "finite (UNIV::'q set)" and code: "inj (u::'q \<Rightarrow> datumL)"
 shows "(\<lambda>s. set (fst (snd s)) \<subseteq> S) \<turnstile>\<^sub>L (mealyData u e g) \<longmapsto> (mealyNext u e g d h)"
proof (rule builds_cases[OF mealy_parts(1) states code])
 show "\<And>s. set (fst (snd s)) \<subseteq> S \<Longrightarrow> fst s\<in>UNIV" by simp
 fix q :: 'q assume "q\<in>UNIV"
 let ?P = "\<lambda>s. set (fst (snd s)) \<subseteq> S \<and> fst s=q"
 show "?P \<turnstile>\<^sub>L (mealyData u e g) \<longmapsto> (mealyNext u e g d h)"
 proof (rule builds_test[OF mealy_parts(2)])
  let ?C = "\<lambda>s. ?P s \<and> listL e (fst (snd s)) \<noteq> NilL"
  have nz: "\<And>s. ?C s \<Longrightarrow> fst (snd s) \<noteq> []" by auto
  show "?C \<turnstile>\<^sub>L (mealyData u e g) \<longmapsto> (mealyNext u e g d h)"
  proof (rule builds_cases[OF builds_left[OF mealy_cons[OF nz]] syms dec])
   fix s assume p: "?C s"
   show "hd (fst (snd s)) \<in> S" using hd_in_set[OF nz[OF p]] p by blast
  next
   fix x assume "x\<in>S"
   show "(\<lambda>s. ?C s \<and> hd (fst (snd s))=x) \<turnstile>\<^sub>L
          (mealyData u e g) \<longmapsto> (mealyNext u e g d h)"
    by (rule mealy_emit[where q=q and x=x]) (auto intro: nz)
  qed
 next
  let ?E = "\<lambda>s. ?P s \<and> listL e (fst (snd s)) = NilL"
  have empty: "\<And>s. ?E s \<Longrightarrow> fst (snd s) = []" by (rename_tac s, case_tac "fst (snd s)") auto
  have raw: "?E \<turnstile>\<^sub>L (mealyData u e g) \<longmapsto> (\<lambda>s. doneL (listL g (snd (snd s) @ h q)))"
    by (rule builds_fork[OF builds_nil mealy_output])
  show "?E \<turnstile>\<^sub>L (mealyData u e g) \<longmapsto> (mealyNext u e g d h)"
    apply (rule builds_cong[OF raw, where f=id])
    apply simp
    apply simp
    subgoal for s using empty[of s] by (simp add: mealyNext_def Let_def)
    done
 qed
qed

text \<open>One loop step sees a bounded state, a suffix of the input,
and an output prefix. Reserve D bits for each future transition.
The final output is covered by the cost of the terminating step.\<close>

text \<open>Simulate the finite-state pass by bounded tree iteration. Used in builds_mealy.\<close>
lemma eval_mealy:
 assumes step: "\<And>s. set (fst (snd s)) \<subseteq> S \<Longrightarrow>
    (c * \<parallel>mealyData u e g s\<parallel>) \<turnstile>\<^sub>E p : (mealyData u e g s) \<Down> (mealyNext u e g d h s)"
     and st: "\<And>q. \<parallel>u q\<parallel> \<le> U"
     and out: "\<And>q x. x \<in> S \<Longrightarrow> \<parallel>listL g (snd (d q x))\<parallel> \<le> D"
     and dom: "set xs \<subseteq> S"
     and cap: "2 + U + \<parallel>listL e xs\<parallel> + \<parallel>listL g ys\<parallel> + D * length xs \<le> r"
 shows "(c*r) \<turnstile>\<^sub>E (LoopL p) : (mealyData u e g (q,xs,ys)) \<Down>
              (listL g (ys @ mealyL d h q xs))"
proof -
 have run: "\<And>q xs ys. set xs \<subseteq> S \<Longrightarrow>
    2 + U + \<parallel>listL e xs\<parallel> + \<parallel>listL g ys\<parallel> + D * length xs \<le> r \<Longrightarrow>
    (c*r) \<turnstile>\<^sub>E p : (mealyData u e g (q,xs,ys)) \<Down> (mealyNext u e g d h (q,xs,ys))"
 proof -
  fix q xs ys
  assume dom': "set xs \<subseteq> S"
     and cap': "2 + U + \<parallel>listL e xs\<parallel> + \<parallel>listL g ys\<parallel> + D * length xs \<le> r"
  have bound: "\<parallel>mealyData u e g (q,xs,ys)\<parallel> \<le> r"
    using cap' st[of q] by (simp add: mealyData_def; arith)
  show "(c*r) \<turnstile>\<^sub>E p : (mealyData u e g (q,xs,ys)) \<Down> (mealyNext u e g d h (q,xs,ys))"
    by (rule evalL_mono[OF step mult_le_mono2[OF bound]]) (simp add: dom')
 qed
 show ?thesis using dom cap
 proof (induction xs arbitrary: q ys)
  case Nil
  have last: "(c*r) \<turnstile>\<^sub>E p : (mealyData u e g (q,[],ys)) \<Down> (doneL (listL g (ys @ h q)))"
    using run[OF Nil.prems, where q=q] by (simp add: mealyNext_def)
  show ?case using evalL.stop[OF last] by simp
 next
  case (Cons x xs)
  let ?q = "fst (d q x)"
  let ?w = "snd (d q x)"
  have first: "(c*r) \<turnstile>\<^sub>E p : (mealyData u e g (q,x#xs,ys)) \<Down>
                  (moreL (mealyData u e g (?q,xs,ys @ ?w)))"
    using run[OF Cons.prems, where q=q] by (simp add: mealyNext_def)
  have valid: "x\<in>S" "set xs \<subseteq> S" using Cons.prems(1) by auto
  have left: "2 + U + \<parallel>listL e xs\<parallel> + \<parallel>listL g (ys @ ?w)\<parallel> + D * length xs \<le> r"
    using listL_append_cost[of g ys ?w] out[OF valid(1), where q=q] Cons.prems(2)
    by (simp; arith)
  show ?case using evalL.again[OF first Cons.IH[OF valid(2) left, where q="?q"]] by simp
 qed
qed

text \<open>Iterate a finite-state transducer as a bounded tree program. Used in
  builds_block_passL.\<close>
theorem builds_mealy:
 fixes q :: 'q and d :: "'q \<Rightarrow> 'a \<Rightarrow> 'q \<times> 'b list"
 assumes syms: "finite S" and dec: "inj_on e S" and states: "finite (UNIV::'q set)"
 shows "(\<lambda>xs. set xs \<subseteq> S) \<turnstile>\<^sub>L (listL e) \<longmapsto> (\<lambda>xs. listL g (mealyL d h q xs))"
proof -
 obtain u :: "'q \<Rightarrow> datumL" where code: "inj u" using mealy_code[OF states] by blast
 let ?U = "Max ((\<lambda>r. \<parallel>u r\<parallel>) ` UNIV)"
 let ?w = "\<lambda>z. \<parallel>listL g (snd (d (fst z) (snd z)))\<parallel>"
 let ?D = "Max (?w ` (UNIV \<times> S))"
 have st: "\<And>r. \<parallel>u r\<parallel> \<le> ?U" by (rule Max_ge[OF finite_imageI[OF states]]) (rule imageI, simp)
 have out: "\<And>r x. x\<in>S \<Longrightarrow> \<parallel>listL g (snd (d r x))\<parallel> \<le> ?D"
 proof -
  fix r :: 'q and x assume "x\<in>S"
  then have "?w (r,x) \<in> ?w ` (UNIV \<times> S)" by (rule_tac imageI) simp
  then have "?w (r,x) \<le> ?D"
    by (rule Max_ge[OF finite_imageI[OF finite_cartesian_product[OF states syms]]])
  then show "\<parallel>listL g (snd (d r x))\<parallel> \<le> ?D" by simp
 qed
 obtain p c where step: "\<And>s. set (fst (snd s)) \<subseteq> S \<Longrightarrow>
     (c * \<parallel>mealyData u e g s\<parallel>) \<turnstile>\<^sub>E p : (mealyData u e g s) \<Down> (mealyNext u e g d h s)"
   using builds_mealy_step[OF syms dec states code, where d=d and g=g and h=h] by (elim buildsE) blast
 have start: "(\<lambda>xs. set xs \<subseteq> S) \<turnstile>\<^sub>L (listL e) \<longmapsto> (\<lambda>xs. mealyData u e g (q,xs,[]))"
   by (simp add: mealyData_def builds_fork builds_const builds_id)
 obtain a b where init: "\<And>xs. set xs \<subseteq> S \<Longrightarrow>
    (b * \<parallel>listL e xs\<parallel>) \<turnstile>\<^sub>E a : (listL e xs) \<Down> (mealyData u e g (q,xs,[]))"
   using start by (elim buildsE) blast
 let ?C = "?U + ?D + 4"
 show ?thesis
 proof (rule buildsI[where p="ThenL a (LoopL p)" and c="b+c*?C"])
  fix xs assume dom: "set xs \<subseteq> S"
  let ?n = "\<parallel>listL e xs\<parallel>"
  have len: "Suc (length xs) \<le> ?n" by (rule listL_length_bound)
  have mul: "?D * length xs \<le> ?D * ?n" by (rule mult_le_mono2) (use len in arith)
  have one: "?U * 1 \<le> ?U * ?n" by (rule mult_le_mono2) (use len in arith)
  have cap: "2 + ?U + ?n + \<parallel>listL g []\<parallel> + ?D * length xs \<le> ?C * ?n"
    using len mul one by (simp add: distrib_right; arith)
  have loop: "(c*(?C * ?n)) \<turnstile>\<^sub>E (LoopL p) : (mealyData u e g (q,xs,[])) \<Down> (listL g (mealyL d h q xs))"
    using eval_mealy[OF step st out dom cap, where q=q] by simp
  show "((b+c*?C) * ?n) \<turnstile>\<^sub>E (ThenL a (LoopL p)) : (listL e xs) \<Down> (listL g (mealyL d h q xs))"
    by (rule evalL.seq[OF evalL_mono[OF init[OF dom]] evalL_mono[OF loop]])
       (simp_all add: distrib_right mult.assoc)
 qed
qed

section \<open>Words delimited by a pending argument count\<close>

text \<open>Count the child positions still to fill while reading a field so a reversal can
  move the whole field as one unit.\<close>
inductive fieldL for a where
 last: "h + a x = 0 \<Longrightarrow> fieldL a (Suc h) [x]"
| more: "fieldL a (h + a x) xs \<Longrightarrow> fieldL a (Suc h) (x#xs)"

text \<open>Require a positive initial count for any complete field so an empty sequence of
  pending positions cannot consume a tag. Used in eval_arity_fieldL.\<close>
lemma fieldL_nonzero: "fieldL a n xs \<Longrightarrow> 0 < n" by (induction rule: fieldL.induct) simp_all

text \<open>Charge the pending child positions to the symbols of a complete field. Used in
  eval_arity_fieldL.\<close>
lemma fieldL_bound: "fieldL a n xs \<Longrightarrow> n \<le> length xs" by (induction rule: fieldL.induct; simp; arith)

section \<open>Reversing a sequence of fields without separators\<close>

text \<open>Read one token for each pending argument, then add one argument
  for each child of that token. A zero count ends a field. Its reversed
  prefix is then restored to forward order and prepended to the output.
  Only the finite alphabet and the start count are fixed by the program.\<close>

text \<open>Bundle the outstanding count, unread stream, current field and completed fields.\<close>
type_synonym 'a arityStateL = "nat \<times> 'a list \<times> 'a list \<times> 'a list"

text \<open>Read the remaining number of pending positions.\<close>
abbreviation arityCountL where "arityCountL h \<equiv> listL (\<lambda>_. NilL) (replicate h ())"

text \<open>Select the suffix that has yet to be split into fields.\<close>
abbreviation arityRestL where "arityRestL s \<equiv> fst (snd s)"

text \<open>Select the partially collected field.\<close>
abbreviation arityCurL where "arityCurL s \<equiv> fst (snd (snd s))"

text \<open>Select the completed fields in the reversal accumulator.\<close>
abbreviation arityOutL where "arityOutL s \<equiv> snd (snd (snd s))"

text \<open>Consume one position and add the arity of its symbol.\<close>
abbreviation arityUpdateL where
 "arityUpdateL a s \<equiv> (fst s - 1) + a (hd (arityRestL s))"

text \<open>Encode the field traversal registers for bounded iteration.\<close>
definition arityDataL :: "('a \<Rightarrow> datumL) \<Rightarrow> 'a arityStateL \<Rightarrow> datumL" where
 "arityDataL e s =
    PairL (arityCountL (fst s))
      (PairL (listL e (arityRestL s))
        (PairL (listL e (arityCurL s)) (listL e (arityOutL s))))"

text \<open>Advance the field splitter or return the accumulated fields when finished.\<close>
definition arityNextL :: "('a \<Rightarrow> datumL) \<Rightarrow> ('a \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> 'a list \<Rightarrow> 'a arityStateL \<Rightarrow> datumL" where
 "arityNextL e a n pre s =
  (let xs = arityRestL s; ys = arityCurL s; zs = arityOutL s;
       h = arityUpdateL a s; cur = hd xs # ys in
    if xs = [] then doneL (listL e zs)
    else if h = 0 then moreL (arityDataL e (n, drop (length pre) (tl xs), [], pre @ rev cur @ zs))
    else moreL (arityDataL e (h, tl xs, cur, zs)))"

text \<open>Restrict the field traversal to inputs satisfying the splitting invariant.\<close>
definition arityDomL :: "'a set \<Rightarrow> 'a arityStateL \<Rightarrow> bool" where
 "arityDomL S s \<longleftrightarrow> set (arityRestL s) \<subseteq> S \<and> (arityRestL s \<noteq> [] \<longrightarrow> 0 < fst s)"

text \<open>Separate the registers used to traverse an arity-coded stream. Used in
  builds_arity_nextL.\<close>
lemma arity_partsL:
 "P \<turnstile>\<^sub>L (arityDataL e) \<longmapsto> (\<lambda>s. arityCountL (fst s))"
 "P \<turnstile>\<^sub>L (arityDataL e) \<longmapsto> (\<lambda>s. listL e (arityRestL s))"
 "P \<turnstile>\<^sub>L (arityDataL e) \<longmapsto> (\<lambda>s. listL e (arityCurL s))"
 "P \<turnstile>\<^sub>L (arityDataL e) \<longmapsto> (\<lambda>s. listL e (arityOutL s))"
 unfolding arityDataL_def
 by (rule builds_left[OF builds_id],
     rule builds_left[OF builds_right[OF builds_id]],
     rule builds_left[OF builds_right[OF builds_right[OF builds_id]]],
     rule builds_right[OF builds_right[OF builds_right[OF builds_id]]])

text \<open>Recognize completion when the pending child count reaches zero. Used in
  builds_arity_nextL.\<close>
lemma arity_count_zeroL: "arityCountL h = NilL \<longleftrightarrow> h = 0" by (cases h) simp_all

text \<open>Advance past an encoded position in the field traversal. Used in
  builds_arity_nextL.\<close>
lemma builds_arity_dropL:
 assumes src: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. listL e (xs s))"
 shows "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. listL e (drop k (xs s)))"
 using src
proof (induction k arbitrary: xs)
 case 0 then show ?case by simp
next
 case (Suc k)
 have tail: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. listL e (tl (xs s)))"
 proof (rule builds_test[OF Suc.prems])
  let ?P = "\<lambda>s. P s \<and> listL e (xs s) \<noteq> NilL"
  have both: "?P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. PairL (e (hd (xs s))) (listL e (tl (xs s))))"
    apply (rule builds_cong[OF Suc.prems, where f=id])
    apply simp
    apply simp
    subgoal for s by (cases "xs s") auto
    done
  show "?P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. listL e (tl (xs s)))" by (rule builds_right[OF both])
 next
  let ?Q = "\<lambda>s. P s \<and> listL e (xs s) = NilL"
  show "?Q \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. listL e (tl (xs s)))"
    apply (rule builds_cong[OF builds_nil[where P="?Q" and A=A], where f=id])
    apply simp
    apply simp
    subgoal for s by (cases "xs s") auto
    done
 qed
 show ?case unfolding drop_Suc by (rule Suc.IH[OF tail])
qed

text \<open>Construct the tree representation of the field traversal data. Used in
  builds_arity_nextL.\<close>
lemma builds_arity_dataL:
 assumes "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. arityCountL (h s))"
   "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. listL e (xs s))" "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. listL e (ys s))"
   "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. listL e (zs s))"
 shows "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. arityDataL e (h s, xs s, ys s, zs s))"
 unfolding arityDataL_def fst_conv snd_conv
 by (rule builds_fork[OF assms(1) builds_fork[OF assms(2) builds_fork[OF assms(3,4)]]])

text \<open>Compute the next counter, current field and accumulated output for reversal. Used
  in builds_reverse_prefixed_fieldsL.\<close>
lemma builds_arity_nextL:
 assumes syms: "finite S" and dec: "inj_on e S"
 shows "(arityDomL S) \<turnstile>\<^sub>L (arityDataL e) \<longmapsto> (arityNextL e a n pre)"
proof (rule builds_test[OF arity_partsL(2)])
 let ?P = "\<lambda>s. arityDomL S s \<and> listL e (arityRestL s) \<noteq> NilL"
 let ?x = "\<lambda>s. hd (arityRestL s)"
 let ?tail = "\<lambda>s. tl (arityRestL s)"
 let ?cur = "\<lambda>s. ?x s # arityCurL s"
 have nz: "\<And>s. ?P s \<Longrightarrow> arityRestL s \<noteq> []" by auto
 have pos: "\<And>s. ?P s \<Longrightarrow> 0 < fst s" using nz unfolding arityDomL_def by blast
 have valid: "\<And>s. ?P s \<Longrightarrow> ?x s \<in> S"
   using hd_in_set[OF nz] unfolding arityDomL_def by blast
 have parts: "?P \<turnstile>\<^sub>L (arityDataL e) \<longmapsto> (\<lambda>s. PairL (e (?x s)) (listL e (?tail s)))"
   apply (rule builds_cong[OF arity_partsL(2)[where P="?P"], where f=id])
   apply simp
   apply simp
   subgoal for s using nz[of s] by (cases "arityRestL s") auto
   done
 have count: "?P \<turnstile>\<^sub>L (arityDataL e) \<longmapsto> (\<lambda>s. doneL (arityCountL (fst s - 1)))"
   apply (rule builds_cong[OF arity_partsL(1)[where P="?P"], where f=id])
   apply simp
   apply simp
   subgoal for s using pos[of s] by (cases "fst s") auto
   done
 have extra: "?P \<turnstile>\<^sub>L (arityDataL e) \<longmapsto> (\<lambda>s. arityCountL (a (?x s)))"
   by (rule builds_seq[OF builds_left[OF parts]
         builds_finite[OF syms dec, where f="\<lambda>x. arityCountL (a x)"] valid])
 have update: "?P \<turnstile>\<^sub>L (arityDataL e) \<longmapsto> (\<lambda>s. arityCountL (arityUpdateL a s))"
   unfolding replicate_add by (rule builds_append[OF builds_right[OF count] extra])
 have cur: "?P \<turnstile>\<^sub>L (arityDataL e) \<longmapsto> (\<lambda>s. listL e (?cur s))"
   unfolding listL.simps by (rule builds_fork[OF builds_left[OF parts] arity_partsL(3)])
 show "?P \<turnstile>\<^sub>L (arityDataL e) \<longmapsto> (arityNextL e a n pre)"
 proof (rule builds_test[OF update])
  have stay: "?P \<turnstile>\<^sub>L (arityDataL e) \<longmapsto>
      (\<lambda>s. moreL (arityDataL e (arityUpdateL a s, ?tail s, ?cur s, arityOutL s)))"
    by (rule builds_fork[OF builds_const builds_arity_dataL[OF update
        builds_right[OF parts] cur arity_partsL(4)]])
  show "(\<lambda>s. ?P s \<and> arityCountL (arityUpdateL a s) \<noteq> NilL) \<turnstile>\<^sub>L
             (arityDataL e) \<longmapsto> (arityNextL e a n pre)" by (rule builds_cong[OF stay, where f=id])
       (auto simp: arityNextL_def Let_def arity_count_zeroL dest: nz)
 next
  have out: "?P \<turnstile>\<^sub>L (arityDataL e) \<longmapsto> (\<lambda>s. listL e (pre @ rev (?cur s) @ arityOutL s))"
    by (rule builds_append[OF builds_const builds_append[OF builds_rev[OF cur] arity_partsL(4)]])
  have move: "?P \<turnstile>\<^sub>L (arityDataL e) \<longmapsto>
      (\<lambda>s. moreL (arityDataL e (n, drop (length pre) (?tail s), [],
                        pre @ rev (?cur s) @ arityOutL s)))"
    by (rule builds_fork[OF builds_const builds_arity_dataL[OF builds_const
        builds_arity_dropL[OF builds_right[OF parts]] builds_const out]])
  show "(\<lambda>s. ?P s \<and> arityCountL (arityUpdateL a s) = NilL) \<turnstile>\<^sub>L
             (arityDataL e) \<longmapsto> (arityNextL e a n pre)" by (rule builds_cong[OF move, where f=id])
       (auto simp: arityNextL_def Let_def arity_count_zeroL dest: nz)
 qed
next
 let ?E = "\<lambda>s. arityDomL S s \<and> listL e (arityRestL s) = NilL"
 have empty: "\<And>s. ?E s \<Longrightarrow> arityRestL s = []" by (rename_tac s, case_tac "arityRestL s") auto
 show "?E \<turnstile>\<^sub>L (arityDataL e) \<longmapsto> (arityNextL e a n pre)"
   apply (rule builds_cong[OF builds_fork[OF builds_nil arity_partsL(4)[where P="?E"]], where f=id])
   apply simp
   apply simp
   subgoal for s using empty[of s] by (simp add: arityNextL_def Let_def)
   done
qed

subsection \<open>One field at a time\<close>

text \<open>Only the unprocessed input, reversed prefix and output carry
  tokens. In a field, each pending argument needs at least one more
  input token. At the end of the input the reset value is fixed.\<close>

text \<open>Assign the charge used to account for progress through the fields.\<close>
abbreviation arityWtL where
 "arityWtL e xs ys zs \<equiv> \<parallel>listL e xs\<parallel> + \<parallel>listL e ys\<parallel> + \<parallel>listL e zs\<parallel>"

text \<open>Reserve enough space for the outstanding count and all retained symbols.\<close>
abbreviation arityBudgetL where "arityBudgetL c r n \<equiv> c * (3*r + 2*n + 4)"

text \<open>Compute the exact cost of the outstanding count as one bit plus two bits per
  position. Used in eval_arity_stepL.\<close>
lemma arity_count_costL: "\<parallel>arityCountL h\<parallel> = Suc (2*h)" by (induction h) simp_all

text \<open>Execute one update of the field traversal registers. Used in eval_arity_fieldL.\<close>
lemma eval_arity_stepL:
 assumes step: "\<And>s. arityDomL S s \<Longrightarrow>
    (c * \<parallel>arityDataL e s\<parallel>) \<turnstile>\<^sub>E p : (arityDataL e s) \<Down> (arityNextL e a n pre s)"
   and dom: "set xs \<subseteq> S" "xs \<noteq> [] \<Longrightarrow> 0 < h"
   and count: "h \<le> n + length xs"
   and cap: "arityWtL e xs ys zs \<le> r"
 shows "(arityBudgetL c r n) \<turnstile>\<^sub>E p : (arityDataL e (h,xs,ys,zs)) \<Down> (arityNextL e a n pre (h,xs,ys,zs))"
proof -
 have ok: "arityDomL S (h,xs,ys,zs)" using dom by (auto simp: arityDomL_def)
 have bound: "\<parallel>arityDataL e (h,xs,ys,zs)\<parallel> \<le> 3*r + 2*n + 4"
   using listL_length_bound[of xs e] count cap by (simp add: arityDataL_def arity_count_costL; arith)
 show ?thesis by (rule evalL_mono[OF step[OF ok] mult_le_mono2[OF bound]])
qed

text \<open>Iterate through one complete field and recover its boundary. Used in
  eval_arity_fieldsL.\<close>
lemma eval_arity_fieldL:
 assumes step: "\<And>s. arityDomL S s \<Longrightarrow>
    (c * \<parallel>arityDataL e s\<parallel>) \<turnstile>\<^sub>E p : (arityDataL e s) \<Down> (arityNextL e a n pre s)"
   and field: "fieldL a h f"
   and dom: "set (f@xs) \<subseteq> S"
   and cap: "arityWtL e (f@xs) ys zs \<le> r"
   and rest: "(arityBudgetL c r n) \<turnstile>\<^sub>E (LoopL p) :
       (arityDataL e (n, drop (length pre) xs, [], pre @ rev ys @ f @ zs)) \<Down> outcomeL"
 shows "(arityBudgetL c r n) \<turnstile>\<^sub>E (LoopL p) : (arityDataL e (h,f@xs,ys,zs)) \<Down> outcomeL"
 using field dom cap rest
proof (induction arbitrary: ys rule: fieldL.induct)
 case (last h x)
 let ?s = "(Suc h, [x]@xs, ys, zs)"
 have act: "(arityBudgetL c r n) \<turnstile>\<^sub>E p : (arityDataL e ?s) \<Down> (arityNextL e a n pre ?s)"
   by (rule eval_arity_stepL[OF step last.prems(1) _ _ last.prems(2)])
      (use last.hyps in auto)
 have first: "(arityBudgetL c r n) \<turnstile>\<^sub>E p : (arityDataL e ?s) \<Down>
      (moreL (arityDataL e (n, drop (length pre) xs, [], pre @ rev ys @ [x] @ zs)))"
   using act last.hyps by (simp add: arityNextL_def Let_def)
 show ?case by (rule evalL.again[OF first last.prems(3)])
next
 case (more h x f)
 let ?s = "(Suc h, (x#f)@xs, ys, zs)"
 have h: "h + a x \<le> length f" by (rule fieldL_bound[OF more.hyps])
 have nz: "h + a x \<noteq> 0" using fieldL_nonzero[OF more.hyps] by simp
 have act: "(arityBudgetL c r n) \<turnstile>\<^sub>E p : (arityDataL e ?s) \<Down> (arityNextL e a n pre ?s)"
   by (rule eval_arity_stepL[OF step more.prems(1) _ _ more.prems(2)])
      ((use h in \<open>simp; arith\<close>)+)
 have first: "(arityBudgetL c r n) \<turnstile>\<^sub>E p : (arityDataL e ?s) \<Down>
      (moreL (arityDataL e (h + a x, f@xs, x#ys, zs)))"
   using act nz by (auto simp: arityNextL_def Let_def split: if_splits)
 show ?case
   apply (rule evalL.again[OF first more.IH])
   subgoal using more.prems(1) by simp
   subgoal using more.prems(2) by (simp; arith)
   subgoal using more.prems(3) by simp
   done
qed

text \<open>Flatten the field representation for comparison with the original word.\<close>
abbreviation arityFlatL where "arityFlatL pre fs \<equiv> concat (map (\<lambda>f. pre @ f) fs)"

text \<open>Extend the traversal to all fields in the input. Used in
  builds_reverse_prefixed_fieldsL.\<close>
lemma eval_arity_fieldsL:
 assumes step: "\<And>s. arityDomL S s \<Longrightarrow>
    (c * \<parallel>arityDataL e s\<parallel>) \<turnstile>\<^sub>E p : (arityDataL e s) \<Down> (arityNextL e a n pre s)"
   and dom: "set (arityFlatL pre fs) \<subseteq> S"
   and well: "\<forall>f\<in>set fs. fieldL a n f"
   and cap: "arityWtL e (arityFlatL pre fs) [] zs \<le> r"
 shows "(arityBudgetL c r n) \<turnstile>\<^sub>E (LoopL p) :
    (arityDataL e (n, drop (length pre) (arityFlatL pre fs), [], zs)) \<Down>
    (listL e (arityFlatL pre (rev fs) @ zs))"
 using dom well cap
proof (induction fs arbitrary: zs)
 case Nil
 have act: "(arityBudgetL c r n) \<turnstile>\<^sub>E p : (arityDataL e (n,[],[],zs)) \<Down>
                                          (arityNextL e a n pre (n,[],[],zs))"
   by (rule eval_arity_stepL[OF step]) (use Nil.prems(3) in simp_all)
 show ?case using act by (simp add: arityNextL_def evalL.stop)
next
 case (Cons f fs)
 let ?xs = "arityFlatL pre fs"
 let ?out = "pre @ f @ zs"
 have valid: "set (f @ ?xs) \<subseteq> S" "set ?xs \<subseteq> S" using Cons.prems(1) by auto
 have well: "fieldL a n f" "\<forall>g\<in>set fs. fieldL a n g" using Cons.prems(2) by auto
 have cap: "arityWtL e (pre @ f @ ?xs) [] zs \<le> r"
   using Cons.prems(3) by simp
 have room: "arityWtL e (f @ ?xs) [] zs \<le> r"
   using cap listL_append_cost[of e pre "f @ ?xs"] bitsL_positive[of "listL e pre"] by arith
 have left: "arityWtL e ?xs [] ?out \<le> r"
   using cap listL_append_cost[of e pre "f @ ?xs"] listL_append_cost[of e f ?xs]
             listL_append_cost[of e pre "f @ zs"] listL_append_cost[of e f zs] by arith
 have cont: "(arityBudgetL c r n) \<turnstile>\<^sub>E (LoopL p) :
     (arityDataL e (n, drop (length pre) ?xs, [], pre @ rev [] @ f @ zs)) \<Down>
     (listL e (arityFlatL pre (rev fs) @ ?out))"
   using Cons.IH[OF valid(2) well(2) left] by simp
 show ?case using eval_arity_fieldL[OF step well(1) valid(1) room cont] by simp
qed

text \<open>Each field can have a constant prefix outside the arity code.
  The program discards that many tokens on entry to a field and
  emits the fixed prefix on exit. The field boundaries themselves
  remain implicit in the input.\<close>

text \<open>Reverse framed fields with a designated prefix while preserving each interior. Used
  in builds_rev_refsL.\<close>
theorem builds_reverse_prefixed_fieldsL:
 assumes syms: "finite S" and dec: "inj_on e S"
 shows "(\<lambda>fs. set (arityFlatL pre fs) \<subseteq> S \<and> (\<forall>f\<in>set fs. fieldL a n f)) \<turnstile>\<^sub>L
               (\<lambda>fs. listL e (arityFlatL pre fs)) \<longmapsto>
               (\<lambda>fs. listL e (arityFlatL pre (rev fs)))"
proof -
 let ?P = "\<lambda>fs. set (arityFlatL pre fs) \<subseteq> S \<and> (\<forall>f\<in>set fs. fieldL a n f)"
 let ?A = "\<lambda>fs. listL e (arityFlatL pre fs)"
 let ?init = "\<lambda>fs. arityDataL e (n, drop (length pre) (arityFlatL pre fs), [], [])"
 obtain p c where step: "\<And>s. arityDomL S s \<Longrightarrow>
    (c * \<parallel>arityDataL e s\<parallel>) \<turnstile>\<^sub>E p : (arityDataL e s) \<Down> (arityNextL e a n pre s)"
   using builds_arity_nextL[OF syms dec, where a=a and n=n and pre=pre] by (elim buildsE) blast
 have initial: "?P \<turnstile>\<^sub>L ?A \<longmapsto> ?init"
   by (rule builds_arity_dataL[OF builds_const builds_arity_dropL[OF builds_id] builds_const builds_const])
 obtain q b where start: "\<And>fs. ?P fs \<Longrightarrow> (b * \<parallel>?A fs\<parallel>) \<turnstile>\<^sub>E q : (?A fs) \<Down> (?init fs)"
   using initial by (elim buildsE) blast
 let ?C = "13 + 2*n"
 show ?thesis
 proof (rule buildsI[where p="ThenL q (LoopL p)" and c="b+c*?C"])
  fix fs assume dom: "?P fs"
  let ?m = "\<parallel>?A fs\<parallel>"
  have valid: "set (arityFlatL pre fs) \<subseteq> S" "\<forall>f\<in>set fs. fieldL a n f" using dom by auto
  have cap: "arityWtL e (arityFlatL pre fs) [] [] \<le> ?m+2" by simp
  have loop: "(arityBudgetL c (?m+2) n) \<turnstile>\<^sub>E (LoopL p) : (?init fs) \<Down> (?A (rev fs))"
    using eval_arity_fieldsL[OF step valid cap] by simp
  have pos: "1 \<le> ?m" using bitsL_positive[of "?A fs"] by arith
  have big: "2*n*1 \<le> 2*n*?m" by (rule mult_le_mono2[OF pos])
  have bound: "3*(?m+2) + 2*n + 4 \<le> ?C * ?m"
    using big pos by (simp add: distrib_right; arith)
  show "((b+c*?C) * ?m) \<turnstile>\<^sub>E (ThenL q (LoopL p)) : (?A fs) \<Down> (?A (rev fs))"
    apply (rule evalL.seq[OF evalL_mono[OF start[OF dom]] evalL_mono[OF loop]])
    subgoal by (simp add: distrib_right)
    subgoal by (rule order_trans[OF mult_le_mono2[OF bound]]) (simp add: distrib_right mult.assoc)
    done
 qed
qed

text \<open>Specialize reversal to a sequence of complete arity-delimited fields. Used in
  builds_pack_revL.\<close>
theorem builds_reverse_fieldsL:
 assumes "finite S" "inj_on e S" "length pre \<le> 1"
 shows "(\<lambda>fs. set (concat (map (\<lambda>f. pre @ f) fs)) \<subseteq> S \<and> (\<forall>f\<in>set fs. fieldL a n f)) \<turnstile>\<^sub>L
               (\<lambda>fs. listL e (concat (map (\<lambda>f. pre @ f) fs))) \<longmapsto>
               (\<lambda>fs. listL e (concat (map (\<lambda>f. pre @ f) (rev fs))))"
 by (rule builds_reverse_prefixed_fieldsL[OF assms(1,2)])

end
