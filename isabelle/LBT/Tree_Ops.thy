theory Tree_Ops
imports Tree_Bits
begin

section \<open>Stack programs for moving a prefix tree\<close>

text \<open>W holds the input and X and Y collect bits in reverse order. Z
counts pending child positions in unary. Each pair replaces one pending
position by two, each leaf consumes one position.\<close>

fun stacksL :: "bool list \<Rightarrow> bool list \<Rightarrow> bool list \<Rightarrow> bool list \<Rightarrow> mem" where
 "stacksL w x y z W = w"
| "stacksL w x y z X = x"
| "stacksL w x y z Y = y"
| "stacksL w x y z Z = z"

lemma bank_stacksL: "bank w = stacksL w [] [] []"
 by (rule ext, rename_tac r, case_tac r) (simp_all add: bank_def)

lemma fits_stacksL [simp]:
 "fitsS k (stacksL w x y z) \<longleftrightarrow>
     length w \<le> k \<and> length x \<le> k \<and> length y \<le> k \<and> length z \<le> k"
 unfolding fitsS_def
 apply (rule iffI)
 subgoal by (metis stacksL.simps)
 subgoal by (rule allI, rename_tac r, case_tac r) simp_all
 done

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

lemma actionL:
 "actS a m = n \<Longrightarrow> bitsS a = [] \<Longrightarrow> fitsS k m \<Longrightarrow> fitsS k n \<Longrightarrow> execS k (DoS a) m [] n"
 by (metis execS.act)

lemma chainL:
 "execS k p m [] n \<Longrightarrow> execS k q n [] l \<Longrightarrow> execS k (SeqS p q) m [] l"
 using execS.seq[where u="[]" and v="[]"] by simp

lemma loopL:
 "g (topsS m) \<Longrightarrow> execS k p m [] n \<Longrightarrow> execS k (WhileS g p) n [] l \<Longrightarrow>
  execS k (WhileS g p) m [] l"
 using execS.loop[where u="[]" and v="[]"] by simp

definition placeL where
 "placeL d r b = (if d then DoS (PushS r b) else SkipS)"

definition moveBitL where
 "moveBitL dx dy b =
   SeqS (placeL dx X b)
    (SeqS (placeL dy Y b)
     (SeqS (DoS (PopS W))
           (if b then DoS (PushS Z False) else DoS (PopS Z))))"

definition moveLoopL where
 "moveLoopL dx dy =
  WhileS (\<lambda>ts. ts Z \<noteq> None)
   (IfS (\<lambda>ts. ts W = Some True) (moveBitL dx dy True) (moveBitL dx dy False))"

definition moveTreeL where
 "moveTreeL dx dy = SeqS (DoS (PushS Z False)) (moveLoopL dx dy)"

definition collectL :: "bool \<Rightarrow> bool list \<Rightarrow> bool list \<Rightarrow> bool list" where
 "collectL d ws x = (if d then rev ws @ x else x)"

lemma collectL_length: "length (collectL d ws x) \<le> length ws + length x"
 by (simp add: collectL_def)

lemma placeX:
 "length w \<le> k \<Longrightarrow> Suc (length x) \<le> k \<Longrightarrow> length y \<le> k \<Longrightarrow> length z \<le> k \<Longrightarrow>
  execS k (placeL d X b) (stacksL w x y z) [] (stacksL w (collectL d [b] x) y z)"
 by (cases d, simp_all add: placeL_def collectL_def)
    (auto intro!: actionL[OF stack_actionsL(2)] execS.skip)

lemma placeY:
 "length w \<le> k \<Longrightarrow> length x \<le> k \<Longrightarrow> Suc (length y) \<le> k \<Longrightarrow> length z \<le> k \<Longrightarrow>
  execS k (placeL d Y b) (stacksL w x y z) [] (stacksL w x (collectL d [b] y) z)"
 by (cases d, simp_all add: placeL_def collectL_def)
    (auto intro!: actionL[OF stack_actionsL(3)] execS.skip)

lemma moveBitL_correct:
 assumes "Suc (length w) \<le> k" "Suc (length x) \<le> k" "Suc (length y) \<le> k"
         "Suc (length z) \<le> k" "b \<Longrightarrow> Suc (Suc (length z)) \<le> k"
 shows "execS k (moveBitL dx dy b)
  (stacksL (b#w) x y (False#z)) []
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

lemma moveLoopL_step:
 assumes "Suc (length w) \<le> k" "Suc (length x) \<le> k" "Suc (length y) \<le> k"
         "Suc (length z) \<le> k" "b \<Longrightarrow> Suc (Suc (length z)) \<le> k"
         "execS k (moveLoopL dx dy)
          (stacksL w (collectL dx [b] x) (collectL dy [b] y) (if b then False#False#z else z)) [] m"
 shows "execS k (moveLoopL dx dy) (stacksL (b#w) x y (False#z)) [] m"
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

lemma moveLoopL_tree:
 "costL a + length w \<le> k \<Longrightarrow> costL a + length x \<le> k \<Longrightarrow> costL a + length y \<le> k \<Longrightarrow>
  costL a + length z \<le> k \<Longrightarrow>
  execS k (moveLoopL dx dy)
   (stacksL w (collectL dx (bitsL a) x) (collectL dy (bitsL a) y) z) [] m \<Longrightarrow>
  execS k (moveLoopL dx dy) (stacksL (bitsL a @ w) x y (False#z)) [] m"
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
 have right: "execS k (moveLoopL dx dy) (stacksL (bitsL b @ w) ?xs ?ys (False#z)) [] m"
   apply (rule PairL.IH(2))
   subgoal using sizes by arith
   subgoal using sizes X collectL_length[of dx "bitsL a" ?x] by arith
   subgoal using sizes Y collectL_length[of dy "bitsL a" ?y] by arith
   subgoal using sizes by arith
   using PairL.prems(5) by (cases dx; cases dy; simp add: collectL_def)
 have left: "execS k (moveLoopL dx dy)
    (stacksL (bitsL a @ bitsL b @ w) ?x ?y (False#False#z)) [] m"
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

lemma moveTreeL_correct:
 assumes "costL a + length w \<le> k" "costL a + length x \<le> k" "costL a + length y \<le> k"
 shows "execS k (moveTreeL dx dy) (stacksL (bitsL a @ w) x y []) []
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

definition restoreL where
 "restoreL r = WhileS (\<lambda>ts. ts r \<noteq> None)
    (SeqS (IfS (\<lambda>ts. ts r = Some True) (DoS (PushS W True)) (DoS (PushS W False)))
          (DoS (PopS r)))"

lemma readL:
 assumes "peekS (stacksL w x y z r) = Some b"
   and "Suc (length w) \<le> k" "length x \<le> k" "length y \<le> k" "length z \<le> k"
 shows "execS k (IfS (\<lambda>ts. ts r = Some True) (DoS (PushS W True)) (DoS (PushS W False)))
          (stacksL w x y z) [] (stacksL (b#w) x y z)"
proof -
 have push: "execS k (DoS (PushS W b)) (stacksL w x y z) [] (stacksL (b#w) x y z)"
   by (rule actionL[OF stack_actionsL(1)], insert assms, auto)
 show ?thesis
   apply (cases b)
   subgoal by (rule execS.yes, insert assms push, simp_all add: topsS_def)
   subgoal by (rule execS.no, insert assms push, simp_all add: topsS_def)
   done
qed

lemma restoreX:
 "length x + length w \<le> k \<Longrightarrow> length y \<le> k \<Longrightarrow>
  execS k (restoreL X) (stacksL w x y []) [] (stacksL (rev x @ w) [] y [])"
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

lemma restoreY:
 "length y + length w \<le> k \<Longrightarrow> length x \<le> k \<Longrightarrow>
  execS k (restoreL Y) (stacksL w x y []) [] (stacksL (rev y @ w) x [] [])"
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

lemma restoreXY:
 assumes "length x + length y + length w \<le> k"
 shows "execS k (SeqS (restoreL X) (restoreL Y)) (stacksL w (rev x) (rev y) []) []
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

definition eraseL where
 "eraseL = moveTreeL False False"
definition dupL where
 "dupL = SeqS (moveTreeL True True) (SeqS (restoreL X) (restoreL Y))"
definition swapL where
 "swapL = SeqS (moveTreeL True False)
    (SeqS (moveTreeL False True) (SeqS (restoreL X) (restoreL Y)))"

theorem eraseL_correct:
 "costL a + length w \<le> k \<Longrightarrow> actsL k eraseL (bitsL a @ w) w"
 unfolding eraseL_def bank_stacksL
 by (rule moveTreeL_correct[where dx=False and dy=False, unfolded collectL_def, simplified]; simp; arith)

theorem dupL_correct:
 assumes "2 * costL a + length w \<le> k"
 shows "actsL k dupL (bitsL a @ w) (bitsL a @ bitsL a @ w)"
 unfolding dupL_def bank_stacksL
 apply (rule chainL, rule moveTreeL_correct[where dx=True and dy=True, unfolded collectL_def, simplified])
 subgoal using assms by arith
 subgoal using assms by (simp; arith)
 subgoal using assms by (simp; arith)
 apply simp
 apply (rule restoreXY)
 using assms by arith

theorem swapL_correct:
 assumes "costL a + costL b + length w \<le> k"
 shows "actsL k swapL (bitsL a @ bitsL b @ w) (bitsL b @ bitsL a @ w)"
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

end
