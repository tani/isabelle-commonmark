theory Tree_Language
imports Tree_Bits
begin

section \<open>First-order programs with an explicit space judgement\<close>

datatype expL = IdL | UnitL | LeftL | RightL | ForkL expL expL | ThenL expL expL
              | TestL expL expL expL | LoopL expL

abbreviation moreL where "moreL x \<equiv> PairL (PairL NilL NilL) x"
abbreviation doneL where "doneL x \<equiv> PairL NilL x"

inductive evalL for k where
 id: "costL x \<le> k \<Longrightarrow> evalL k IdL x x"
| unit: "costL x \<le> k \<Longrightarrow> evalL k UnitL x NilL"
| left: "costL (PairL x y) \<le> k \<Longrightarrow> evalL k LeftL (PairL x y) x"
| right: "costL (PairL x y) \<le> k \<Longrightarrow> evalL k RightL (PairL x y) y"
| fork: "evalL k p x y \<Longrightarrow> evalL k q x z \<Longrightarrow> costL (PairL y z) \<le> k \<Longrightarrow>
         evalL k (ForkL p q) x (PairL y z)"
| seq: "evalL k p x y \<Longrightarrow> evalL k q y z \<Longrightarrow> evalL k (ThenL p q) x z"
| yes: "evalL k g x (PairL a b) \<Longrightarrow> evalL k p x y \<Longrightarrow> evalL k (TestL g p q) x y"
| no: "evalL k g x NilL \<Longrightarrow> evalL k q x y \<Longrightarrow> evalL k (TestL g p q) x y"
| stop: "evalL k p x (doneL y) \<Longrightarrow> evalL k (LoopL p) x y"
| again: "evalL k p x (moreL z) \<Longrightarrow> evalL k (LoopL p) z y \<Longrightarrow> evalL k (LoopL p) x y"

lemma evalL_cost: "evalL k p x y \<Longrightarrow> costL x \<le> k \<and> costL y \<le> k"
 by (induction rule: evalL.induct) (auto intro: order_trans[OF bitsL_positive[unfolded Suc_le_eq[symmetric]]] )

lemma evalL_mono: "evalL k p x y \<Longrightarrow> k \<le> l \<Longrightarrow> evalL l p x y"
 by (induction rule: evalL.induct) (auto intro: evalL.intros)

definition builds :: "('a \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> datumL) \<Rightarrow> ('a \<Rightarrow> datumL) \<Rightarrow> bool" where
 "builds P A B \<equiv> (\<exists>p c. \<forall>x. P x \<longrightarrow> evalL (c * costL (A x)) p (A x) (B x))"

primrec listL where
 "listL e [] = NilL"
| "listL e (x#xs) = PairL (e x) (listL e xs)"

end
