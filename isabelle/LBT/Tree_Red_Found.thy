theory Tree_Red_Found
imports Tree_Red Tree_Lists
begin

section \<open>Residual widths after a matching opener\<close>

lemma widthTree_eq [simp]: "(widthTree n = NilL) = (n=0)"
 by (cases n) simp_all

lemma builds_ifL:
 assumes g: "builds P A G"
 and eq: "\<And>s. P s \<Longrightarrow> (G s \<noteq> NilL) = b s"
 and y: "builds (\<lambda>s. P s \<and> b s) A B"
 and n: "builds (\<lambda>s. P s \<and> \<not> b s) A C"
 shows "builds P A (\<lambda>s. if b s then B s else C s)"
proof (rule builds_test[OF g])
 show "builds (\<lambda>s. P s \<and> G s \<noteq> NilL) A (\<lambda>s. if b s then B s else C s)"
   by (rule builds_change[OF builds_weaken[OF y]]) (use eq in auto)
next
 show "builds (\<lambda>s. P s \<and> G s = NilL) A (\<lambda>s. if b s then B s else C s)"
   by (rule builds_change[OF builds_weaken[OF n]]) (use eq in auto)
qed

lemma builds_predL:
 assumes h: "builds P A (\<lambda>s. widthTree (j s))"
 shows "builds P A (\<lambda>s. widthTree (j s - 1))"
proof (rule builds_test[OF h])
 let ?Q = "\<lambda>s. P s \<and> widthTree (j s) \<noteq> NilL"
 have r: "builds ?Q A (\<lambda>s. PairL NilL (widthTree (j s - 1)))"
 proof (rule builds_change[OF builds_weaken[OF h]])
  fix x assume "?Q x" then show "P x" by simp
 next
  fix x assume "?Q x" then show "widthTree (j x) = PairL NilL (widthTree (j x - 1))"
    by (cases "j x") simp_all
 qed
 show "builds ?Q A (\<lambda>s. widthTree (j s - 1))" by (rule builds_right[OF r])
next
 show "builds (\<lambda>s. P s \<and> widthTree (j s) = NilL) A (\<lambda>s. widthTree (j s - 1))"
   by (rule builds_change[OF builds_nil]) simp
qed

lemma builds_subL:
 assumes "builds P A (\<lambda>s. widthTree (j s))"
 shows "builds P A (\<lambda>s. widthTree (j s - w))"
proof (induction w)
 case 0 then show ?case using assms by simp
next
 case (Suc w) then show ?case using builds_predL[OF Suc.IH] by (simp add: diff_diff_left)
qed

lemma builds_foundL:
 assumes n: "builds P A (\<lambda>s. widthTree (n s))"
 and b: "builds P A (\<lambda>s. delimL (b s))"
 and k: "builds P A (\<lambda>s. widthTree (k s))"
 and todo: "builds P A (\<lambda>s. stackL t (todo s))"
 and a: "builds P A (\<lambda>s. delimL (a s))"
 and j: "builds P A (\<lambda>s. widthTree (j s))"
 and acc: "builds P A (\<lambda>s. bodyL t (acc s))"
 and rs: "builds P A (\<lambda>s. stackL t (rs s))"
 shows "builds P A (\<lambda>s. moreL (redDataL t (found_run (n s) (b s) (k s) (todo s) (a s) (j s) (acc s) (rs s))))"
proof -
 let ?tail = "\<lambda>w s. if j s > w then Run (a s) (j s - w) # rs s else rs s"
 let ?reduced = "\<lambda>d w s. Node (Emphasis d (acc s)) # ?tail w s"
 let ?r = "\<lambda>d w s. if k s > w then RClose (n s) (b s) (k s-w) (?reduced d w s) (todo s)
                       else RScan (?reduced d w s) (todo s)"
 have tail: "builds P A (\<lambda>s. stackL t (?tail w s))" for w
 proof -
  have cons: "builds P A (\<lambda>s. stackL t (Run (a s) (j s - w)#rs s))"
    unfolding listL.simps pieceL.simps
    by (rule builds_fork[OF builds_fork[OF builds_fork[OF builds_nil a] builds_subL[OF j]] rs])
  have h: "builds P A (\<lambda>s. if j s > w then stackL t (Run (a s) (j s-w)#rs s) else stackL t (rs s))"
   by (rule builds_ifL[OF builds_subL[OF j, where w=w] _ builds_weaken[OF cons] builds_weaken[OF rs]];
      auto; arith)
  show ?thesis by (rule builds_change[OF h]) simp
 qed
 have emph: "builds P A (\<lambda>s. pieceL t (Node (Emphasis d (acc s))))" for d
   unfolding pieceL.simps enc_span.simps
   by (rule builds_fork[OF builds_nil builds_append[OF acc[unfolded enc_nodes_def] builds_const]])
 have red: "builds P A (\<lambda>s. stackL t (?reduced d w s))" for d w
   unfolding listL.simps by (rule builds_fork[OF emph tail])
 have pass: "builds P A (\<lambda>s. moreL (redDataL t (?r d w s)))" for d w
 proof -
  have close: "builds P A (\<lambda>s. redDataL t (RClose (n s) (b s) (k s-w) (?reduced d w s) (todo s)))"
    unfolding redDataL.simps
    by (rule builds_fork[OF builds_const builds_fork[OF n builds_fork[OF b
      builds_fork[OF builds_subL[OF k] builds_fork[OF red todo]]]]])
  have scan: "builds P A (\<lambda>s. redDataL t (RScan (?reduced d w s) (todo s)))"
   unfolding redDataL.simps by (rule builds_fork[OF builds_const builds_fork[OF red todo]])
  have h: "builds P A (\<lambda>s. if k s > w then redDataL t (RClose (n s) (b s) (k s-w)
       (?reduced d w s) (todo s)) else redDataL t (RScan (?reduced d w s) (todo s)))"
    by (rule builds_ifL[OF builds_subL[OF k, where w=w] _ builds_weaken[OF close] builds_weaken[OF scan]];
       auto; arith)
  show ?thesis by (rule builds_change[OF builds_fork[OF builds_const[where a="PairL NilL NilL"] h]]) simp
 qed
 let ?strong = "\<lambda>s. j s \<ge> 2 \<and> k s \<ge> 2"
 have guard: "builds P A (\<lambda>s. if j s \<ge> 2 then widthTree (k s-1) else NilL)"
   by (rule builds_ifL[OF builds_predL[OF j] _ builds_weaken[OF builds_predL[OF k]] builds_nil];
      auto; arith)
 have choose: "builds P A (\<lambda>s. if ?strong s then moreL (redDataL t (?r True 2 s))
                            else moreL (redDataL t (?r False 1 s)))"
    by (rule builds_ifL[OF guard _ builds_weaken[OF pass] builds_weaken[OF pass]];
       auto split: if_splits; arith)
 show ?thesis
 proof (rule builds_change[OF choose])
  fix s assume "P s"
  show "(if ?strong s then moreL (redDataL t (?r True 2 s)) else moreL (redDataL t (?r False 1 s))) =
        moreL (redDataL t (found_run (n s) (b s) (k s) (todo s) (a s) (j s) (acc s) (rs s)))"
   unfolding found_run_def Let_def by (cases "j s >= 2"; cases "k s >= 2") (simp_all only: simp_thms if_True if_False)
 qed
qed
end
