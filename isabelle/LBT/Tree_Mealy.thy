theory Tree_Mealy
imports Tree_Lists Tree_Finite
begin

section \<open>Finite-state transducers with final output\<close>

fun mealyL :: "('q \<Rightarrow> 'a \<Rightarrow> 'q \<times> 'b list) \<Rightarrow> ('q \<Rightarrow> 'b list) \<Rightarrow> 'q \<Rightarrow> 'a list \<Rightarrow> 'b list" where
 "mealyL d h q [] = h q"
| "mealyL d h q (x#xs) = snd (d q x) @ mealyL d h (fst (d q x)) xs"

text \<open>The code of a state can be chosen by induction over the finite
state set. The encoding of the output symbols need not be injective.\<close>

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

definition mealyData where
 "mealyData u e g s =
    PairL (u (fst s)) (PairL (listL e (fst (snd s))) (listL g (snd (snd s))))"

definition mealyNext where
 "mealyNext u e g d h s =
  (let q = fst s; xs = fst (snd s); ys = snd (snd s) in
    if xs=[] then doneL (listL g (ys @ h q))
    else moreL (mealyData u e g (fst (d q (hd xs)), tl xs, ys @ snd (d q (hd xs)))))"

lemma mealy_parts:
 "builds P (mealyData u e g) (\<lambda>s. u (fst s))"
 "builds P (mealyData u e g) (\<lambda>s. listL e (fst (snd s)))"
 "builds P (mealyData u e g) (\<lambda>s. listL g (snd (snd s)))"
 unfolding mealyData_def
 by (rule builds_left[OF builds_id],
     rule builds_left[OF builds_right[OF builds_id]],
     rule builds_right[OF builds_right[OF builds_id]])

lemma mealy_output:
 "builds P (mealyData u e g) (\<lambda>s. listL g (snd (snd s) @ w))"
 by (rule builds_append[OF mealy_parts(3) builds_const])

lemma mealy_cons:
 assumes nz: "\<And>s. P s \<Longrightarrow> fst (snd s) \<noteq> []"
 shows "builds P (mealyData u e g)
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

lemma mealy_emit:
 assumes nz: "\<And>s. P s \<Longrightarrow> fst (snd s) \<noteq> []"
     and state: "\<And>s. P s \<Longrightarrow> fst s=q"
     and sym: "\<And>s. P s \<Longrightarrow> hd (fst (snd s))=x"
 shows "builds P (mealyData u e g) (mealyNext u e g d h)"
proof -
 have raw: "builds P (mealyData u e g)
     (\<lambda>s. moreL (PairL (u (fst (d q x)))
       (PairL (listL e (tl (fst (snd s)))) (listL g (snd (snd s) @ snd (d q x))))))"
   by (rule builds_fork[OF builds_const builds_fork[OF builds_const
       builds_fork[OF builds_right[OF mealy_cons[OF nz]] mealy_output]]])
 show ?thesis by (rule builds_cong[OF raw, where f=id])
   (simp_all add: mealyNext_def Let_def mealyData_def state nz sym)
qed

lemma builds_mealy_step:
 assumes syms: "finite S" and dec: "inj_on e S"
     and states: "finite (UNIV::'q set)" and code: "inj (u::'q \<Rightarrow> datumL)"
 shows "builds (\<lambda>s. set (fst (snd s)) \<subseteq> S) (mealyData u e g) (mealyNext u e g d h)"
proof (rule builds_cases[OF mealy_parts(1) states code])
 show "\<And>s. set (fst (snd s)) \<subseteq> S \<Longrightarrow> fst s\<in>UNIV" by simp
 fix q :: 'q assume "q\<in>UNIV"
 let ?P = "\<lambda>s. set (fst (snd s)) \<subseteq> S \<and> fst s=q"
 show "builds ?P (mealyData u e g) (mealyNext u e g d h)"
 proof (rule builds_test[OF mealy_parts(2)])
  let ?C = "\<lambda>s. ?P s \<and> listL e (fst (snd s)) \<noteq> NilL"
  have nz: "\<And>s. ?C s \<Longrightarrow> fst (snd s) \<noteq> []" by auto
  show "builds ?C (mealyData u e g) (mealyNext u e g d h)"
  proof (rule builds_cases[OF builds_left[OF mealy_cons[OF nz]] syms dec])
   fix s assume p: "?C s"
   show "hd (fst (snd s)) \<in> S" using hd_in_set[OF nz[OF p]] p by blast
  next
   fix x assume "x\<in>S"
   show "builds (\<lambda>s. ?C s \<and> hd (fst (snd s))=x)
          (mealyData u e g) (mealyNext u e g d h)"
    by (rule mealy_emit[where q=q and x=x]) (auto intro: nz)
  qed
 next
  let ?E = "\<lambda>s. ?P s \<and> listL e (fst (snd s)) = NilL"
  have empty: "\<And>s. ?E s \<Longrightarrow> fst (snd s) = []"
    by (rename_tac s, case_tac "fst (snd s)") auto
  have raw: "builds ?E (mealyData u e g) (\<lambda>s. doneL (listL g (snd (snd s) @ h q)))"
    by (rule builds_fork[OF builds_nil mealy_output])
  show "builds ?E (mealyData u e g) (mealyNext u e g d h)"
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

lemma eval_mealy:
 assumes step: "\<And>s. set (fst (snd s)) \<subseteq> S \<Longrightarrow>
    evalL (c * costL (mealyData u e g s)) p (mealyData u e g s) (mealyNext u e g d h s)"
     and st: "\<And>q. costL (u q) \<le> U"
     and out: "\<And>q x. x \<in> S \<Longrightarrow> costL (listL g (snd (d q x))) \<le> D"
     and dom: "set xs \<subseteq> S"
     and cap: "2 + U + costL (listL e xs) + costL (listL g ys) + D * length xs \<le> r"
 shows "evalL (c*r) (LoopL p) (mealyData u e g (q,xs,ys))
              (listL g (ys @ mealyL d h q xs))"
proof -
 have run: "\<And>q xs ys. set xs \<subseteq> S \<Longrightarrow>
    2 + U + costL (listL e xs) + costL (listL g ys) + D * length xs \<le> r \<Longrightarrow>
    evalL (c*r) p (mealyData u e g (q,xs,ys)) (mealyNext u e g d h (q,xs,ys))"
 proof -
  fix q xs ys
  assume dom': "set xs \<subseteq> S"
     and cap': "2 + U + costL (listL e xs) + costL (listL g ys) + D * length xs \<le> r"
  have bound: "costL (mealyData u e g (q,xs,ys)) \<le> r"
    using cap' st[of q] by (simp add: mealyData_def; arith)
  show "evalL (c*r) p (mealyData u e g (q,xs,ys)) (mealyNext u e g d h (q,xs,ys))"
    by (rule evalL_mono[OF step mult_le_mono2[OF bound]]) (simp add: dom')
 qed
 show ?thesis using dom cap
 proof (induction xs arbitrary: q ys)
  case Nil
  have last: "evalL (c*r) p (mealyData u e g (q,[],ys)) (doneL (listL g (ys @ h q)))"
    using run[OF Nil.prems, where q=q] by (simp add: mealyNext_def)
  show ?case using evalL.stop[OF last] by simp
 next
  case (Cons x xs)
  let ?q = "fst (d q x)"
  let ?w = "snd (d q x)"
  have first: "evalL (c*r) p (mealyData u e g (q,x#xs,ys))
                  (moreL (mealyData u e g (?q,xs,ys @ ?w)))"
    using run[OF Cons.prems, where q=q] by (simp add: mealyNext_def)
  have valid: "x\<in>S" "set xs \<subseteq> S" using Cons.prems(1) by auto
  have left: "2 + U + costL (listL e xs) + costL (listL g (ys @ ?w)) + D * length xs \<le> r"
    using listL_append_cost[of g ys ?w] out[OF valid(1), where q=q] Cons.prems(2)
    by (simp; arith)
  show ?case using evalL.again[OF first Cons.IH[OF valid(2) left, where q="?q"]] by simp
 qed
qed

theorem builds_mealy:
 fixes q :: 'q and d :: "'q \<Rightarrow> 'a \<Rightarrow> 'q \<times> 'b list"
 assumes syms: "finite S" and dec: "inj_on e S" and states: "finite (UNIV::'q set)"
 shows "builds (\<lambda>xs. set xs \<subseteq> S) (listL e) (\<lambda>xs. listL g (mealyL d h q xs))"
proof -
 obtain u :: "'q \<Rightarrow> datumL" where code: "inj u" using mealy_code[OF states] by blast
 let ?U = "Max ((\<lambda>r. costL (u r)) ` UNIV)"
 let ?w = "\<lambda>z. costL (listL g (snd (d (fst z) (snd z))))"
 let ?D = "Max (?w ` (UNIV \<times> S))"
 have st: "\<And>r. costL (u r) \<le> ?U"
   by (rule Max_ge[OF finite_imageI[OF states]]) (rule imageI, simp)
 have out: "\<And>r x. x\<in>S \<Longrightarrow> costL (listL g (snd (d r x))) \<le> ?D"
 proof -
  fix r :: 'q and x assume "x\<in>S"
  then have "?w (r,x) \<in> ?w ` (UNIV \<times> S)" by (rule_tac imageI) simp
  then have "?w (r,x) \<le> ?D"
    by (rule Max_ge[OF finite_imageI[OF finite_cartesian_product[OF states syms]]])
  then show "costL (listL g (snd (d r x))) \<le> ?D" by simp
 qed
 obtain p c where step: "\<And>s. set (fst (snd s)) \<subseteq> S \<Longrightarrow>
     evalL (c * costL (mealyData u e g s)) p (mealyData u e g s) (mealyNext u e g d h s)"
   using builds_mealy_step[OF syms dec states code, where d=d and g=g and h=h] by (elim buildsE) blast
 have start: "builds (\<lambda>xs. set xs \<subseteq> S) (listL e) (\<lambda>xs. mealyData u e g (q,xs,[]))"
   by (simp add: mealyData_def builds_fork builds_const builds_id)
 obtain a b where init: "\<And>xs. set xs \<subseteq> S \<Longrightarrow>
    evalL (b * costL (listL e xs)) a (listL e xs) (mealyData u e g (q,xs,[]))"
   using start by (elim buildsE) blast
 let ?C = "?U + ?D + 4"
 show ?thesis
 proof (rule buildsI[where p="ThenL a (LoopL p)" and c="b+c*?C"])
  fix xs assume dom: "set xs \<subseteq> S"
  let ?n = "costL (listL e xs)"
  have len: "Suc (length xs) \<le> ?n" by (rule listL_length_bound)
  have mul: "?D * length xs \<le> ?D * ?n" by (rule mult_le_mono2) (use len in arith)
  have one: "?U * 1 \<le> ?U * ?n" by (rule mult_le_mono2) (use len in arith)
  have cap: "2 + ?U + ?n + costL (listL g []) + ?D * length xs \<le> ?C * ?n"
    using len mul one by (simp add: distrib_right; arith)
  have loop: "evalL (c*(?C * ?n)) (LoopL p) (mealyData u e g (q,xs,[])) (listL g (mealyL d h q xs))"
    using eval_mealy[OF step st out dom cap, where q=q] by simp
  show "evalL ((b+c*?C) * ?n) (ThenL a (LoopL p)) (listL e xs) (listL g (mealyL d h q xs))"
    by (rule evalL.seq[OF evalL_mono[OF init[OF dom]] evalL_mono[OF loop]])
       (simp_all add: distrib_right mult.assoc)
 qed
qed

end
