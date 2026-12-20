theory Wire_Loop
imports Wire_Base
begin

section \<open>Tail recursion with a linear bound on live data\<close>

text \<open>Inl returns the final answer. Inr supplies the next state.
The decreasing measure witnesses termination. A separate upper bound
on the encoded size need only be nonincreasing at each transition.
Neither quantity has to be computed by the program.\<close>

lemma C_tail:
 fixes step :: "'u::coded \<Rightarrow> 'y::coded + 'u"
 assumes initial: "C A init"
     and body: "C wire step"
     and result: "\<And>u. (case step u of Inl y \<Rightarrow> y | Inr z \<Rightarrow> f z) = f u"
     and decrease: "\<And>u z. step u = Inr z \<Longrightarrow> m z < (m u::nat)"
     and size: "\<And>u. costL (wire u) \<le> V u"
     and space: "\<And>u z. step u = Inr z \<Longrightarrow> V z \<le> V u"
     and bound: "\<And>s. V (init s) \<le> K * costL (A s)"
 shows "C A (\<lambda>s. f (init s))"
proof -
 obtain p c where act: "\<And>u. evalL (c * costL (wire u)) p (wire u) (wire (step u))"
   using body unfolding builds_def by blast
 have loop: "evalL (c * V u) (LoopL p) (wire u) (wire (f u))" for u
 proof (induction u rule: measure_induct_rule[where f=m])
   case (less u)
   have first: "evalL (c * V u) p (wire u) (wire (step u))"
     by (rule evalL_mono[OF act mult_le_mono2[OF size]])
   show ?case
   proof (cases "step u")
     case (Inl y)
     show ?thesis using first result[of u] by (simp add: Inl evalL.stop)
   next
     case (Inr z)
     have rec: "evalL (c * V u) (LoopL p) (wire z) (wire (f z))"
       by (rule evalL_mono[OF less.IH[OF decrease[OF Inr]] mult_le_mono2[OF space[OF Inr]]])
     show ?thesis using first rec result[of u] by (auto simp: Inr intro: evalL.again)
   qed
 qed
 obtain q d where start: "\<And>s. evalL (d * costL (A s)) q (A s) (wire (init s))"
   using initial unfolding builds_def by blast
 show ?thesis
 proof (rule buildsI[where p="ThenL q (LoopL p)" and c="d + c*K"])
   fix s
   show "evalL ((d + c*K) * costL (A s)) (ThenL q (LoopL p)) (A s) (wire (f (init s)))"
     apply (rule evalL.seq[OF evalL_mono[OF start] evalL_mono[OF loop]])
     subgoal by (simp add: distrib_right)
     by (rule order_trans[OF mult_le_mono2[OF bound]]) (simp add: distrib_right mult.assoc)
 qed
qed

lemma C_tail_id:
 fixes step :: "'u::coded \<Rightarrow> 'y::coded + 'u"
 assumes "C wire step"
   "\<And>u. (case step u of Inl y \<Rightarrow> y | Inr z \<Rightarrow> f z) = f u"
   "\<And>u z. step u = Inr z \<Longrightarrow> m z < (m u::nat)"
   "\<And>u. costL (wire u) \<le> V u"
   "\<And>u z. step u = Inr z \<Longrightarrow> V z \<le> V u"
   "\<And>u. V u \<le> K * costL (wire u)"
 shows "C wire f"
 by (rule C_tail[OF C_id assms])

lemma C_tail_decreasing:
 fixes step :: "'u::coded \<Rightarrow> 'y::coded + 'u"
 assumes "C wire step"
   "\<And>u. (case step u of Inl y \<Rightarrow> y | Inr z \<Rightarrow> f z) = f u"
   "\<And>u z. step u = Inr z \<Longrightarrow> costL (wire z) < costL (wire u)"
 shows "C wire f"
 by (rule C_tail_id[where V="\<lambda>u. costL (wire u)" and K=1, OF assms])
    (simp_all add: less_imp_le[OF assms(3)])

text \<open>A scan that consumes at least one input element per iteration
can reserve a fixed number of extra cells per remaining element.\<close>

lemma C_tail_list:
 fixes step :: "('a::coded list \<times> 'b::coded) \<Rightarrow> 'y::coded + ('a list \<times> 'b)"
 assumes body: "C wire step"
   and result: "\<And>u. (case step u of Inl y \<Rightarrow> y | Inr z \<Rightarrow> f z) = f u"
   and decrease: "\<And>u z. step u = Inr z \<Longrightarrow> length (fst z) < length (fst u)"
   and extra: "\<And>u z. step u = Inr z \<Longrightarrow> costL (wire z) \<le> costL (wire u) + D"
 shows "C wire f"
proof (rule C_tail_id[where m="\<lambda>u. length (fst u)"
          and V="\<lambda>u. costL (wire u) + D * length (fst u)" and K="1+D",
          OF body result decrease])
 show "\<And>u. costL (wire u) \<le> costL (wire u) + D * length (fst u)" by simp
next
 fix u z assume h: "step u = Inr z"
 have d: "D * Suc (length (fst z)) \<le> D * length (fst u)"
   by (rule mult_le_mono2) (use decrease[OF h] in simp)
 show "costL (wire z) + D * length (fst z) \<le> costL (wire u) + D * length (fst u)"
   using d extra[OF h] by (simp; arith)
next
 fix u :: "'a list \<times> 'b"
 have d: "length (fst u) \<le> costL (wire u)"
   using listL_length_bound[of "fst u" wire]
   by (simp add: wire_prod_def wire_list_def; arith)
 show "costL (wire u) + D * length (fst u) \<le> (1+D) * costL (wire u)"
   using mult_le_mono2[OF d, of D] by (simp add: distrib_right)
qed

end
