theory Tree_Red_Bound
imports Tree_Red
begin

section \<open>The encoded input pays for the initial reduction stack\<close>

lemma node_sequence_lowerL:
 assumes ih: "\<And>x. x \<in> set xs \<Longrightarrow> span_mass x \<le> length (enc_span x)"
 shows "nodes_mass xs \<le> length (node_sequence (map enc_span xs))"
 using ih
proof (induction xs)
 case Nil then show ?case by simp
next
 case (Cons x xs)
 have h: "span_mass x \<le> length (enc_span x)" by (rule Cons.prems) simp
 have r: "nodes_mass xs \<le> length (node_sequence (map enc_span xs))"
   by (rule Cons.IH, rule Cons.prems) simp
 show ?case using h r by (simp; arith)
qed

lemma span_mass_lowerL: "span_mass x \<le> length (enc_span x)"
proof (induction x)
 case (Emphasis b xs)
 show ?case using node_sequence_lowerL[where xs=xs, OF Emphasis.IH] by simp
next
 case (Link b d xs)
 have a: "Suc (address_mass d) \<le> length (address_cells b d)"
   by (cases d) (auto split: prod.splits)
 show ?case using node_sequence_lowerL[where xs=xs, OF Link.IH] a by (simp; arith)
qed simp_all

lemma enc_stack_lowerL: "stack_mass ps \<le> length (enc_stack ps)"
proof (induction ps)
 case Nil then show ?case by simp
next
 case (Cons p ps)
 show ?case
 proof (cases p)
  case (Node v)
  with Cons.IH span_mass_lowerL[of v] show ?thesis by (simp; arith)
 next
  case (Run d k)
  with Cons.IH show ?thesis by (simp; arith)
 qed
qed

theorem stack_mass_lowerL: "Suc (stack_mass ps) \<le> costL (tokensL t (enc_stack ps))"
 by (rule order_trans[OF _ listL_length_bound]) (simp add: enc_stack_lowerL)

section \<open>Uniform upper bounds on reduction configurations\<close>

text \<open>The factor for each token includes its list constructor. The
  delimiter field has a finite range even for runs outside the
  well-formed domain of the reduction machine.\<close>

definition tokenCostL where
 "tokenCostL t = Suc (Suc (symbol_widthL (span_alphabet (ref_chars t))))"

definition delimCostL where
 "delimCostL = Suc (symbol_widthL delimSetL)"

definition pieceCostL where
 "pieceCostL t = 8 + tokenCostL t * 6 + delimCostL"

lemma tokensL_bound: "costL (tokensL t xs) \<le> Suc (tokenCostL t * length xs)"
 unfolding tokenCostL_def
 by (rule listL_upper, rule symbol_widthL_total[OF finite_span_alphabet[OF finite_ref_chars]])

lemma delimL_bound: "costL (delimL d) \<le> delimCostL"
 unfolding delimCostL_def by (rule symbol_widthL_total[OF delimSet_finite])

lemma widthTree_cost: "costL (widthTree k) = Suc (2*k)"
 by (induction k) simp_all

lemma pieceL_bound: "Suc (costL (pieceL t p)) \<le> pieceCostL t * piece_mass p"
proof (cases p)
 case (Node v)
 have h: "tokenCostL t * length (enc_span v) \<le> tokenCostL t * (6 * span_mass v)"
   by (rule mult_le_mono2) (use length_enc_span[of v] in arith)
 have m: "0 < span_mass v" by (cases v) simp_all
 show ?thesis
   using h m tokensL_bound[of t "enc_span v"]
   by (simp add: Node pieceCostL_def distrib_right mult.assoc; arith)
next
 case (Run d k)
 show ?thesis using delimL_bound[of d]
   by (simp add: Run pieceCostL_def widthTree_cost distrib_right; arith)
qed

lemma stackL_bound: "costL (stackL t ps) \<le> Suc (pieceCostL t * stack_mass ps)"
proof (induction ps)
 case Nil then show ?case by simp
next
 case (Cons p ps)
 show ?case using Cons.IH pieceL_bound[of t p] by (simp add: distrib_left; arith)
qed

lemma bodyL_bound:
 "costL (bodyL t vs) \<le> Suc (tokenCostL t + tokenCostL t * 6 * nodes_mass vs)"
proof -
 have h: "tokenCostL t * length (enc_nodes vs) \<le> tokenCostL t * (6 * nodes_mass vs + 1)"
   by (rule mult_le_mono2[OF length_enc_nodes])
 show ?thesis using tokensL_bound[of t "enc_nodes vs"] h
   by (simp add: mult.assoc distrib_left; arith)
qed

theorem redData_bound:
 "\<exists>C. \<forall>r. costL (redDataL t r) \<le> C * Suc (reduction_mass r)"
proof -
 let ?C = "pieceCostL t + 24 + tokenCostL t + delimCostL"
 have body: "costL (bodyL t vs) \<le> Suc (tokenCostL t + pieceCostL t * nodes_mass vs)" for vs
   by (rule order_trans[OF bodyL_bound]) (simp add: pieceCostL_def distrib_right)
 show ?thesis
 proof (intro exI[of _ ?C] allI)
  fix r
  show "costL (redDataL t r) \<le> ?C * Suc (reduction_mass r)"
  proof (cases r)
   case (RScan ps todo)
   show ?thesis using stackL_bound[of t ps] stackL_bound[of t todo]
     by (simp add: RScan distrib_left distrib_right; arith)
  next
   case (RClose n b k ps todo)
   show ?thesis using stackL_bound[of t ps] stackL_bound[of t todo] delimL_bound[of b]
     by (simp add: RClose widthTree_cost distrib_left distrib_right; arith)
  next
   case (RFind n b k ps todo rs acc)
   show ?thesis using stackL_bound[of t ps] stackL_bound[of t todo] delimL_bound[of b]
       stackL_bound[of t rs] body[of acc]
     by (simp add: RFind widthTree_cost distrib_left distrib_right; arith)
  next
   case (RFinish ps acc)
   show ?thesis using stackL_bound[of t ps] body[of acc]
     by (simp add: RFinish widthTree_cost distrib_left distrib_right; arith)
  qed
 qed
qed
end
