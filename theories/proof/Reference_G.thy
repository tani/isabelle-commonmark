theory Reference_G
 imports Wire LBATG_Productions.Shared_G
begin

section \<open>Search the ordered definition tape\<close>

definition natCompareG where
 "natCompareG = LoopL (compareStepG (literalG (wire True)))"

lemma natCompareG_eval:
 fixes x y :: nat
 assumes fit: "\<parallel>PairL (wire x) (wire y)\<parallel> + 6 \<le> k"
 shows "k \<turnstile>\<^sub>E natCompareG : (PairL (wire x) (wire y)) \<Down> (wire (x=y))"
proof -
 have test: "\<And>a b::unit. \<parallel>PairL NilL NilL\<parallel> + 6 \<le> k \<Longrightarrow>
     k \<turnstile>\<^sub>E (literalG (wire True)) : (PairL NilL NilL) \<Down> (wire (a=b))"
   by (simp, intro evalL.fork evalL.unit, simp_all)
 have eq: "(replicate x () = replicate y ()) = (x=y)"
   by (metis length_replicate)
 show ?thesis unfolding natCompareG_def wire_nat_def
   by (subst eq[symmetric], rule compareListG[OF _ fit[unfolded wire_nat_def]], rule test)
qed

definition keyCompareG where
 "keyCompareG = LoopL (compareStepG natCompareG)"

lemma keyCompareG_eval:
 fixes x y :: glyphs
 assumes fit: "\<parallel>PairL (wire x) (wire y)\<parallel> + 6 \<le> k"
 shows "k \<turnstile>\<^sub>E keyCompareG : (PairL (wire x) (wire y)) \<Down> (wire (x=y))"
 unfolding keyCompareG_def wire_list_def
 by (rule compareListG[OF natCompareG_eval fit[unfolded wire_list_def]])

definition addressExprG where
 "addressExprG = LoopL (lookupStepG keyCompareG (wire (([],[])::target)))"

lemma addressExprG_eval:
 "(7 * \<parallel>wire (key,ds)\<parallel>) \<turnstile>\<^sub>E addressExprG :
    (wire (key,ds)) \<Down> (wire (addressOf ds (Indirect key)))"
proof -
 let ?k = "7 * \<parallel>wire (key,ds)\<parallel>"
 have pos: "0 < \<parallel>wire (key,ds)\<parallel>" by (rule bitsL_positive)
 have cap: "\<parallel>wire (key,ds)\<parallel> + 6 \<le> ?k" using pos by arith
 have empty: "\<parallel>doneL (wire (([],[])::target))\<parallel> \<le> ?k"
   using pos by (simp only: wire_eqs bitsL.simps length_append list.size; arith)
 have code: "wire (key,ds) = PairL (wire key)
       (listL (\<lambda>(a,b). PairL (wire a) (wire b)) ds)"
   by (induction ds) (auto split: prod.splits)
 show ?thesis unfolding addressExprG_def addressOf.simps code
    by (rule lookupStepG_correct[OF keyCompareG_eval cap[unfolded code] empty[unfolded code]])
qed

definition referenceGrammarG where
 "referenceGrammarG = PassG addressExprG 7 DrainG"

theorem referenceGrammarG_correct:
 "derivesG referenceGrammarG (wire (key,ds)) (bitsL (wire (addressOf ds (Indirect key))))"
 unfolding referenceGrammarG_def by (rule derivesG.pass[OF addressExprG_eval derivesG.drain])

lemma addressExprG_closed:
 "wire \<turnstile>\<^sub>C (\<lambda>(key,ds). addressOf ds (Indirect key))"
 by (rule buildsI[where p=addressExprG and c=7], rename_tac s, case_tac s)
    (simp only: case_prod_conv addressExprG_eval)

export_code referenceGrammarG checking SML

end
