theory Escaping_G
 imports Wire
begin

section \<open>HTML character expansion\<close>

definition replaceCharG where
 "replaceCharG (a::nat) (ys::glyphs) p =
    TestL (matchG (wire a)) (literalG (wire ys)) p"

lemma replaceCharG_eval:
 assumes fit: "\<parallel>wire (x::nat)\<parallel> + 3 \<le> k" "\<parallel>wire (ys::glyphs)\<parallel> \<le> k"
 and rest: "k \<turnstile>\<^sub>E p : (wire x) \<Down> (wire zs)"
 shows "k \<turnstile>\<^sub>E (replaceCharG a ys p) : (wire x) \<Down> (wire (if x=a then ys else zs))"
proof -
 have test: "k \<turnstile>\<^sub>E (matchG (wire a)) : (wire x) \<Down> (wire (x=a))"
   proof -
   have h: "k \<turnstile>\<^sub>E (matchG (wire a)) : (wire x) \<Down> (wire (wire x=wire a))"
     by (rule matchG_eval) ((use fit in arith)+)
   then show ?thesis by (simp only: inj_eq[OF inj_wire_nat])
 qed
 show ?thesis
 proof (cases "x=a")
   case True
   have ok: "k \<turnstile>\<^sub>E (matchG (wire a)) : (wire x) \<Down> (doneL NilL)"
     using test True by simp
   show ?thesis unfolding replaceCharG_def if_P[OF True]
     by (rule evalL.yes[OF ok literalG_eval[OF _ fit(2)]]) (use fit in arith)
 next
   case False
   have no: "k \<turnstile>\<^sub>E (matchG (wire a)) : (wire x) \<Down> NilL" using test False by simp
   show ?thesis unfolding replaceCharG_def if_not_P[OF False] by (rule evalL.no[OF no rest])
 qed
qed

definition escapeExprG where
 "escapeExprG =
    replaceCharG (glyph ''&'') (ascii ''&amp;'')
     (replaceCharG (glyph ''<'') (ascii ''&lt;'')
      (replaceCharG (glyph ''>'') (ascii ''&gt;'')
       (replaceCharG dquote (ascii ''&quot;'') (ForkL IdL UnitL))))"

definition escapeWidthG where
 "escapeWidthG = 4 + \<parallel>wire (ascii ''&amp;'')\<parallel> + \<parallel>wire (ascii ''&lt;'')\<parallel> +
       \<parallel>wire (ascii ''&gt;'')\<parallel> + \<parallel>wire (ascii ''&quot;'')\<parallel>"

lemma escapeExprG_eval:
 "(escapeWidthG * \<parallel>wire x\<parallel>) \<turnstile>\<^sub>E escapeExprG : (wire x) \<Down> (wire (escapeChar x))"
proof -
 let ?k = "escapeWidthG * \<parallel>wire x\<parallel>"
 have small: "escapeWidthG \<le> ?k"
   using mult_le_mono2[of 1 "\<parallel>wire x\<parallel>" escapeWidthG] bitsL_positive[of "wire x"] by (simp only: mult_1_right; arith)
 have four: "4 \<le> escapeWidthG" unfolding escapeWidthG_def by arith
 have fit: "\<parallel>wire x\<parallel> + 3 \<le> ?k"
   using mult_le_mono1[OF four, of "\<parallel>wire x\<parallel>"] bitsL_positive[of "wire x"] by arith
 have single: "?k \<turnstile>\<^sub>E (ForkL IdL UnitL) : (wire x) \<Down> (wire [x])"
   apply (simp only: wire_eqs)
   apply (rule evalL.fork[OF evalL.id evalL.unit])
   by ((use fit in \<open>simp only: bitsL.simps list.size length_append; linarith\<close>)+)
 show ?thesis unfolding escapeExprG_def escapeChar_def
   apply (rule replaceCharG_eval[OF fit _ replaceCharG_eval[OF fit _
     replaceCharG_eval[OF fit _ replaceCharG_eval[OF fit _ single]]]])
   by ((use small[unfolded escapeWidthG_def] in \<open>unfold escapeWidthG_def; linarith\<close>)+)
qed

definition escapeGrammarG where
 "escapeGrammarG = PassG (expandG escapeExprG) (expandWidthG escapeWidthG) DrainG"

theorem escapeHTML_eval:
 "(expandWidthG escapeWidthG * \<parallel>wire xs\<parallel>) \<turnstile>\<^sub>E (expandG escapeExprG) :
    (wire xs) \<Down> (wire (escapeHTML xs))"
 unfolding escapeHTML_def wire_list_def
 by (rule expandG_eval[where g=escapeChar]) (rule escapeExprG_eval[unfolded wire_list_def])

theorem escapeGrammarG_correct:
 "derivesG escapeGrammarG (wire xs) (bitsL (wire (escapeHTML xs)))"
 unfolding escapeGrammarG_def by (rule derivesG.pass[OF escapeHTML_eval derivesG.drain])

lemma escapeHTML_closed: "wire \<turnstile>\<^sub>C escapeHTML"
 by (rule buildsI[where p="expandG escapeExprG" and c="expandWidthG escapeWidthG"])
    (rule escapeHTML_eval)

export_code escapeGrammarG checking SML

end
