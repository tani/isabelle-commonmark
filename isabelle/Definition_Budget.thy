theory Definition_Budget
imports Linear_Document
begin

section \<open>Reference extraction within a live paragraph\<close>

text \<open>The reference cursor stores the joined text in addition to the
paragraph's physical rows. Count both copies, the unconsumed source rows,
the unary line count and the ordered definition tape. The argument applies
to a paragraph restarted after a definition-only setext candidate as well
as to the first paragraph call.\<close>

definition defK :: "tables \<Rightarrow> nat" where
 "defK t = 3 + 5 * (refK t * (blocksK t + 10))"

lemma paragraph_line_count: "length acc \<le> text_mass acc"
 by (induction acc; simp; arith)

lemma definition_input_budget:
 assumes h: "block_run t (startBlock (normalize xs)) (InvokeB n fl e (Cursor s ds (x#rs)) ks)"
 shows "tape_mass ds + refK t * rows_mass (x#rs)
          \<le> refK t * (blocksK t + 10) * Suc (length xs)"
proof -
 let ?u = "InvokeB n fl e (Cursor s ds (x#rs)) ks"
 have s: "spaceB ?u \<le> (blocksK t + 10) * Suc (length xs)"
   by (rule order_trans[OF blocks_space(1)[OF h]]) (simp add: norm_length)
 have m: "tape_mass ds + rows_mass (x#rs) \<le> spaceB ?u"
   unfolding spaceB_def payloadB_def by (simp; arith)
 have l: "refK t * (tape_mass ds + rows_mass (x#rs))
           \<le> refK t * ((blocksK t + 10) * Suc (length xs))"
   by (rule mult_le_mono2[OF order_trans[OF m s]])
 show ?thesis unfolding mult.assoc
   by (rule order_trans[OF _ l]) (simp only: distrib_left; rule add_le_mono[OF refK_lower order_refl])
qed

lemma definition_paragraph_budget:
 assumes cap: "colmass (content l) \<le> colmass x"
   and p: "paragraph_at t path rs ds [dropWhile white (content l)] ys env acc"
 shows "tape_mass env + refK t * length (joinLines (rev acc))
         \<le> tape_mass ds + refK t * rows_mass (x#rs)"
proof -
 have len: "length (dropWhile white (content l)) \<le> colmass x"
   by (rule order_trans[OF length_dropWhile_le order_trans[OF length_colmass cap]])
 have up: "refK t * (text_mass [dropWhile white (content l)] + rows_mass rs) \<le> refK t * rows_mass (x#rs)"
   by (rule mult_le_mono2) (use len in simp)
 have j: "refK t * length (joinLines (rev acc)) \<le> refK t * (text_mass acc + rows_mass ys)"
   by (rule mult_le_mono2) (use join_mass[of "rev acc"] in simp)
 show ?thesis using j paragraph_work[OF p] up by arith
qed

lemma definition_charge:
 fixes n a y r m b u cap :: nat
 assumes "u \<le> 3 + n + 3 * b" "n \<le> a" "y \<le> r" "m+a+r \<le> cap" "b \<le> cap"
 shows "u+a+y \<le> 3+5*cap"
proof -
 have ac: "a+y \<le> cap" using assms(3,4) by arith
 have nc: "n \<le> cap" using assms(2) ac by arith
 have b3: "3*b \<le> 3*cap" by (rule mult_le_mono2[OF assms(5)])
 have uc: "u \<le> 3 + cap + 3*cap"
   by (rule order_trans[OF assms(1) add_le_mono[OF add_le_mono[OF order_refl nc] b3]])
 have both: "u+(a+y) \<le> 3+cap+3*cap+cap" by (rule add_le_mono[OF uc ac])
 show ?thesis using both by arith
qed

lemma defK_pad:
 "3 + 5 * (C * Suc n) \<le> (3 + 5*C) * Suc (n::nat)"
 by (subst distrib_right, subst mult.assoc, simp)

theorem definition_budget:
 assumes h: "block_run t (startBlock (normalize xs)) (InvokeB n fl e (Cursor s ds (x#rs)) ks)"
 and fs: "(case fl of None \<Rightarrow> view (stack_path ks) (Line 0 x) | Some q \<Rightarrow> (q,True)) = (l,pres)"
 and p: "paragraph_at t (stack_path ks) rs ds [dropWhile white (content l)] ys env acc"
 and d: "def_reaches t (DefScan (length acc) env (joinLines (rev acc))) r"
 shows "length (pack_defs r) + length (accumulator_word acc) + length (accumulator_word ys)
         \<le> defK t * Suc (length xs)"
   and "set (pack_defs r) \<subseteq> ref_alphabet t"
   and "set (accumulator_word acc) \<subseteq> ref_alphabet t"
   and "set (accumulator_word ys) \<subseteq> ref_alphabet t"
proof -
 let ?u = "InvokeB n fl e (Cursor s ds (x#rs)) ks"
 let ?N = "Suc (length xs)"
 let ?C = "refK t * (blocksK t + 10)"
 have v: "machine_valid t ?u"
   by (rule reachable_valid[OF rowsOf_valid[OF normalize_valid] h[unfolded startBlock_def initialB_def]])
 have first: "first_ok ?u"
   unfolding first_ok_def by (intro allI impI) (rule reachable_firstLine[OF h[unfolded startBlock_def]], assumption)
 have line: "valid_ref_word t (content l) \<and> colmass (content l) \<le> colmass x"
   by (rule active_line_valid[OF HOL.refl v first fs])
 have src: "rows_valid t rs" and tape: "tape_valid t ds"
   using v by (simp_all add: machine_valid_def)
 have seed: "rows_valid t [dropWhile white (content l)]"
   using leaf_drop_chars[OF conjunct1[OF line]] by simp
 have valid: "rows_valid t ys" "tape_valid t env" "rows_valid t acc"
   using paragraph_at_chars[OF p src tape seed] by blast+
 have j: "valid_ref_word t (joinLines (rev acc))"
   by (rule join_valid) (simp add: valid)
 note sub = definitions_prefix[OF j valid(2) d]
 show "set (pack_defs r) \<subseteq> ref_alphabet t" by (rule conjunct1[OF sub])
 show "set (accumulator_word acc) \<subseteq> ref_alphabet t" by (rule accumulator_word_chars[OF valid(3)])
 show "set (accumulator_word ys) \<subseteq> ref_alphabet t" by (rule accumulator_word_chars[OF valid(1)])
 have a: "tape_mass env + text_mass acc + rows_mass ys \<le> ?C * ?N"
   by (rule order_trans[OF paragraph_live[OF conjunct2[OF line] p] definition_input_budget[OF h]])
 have b: "tape_mass env + refK t * length (joinLines (rev acc)) \<le> ?C * ?N"
   by (rule order_trans[OF definition_paragraph_budget[OF conjunct2[OF line] p] definition_input_budget[OF h]])
 have len: "length (pack_defs r) + length (accumulator_word acc) + length (accumulator_word ys)
           \<le> 3 + 5 * (?C * ?N)"
   unfolding accumulator_word_size
   by (rule definition_charge[OF conjunct2[OF sub] paragraph_line_count acc_rows_mass a b])
 show "length (pack_defs r) + length (accumulator_word acc) + length (accumulator_word ys)
        \<le> defK t * Suc (length xs)"
   by (rule order_trans[OF len]) (unfold defK_def, rule defK_pad)
qed

end
