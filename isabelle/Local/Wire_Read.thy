theory Wire_Read
imports Wire_Brackets Wire_Flat Wire_Split Wire_Span
begin

section \<open>Programs for the bracket projections\<close>

lemma view_subsetW: "set (viewL True q z) \<subseteq> set z"
proof (induction z arbitrary: q)
 case Nil then show ?case by simp
next
 case (Cons c z)
 have keep: "set (snd (viewStepL True q c)) \<subseteq> {c}"
 proof (cases c)
   case (Inl n) then show ?thesis by simp
 next
   case (Inr z) then show ?thesis by (cases z) (auto split: if_splits)
 qed
 show ?case using keep Cons.IH[of "fst (viewStepL True q c)"]
   by (simp only: mealyL.simps set_append list.set, blast)
qed

lemma C_selectW:
 assumes word: "builds (\<lambda>_. True) A (\<lambda>u. scanCodeL t (z u))"
     and valid: "\<And>u. set (z u) \<subseteq> scanner_cells t"
 shows "C A (\<lambda>u. selectW f (z u))"
 unfolding wire_list_def
 by (rule builds_seq[where f=z, OF word builds_mealy[OF scanner_cells_finite
        inj_symbolL[OF scanner_cells_finite]]]) (simp_all add: valid)

lemma C_visibleW:
 assumes word: "builds (\<lambda>_. True) A (\<lambda>u. scanCodeL t (z u))"
     and valid: "\<And>u. set (z u) \<subseteq> scanner_cells t"
     and src: "C A x"
 shows "C A (\<lambda>u. visibleW (x u) q (z u))"
proof -
 let ?view = "\<lambda>u. viewL True q (z u)"
 have prefix: "builds (\<lambda>_. True) A (\<lambda>u. scanCodeL t (?view u))"
   by (rule builds_seq[where f=z, OF word builds_mealy[OF scanner_cells_finite
        inj_symbolL[OF scanner_cells_finite] viewCountL_finite]]) (simp add: valid)
 have range: "set (?view u) \<subseteq> scanner_cells t" for u
   by (rule subset_trans[OF view_subsetW valid])
 have n: "C A (\<lambda>u. countW c (?view u))" for c
   unfolding countW_def by (rule C_length[OF C_selectW[OF prefix range]])
 have img: "C A (\<lambda>u. hd (rev (flagsW (?view u))))"
   by (rule C_hd[OF C_rev[OF C_selectW[OF prefix range]]])
 note size = C_length[OF src]
 show ?thesis unfolding recordW_def add_0_left
   by (rule C_pair[OF C_drop[OF C_minus[OF size n] src]
       C_pair[OF C_minus[OF size n] C_pair[OF img C_minus[OF size n]]]])
qed

lemma C_decodeFrontW:
 assumes word: "builds (\<lambda>_. True) A (\<lambda>u. scanCodeL t (z u))"
     and valid: "\<And>u. set (z u) \<subseteq> scanner_cells t"
     and src: "C A x"
 shows "C A (\<lambda>u. decodeFrontW (x u) (z u))"
proof -
 have fields: "C A (\<lambda>u. visibleW (x u) q (z u))" for q
   by (rule C_visibleW[OF word valid src])
 have n: "C A (\<lambda>u. length (flagsW (z u)) - 1)"
   by (rule C_minus[OF C_length[OF C_selectW[OF word valid]] C_const])
 have opened: "C A (\<lambda>u. take (length (flagsW (z u)) - 1)
      [visibleW (x u) View2 (z u),visibleW (x u) View3 (z u)])"
   by (rule C_take[OF n C_cons[OF fields C_cons[OF fields C_const]]])
 have prev: "C A (\<lambda>u. hd (selectW priorW (z u)))"
   by (rule C_hd[OF C_selectW[OF word valid]])
 have spans: "C A (\<lambda>u. spanStreamL (z u))"
   unfolding wire_list_def
   by (rule builds_seq[where f=z, OF word builds_mealy[OF scanner_cells_finite
        inj_symbolL[OF scanner_cells_finite]]]) (simp_all add: valid)
 note first = fields[of View1]
 show ?thesis unfolding decodeFrontW_def Let_def
   by (rule C_pair[OF C_fst[OF first] C_pair[OF prev C_pair[OF spans
       C_pair[OF C_fst[OF C_snd[OF first]] C_pair[OF opened C_snd[OF C_snd[OF C_snd[OF first]]]]]]]])
qed

lemma C_symbol_listW:
 assumes finite: "finite S"
     and cells: "builds (\<lambda>_. True) A (\<lambda>u. listL (symbolL S) (ys u))"
     and ok: "\<And>u. set (ys u) \<subseteq> S"
 shows "C A ys"
 unfolding wire_list_def
 by (rule builds_listL[OF cells builds_finite[OF finite inj_symbolL[OF finite]]])
    (use ok in auto)

lemma builds_onW:
 fixes A B :: "'a \<Rightarrow> datumL"
 assumes run: "\<And>g::'a \<Rightarrow> 'a. (\<And>s. P (g s)) \<Longrightarrow>
   builds (\<lambda>_. True) (\<lambda>s. A (g s)) (\<lambda>s. B (g s))"
 shows "builds P A B"
proof (cases "\<exists>s. P s")
 case False
 show ?thesis by (rule buildsI[where p=IdL and c=1]) (use False in blast)
next
 case True
 then obtain a where a: "P a" by blast
 let ?g = "\<lambda>s. if P s then s else a"
 have p: "P (?g s)" for s using a by simp
 show ?thesis by (rule builds_cong[OF run[where g="?g", OF p], where f=id]) simp_all
qed

theorem builds_frontArgsW:
 "builds (frontDomainL t) (frontArgsL t) (\<lambda>(d,x,s). wire (d,x,frontState s))"
proof (rule builds_onW)
 fix g :: "frontInputW \<Rightarrow> frontInputW"
 assume q: "\<And>s. frontDomainL t (g s)"
 let ?A = "\<lambda>u. frontArgsL t (g u)"
 let ?d = "\<lambda>u. fst (g u)"
 let ?x = "\<lambda>u. fst (snd (g u))"
 let ?s = "\<lambda>u. snd (snd (g u))"
 let ?z = "\<lambda>u. enc_scanner (?x u) (?s u)"
 have h: "frontDomainL t (?d u,?x u,?s u)" for u using q[of u] by simp
 note valid = front_dataW[OF h]
 have raw: "builds (\<lambda>_. True) ?A (\<lambda>u. PairL (listL (symbolL (ref_alphabet t)) (?d u))
       (PairL (listL (symbolL (ref_chars t)) (?x u)) (scanCodeL t (?z u))))"
   by (rule scanner_resultL[OF builds_id])
      (simp add: frontArgsL_def scannerArgsL_def split: prod.splits)
 note dx = builds_right[OF raw]
 have refs: "C ?A ?d" by (rule C_symbol_listW[OF finite_ref_alphabet builds_left[OF raw] valid(1)])
 have src: "C ?A ?x" by (rule C_symbol_listW[OF finite_ref_chars builds_left[OF dx] valid(2)])
 note read = C_decodeFrontW[OF builds_right[OF dx] valid(3) src]
 show "builds (\<lambda>_. True) ?A (\<lambda>u. case g u of (d,x,s) \<Rightarrow> wire (d,x,frontState s))"
   by (rule scanner_resultL[OF C_pair[OF refs C_pair[OF src read]]])
      (simp only: decodeFrontW_correct[OF h] case_prod_unfold)
qed
end
