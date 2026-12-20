theory Word_Space
imports Word_Machine Event_Work Reduction_Code
begin

section \<open>Space along actual executions, independent of the cost index\<close>

text \<open>Reachability below has no budget guard. It records exactly the
transition function exported to Scala and the output written so far.\<close>

inductive word_at for t where
 start: "word_at t u [] u"
| advance: "word_step t u = Some (part,v) \<Longrightarrow> word_at t v rest z \<Longrightarrow>
      word_at t u (part@rest) z"

lemma word_suffix:
 "word_at t s w u \<Longrightarrow> word_run t k s y \<Longrightarrow> \<exists>v. y=w@v \<and> word_run t k u v"
proof (induction arbitrary: y rule: word_at.induct)
 case start
 then show ?case by simp
next
 case (advance s part q rest r)
 obtain z where z: "y=part@z" "word_run t k q z"
   using advance.prems advance.hyps(1) by (cases rule: word_run.cases[OF advance.prems]) auto
 obtain v where "z=rest@v" "word_run t k r v" using advance.IH[OF z(2)] by blast
 then show ?case using z(1) by auto
qed

lemma word_halts:
 "word_run t k u w \<Longrightarrow> \<exists>z. word_at t u w z \<and> word_step t z = None"
 by (induction rule: word_run.induct) (auto intro: word_at.intros)

theorem word_live:
 assumes p: "word_at t (word_start xs) w u"
 shows "validCM t u" "set w \<subseteq> output_cells t"
       "cellsCM u \<le> parseK t * Suc (length xs)"
       "length w \<le> parseK t * Suc (length xs)"
       "word_step t u = None \<Longrightarrow> decodeDoc w = parse t xs"
proof -
 obtain v where vw: "encodeDoc (parse t xs) = w@v" and
   r: "word_run t (parseK t * Suc (length xs)) u v"
   using word_suffix[OF p word_machine_correct] by blast
 show "validCM t u" "cellsCM u \<le> parseK t * Suc (length xs)"
   using r by (cases rule: word_run.cases[OF r], auto)+
 show "set w \<subseteq> output_cells t" "length w \<le> parseK t * Suc (length xs)"
   using output_linear[of t xs] unfolding vw by auto
 assume stop: "word_step t u = None"
 have "v=[]" using stop by (cases rule: word_run.cases[OF r]) auto
 then have "w = encodeDoc (parse t xs)" using vw by simp
 then show "decodeDoc w = parse t xs" by simp
qed

lemma word_simulates_prefix:
 assumes a: "word_at t u w v" and r: "runsCM t k s y" and st: "u=saveCM s"
 shows "\<exists>q. prefixCM t s w q \<and> v=saveCM q"
 using a r st
proof (induction arbitrary: s y rule: word_at.induct)
 case start
 then show ?case by (auto intro: prefixCM.initial)
next
 case (advance u part v rest z)
 have can: "canonicalCM t s" using advance.prems(1)
   by (cases rule: runsCM.cases) (auto simp: fitsCM_def)
 have eq: "saved_step t s = Some (part,v)"
   using word_step_simulation[OF can] advance.hyps(1) advance.prems(2) by simp
 obtain q where q: "stepCM t s = Some (part,q)" "v = saveCM q"
   using eq by (auto split: option.splits prod.splits)
 obtain vs where "runsCM t k q vs" using q(1)
   by (cases rule: runsCM.cases[OF advance.prems(1)]) auto
 then obtain f where "prefixCM t q rest f" "z=saveCM f" using advance.IH q(2) by blast
 then show ?case by (auto intro: prefixCM.advance[OF q(1)])
qed

section \<open>Nested calls to the delimiter machine\<close>

text \<open>The body of a link uses a prefix of the piece stack. The last
reduction of the paragraph uses the full stack. One bound covers both,
including the search for a matching opener and its fallback copy.\<close>

theorem delimiter_budget:
 assumes p: "prefixCM t (startCM xs) w (Scanning ds es x j s)"
     and sub: "ps = take m (pieces s)"
     and path: "red_reaches (RScan [] (rev (map compact_piece ps))) r"
 shows "small_red r"
       "set (enc_reduction r) \<subseteq> reduction_alphabet t"
       "length (enc_reduction r) \<le> (72 * inlineK t * parseK t + 10) * Suc (length xs)"
proof -
 obtain i where i: "i \<le> length x" "s=scanned t (map fst ds) x i"
   using document_prefix(1)[OF p] unfolding canonicalCM.simps by (metis add_leD2 order_refl)
 have src: "valid_ref_word t x" using document_prefix(2)[OF p] by simp
 have l: "length x \<le> parseK t * Suc (length xs)"
   proof -
    have fit: "fitsCM t (parseK t * Suc (length xs)) (Scanning ds es x j s)"
      using run_suffix[OF p document_linear_run] by (auto elim: runsCM.cases)
    then show ?thesis unfolding fitsCM_def
      by (simp only: saveCM.simps cellsCM.simps; arith)
   qed
 note a = reduction_from_scan[OF src i(1) sub[unfolded i(2)] path]
 show "small_red r" "set (enc_reduction r) \<subseteq> reduction_alphabet t" using a by auto
 have h: "inlineK t * length x \<le> inlineK t * (parseK t * Suc (length xs))"
   by (rule mult_le_mono2[OF l])
 show "length (enc_reduction r) \<le> (72 * inlineK t * parseK t + 10) * Suc (length xs)"
   by (rule order_trans[OF a(4)]) (subst distrib_right, simp only: mult.assoc,
       rule add_le_mono[OF mult_le_mono2[OF h]], simp)
qed

end
