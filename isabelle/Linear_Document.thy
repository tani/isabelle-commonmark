theory Linear_Document
imports Document_Run
begin

section \<open>Global bound for the document transducer\<close>

definition parseK where
 "parseK t = 12 * (blocksK t + 11) + (3 + 6 * scanK t) * blocksK t + scanK t + 3"

lemma block_fits:
 assumes h: "block_run t (startBlock (normalize xs)) u"
 shows "fitsCM t (parseK t * Suc (length xs)) (Extracting u)"
proof -
 have v: "machine_valid t u"
   by (rule reachable_valid[OF rowsOf_valid[OF normalize_valid] h[unfolded startBlock_def initialB_def]])
 have l: "spaceB u \<le> (blocksK t + 10) * Suc (length xs)"
  by (rule order_trans[OF blocks_space(1)[OF h]]) (simp add: norm_length)
 have d: "12 * (blocksK t + 11) \<le> parseK t" by (simp add: parseK_def)
 have pad: "Suc (a * Suc n) \<le> Suc a * Suc n" for a n :: nat
   by (simp only: mult_Suc; arith)
 have inc: "Suc (blocksK t + 10) = blocksK t + 11" by simp
 have sl: "Suc (spaceB u) \<le> (blocksK t + 11) * Suc (length xs)"
   unfolding inc[symmetric] by (rule order_trans[OF _ pad]) (simp only: Suc_le_mono l)
 have m: "length (machine_code u) \<le> 12 * ((blocksK t + 11) * Suc (length xs))"
   by (rule order_trans[OF machine_code_length mult_le_mono2[OF sl]])
 have "length (machine_code u) \<le> parseK t * Suc (length xs)"
   by (rule order_trans[OF m]) (simp only: mult.assoc[symmetric]; rule mult_right_mono[OF d]; simp)
 with machine_code_valid[OF v] show ?thesis by (simp add: fitsCM_def)
qed

lemma traverse_budget:
 assumes ex: "extractBlocks t (normalize xs) = (bs,ds)"
 shows "length (encode_refs ds) + scanK t * event_mass (streamB bs) + 3 \<le> parseK t * Suc (length xs)"
proof -
 let ?N = "Suc (length xs)"
 let ?M = "blocksK t * ?N"
 have fg: "forestB_mass bs + tape_mass ds \<le> ?M" by (rule normalized_extraction[OF ex])
 have a: "length (encode_refs ds) \<le> 3 * ?M" using fg ref_code_length[of ds] by arith
 have b: "event_mass (streamB bs) \<le> 6 * ?M + 1" using fg streamB_mass[of bs] by arith
 have c: "scanK t * event_mass (streamB bs) \<le> scanK t * (6 * ?M + 1)"
   by (rule mult_left_mono[OF b]) simp
 have d: "3 * ?M + scanK t * (6 * ?M + 1) + 3 =
      (3 + 6 * scanK t) * blocksK t * ?N + scanK t + 3"
   by (simp add: algebra_simps)
 have pad: "p * Suc n + r + 3 \<le> (p + r + 3) * Suc n" for p r n :: nat
   by (simp only: distrib_right mult_Suc_right; arith)
 have pc: "(3 + 6 * scanK t) * blocksK t + scanK t + 3 \<le> parseK t"
   by (simp add: parseK_def)
 have e: "3 * ?M + scanK t * (6 * ?M + 1) + 3 \<le> parseK t * ?N"
   unfolding d by (rule order_trans[OF pad], rule mult_right_mono[OF pc]) simp
 show ?thesis by (rule order_trans[OF add_le_mono[OF add_le_mono[OF a c] order_refl] e])
qed

lemma block_segment:
 assumes path: "block_run t u v"
   and start: "block_run t (startBlock (normalize xs)) u"
   and endp: "runsCM t (parseK t * Suc (length xs)) (Extracting v) out"
 shows "runsCM t (parseK t * Suc (length xs)) (Extracting u) out"
 using path start endp
proof (induction rule: block_run.induct)
 case (idle u)
 then show ?case by simp
next
 case (take_step u v w)
 have run: "block_run t (startBlock (normalize xs)) v"
  by (rule block_run_join[OF take_step.prems(1) block_run.take_step[OF take_step.hyps(1) block_run.idle]])
 have step: "stepCM t (Extracting u) = Some ([],Extracting v)" by (simp add: take_step.hyps(1))
 show ?case using runsCM.move[OF block_fits[OF take_step.prems(1)] step take_step.IH[OF run take_step.prems(2)]] by simp
qed

theorem document_linear_run:
 "runsCM t (parseK t * Suc (length xs)) (startCM xs) (encodeDoc (parse t xs))"
proof -
 obtain bs ds where ex: "extractBlocks t (normalize xs) = (bs,ds)" by (cases "extractBlocks t (normalize xs)")
 have valid: "live_events t (streamB bs)" "tape_valid t ds"
   using extract_valid[OF normalize_valid ex] streamB_valid[of bs t] by (auto simp only: live_events_def)
 note tr = traversal_run[OF valid(2) valid(1) traverse_budget[OF ex]]
 let ?u = "YieldB (Suc (2*length (normalize xs))) (finalB t (normalize xs)) []"
 have reach: "block_run t (startBlock (normalize xs)) ?u" by (rule blocks_run)
 have hand: "stepCM t (Extracting ?u) = Some (writeRefs ds, Traversing ds (streamB bs))"
   using ex unfolding extract_eq by (cases "finalB t (normalize xs)") auto
 note final_run = runsCM.move[OF block_fits[OF reach] hand tr]
 show ?thesis unfolding startCM_def parse_word[OF ex]
   by (rule block_segment[OF reach block_run.idle final_run])
qed

theorem output_linear:
 "set (encodeDoc (parse t xs)) \<subseteq> output_cells t \<and>
  length (encodeDoc (parse t xs)) \<le> parseK t * Suc (length xs)"
proof -
 obtain bs ds where ex: "extractBlocks t (normalize xs) = (bs,ds)" by (cases "extractBlocks t (normalize xs)")
 have valid: "live_events t (streamB bs)" "tape_valid t ds"
   using extract_valid[OF normalize_valid ex] streamB_valid[of bs t] by (auto simp only: live_events_def)
 have a: "set (writeRefs ds) \<subseteq> output_cells t"
   using valid(2) unfolding writeRefs_def output_cells_def by auto
 have b: "set (printed t ds (streamB bs)) \<subseteq> output_cells t" by (rule valid_printed[OF valid(1)])
 have le: "(6 * inlineK t + 2) * event_mass (streamB bs) \<le> scanK t * event_mass (streamB bs)"
   by (rule mult_right_mono) (simp_all add: scanK_def)
 have c: "length (writeRefs ds @ printed t ds (streamB bs)) \<le> parseK t * Suc (length xs)"
   using le traverse_budget[OF ex] printed_length[where es="streamB bs" and t=t and ds=ds]
   by (simp only: writeRefs_def length_append length_map list.size; arith)
 show ?thesis unfolding parse_word[OF ex] using a b c by (simp only: set_append Un_subset_iff)
qed

section \<open>Every prefix, including the emitted part of the syntax word\<close>

inductive prefixCM for t where
 initial: "prefixCM t s [] s"
| advance: "stepCM t s = Some (out,q) \<Longrightarrow> prefixCM t q ys r \<Longrightarrow>
            prefixCM t s (out @ ys) r"

lemma run_suffix:
 "prefixCM t s w u \<Longrightarrow> runsCM t k s y \<Longrightarrow> \<exists>v. y=w@v \<and> runsCM t k u v"
proof (induction arbitrary: y rule: prefixCM.induct)
 case initial
 then show ?case by simp
next
 case (advance s out q ys r)
 obtain z where z: "y=out@z" "runsCM t k q z"
   using advance.prems advance.hyps(1) by (cases rule: runsCM.cases[OF advance.prems]) auto
 obtain v where v: "z=ys@v" "runsCM t k r v" using advance.IH[OF z(2)] by blast
 then show ?case using z(1) by auto
qed

theorem document_prefix:
 assumes p: "prefixCM t (startCM xs) w u"
 shows "canonicalCM t u"
       "validCM t (saveCM u)"
       "set w \<subseteq> output_cells t"
       "cellsCM (saveCM u) + length w \<le> (2 * parseK t) * Suc (length xs)"
proof -
 obtain v where vw: "encodeDoc (parse t xs) = w@v" and
   r: "runsCM t (parseK t * Suc (length xs)) u v"
   using run_suffix[OF p document_linear_run] by blast
 have f: "fitsCM t (parseK t * Suc (length xs)) u" using r by (cases rule: runsCM.cases) auto
 then show "canonicalCM t u" "validCM t (saveCM u)" unfolding fitsCM_def by blast+
 show "set w \<subseteq> output_cells t" using output_linear[of t xs] unfolding vw by simp
 show "cellsCM (saveCM u) + length w \<le> (2 * parseK t) * Suc (length xs)"
   using output_linear[of t xs, THEN conjunct2] f[unfolded fitsCM_def, THEN conjunct2, THEN conjunct2]
   unfolding vw by (simp only: mult.assoc length_append; arith)
qed

theorem grammar_machine:
 "evaluate t grammar (SourceD xs) = Some (DocumentD d) \<longleftrightarrow>
    runsCM t (parseK t * Suc (length xs)) (startCM xs) (encodeDoc d)"
proof
 assume "evaluate t grammar (SourceD xs) = Some (DocumentD d)"
 then have "parse t xs = d" by (simp add: parse_total)
 then show "runsCM t (parseK t * Suc (length xs)) (startCM xs) (encodeDoc d)"
   using document_linear_run[of t xs] by simp
next
 assume h: "runsCM t (parseK t * Suc (length xs)) (startCM xs) (encodeDoc d)"
 have "d = parse t xs" by (rule syntax_recovery[OF runs_deterministic[OF h document_linear_run]])
 then show "evaluate t grammar (SourceD xs) = Some (DocumentD d)" by (simp add: parse_total)
qed

end
