theory Document_Run
imports Document_Machine
begin

section \<open>Integrating the block, reference and inline tapes\<close>

definition scanK where "scanK t = 7 + 6 * inlineK t"
lemma scanK_positive: "1 \<le> scanK t" by (simp add: scanK_def)
lemma scan_fits:
 assumes x: "valid_ref_word t xs" and ds: "tape_valid t ds" and es: "live_events t es"
   and bound: "length (encode_refs ds) + event_mass es + scanK t * length xs + 3 \<le> k"
   and pos: "j+i=length xs"
 shows "fitsCM t k (Scanning ds es xs j (scanned t (map fst ds) xs i))"
proof -
 let ?s = "scanned t (map fst ds) xs i"
 have i: "i \<le> length xs" using pos by arith
 have p: "canonicalCM t (Scanning ds es xs j ?s)"
   by (simp only: canonicalCM.simps, rule exI[of _ i]) (simp add: pos)
 have v: "set (pack_events es) \<subseteq> block_cells t"
  by (rule pack_events_valid) (use es in \<open>simp only: live_events_def\<close>)
 have a: "validCM t (saveCM (Scanning ds es xs j ?s))"
   using ds x v enc_scanner_alphabet[OF x, where ks="map fst ds" and n=i] by simp
 have b: "cellsCM (saveCM (Scanning ds es xs j ?s)) \<le> k"
   using length_enc_scanner[OF i, where t=t and ks="map fst ds"] pos bound
   unfolding cellsCM.simps saveCM.simps length_replicate pack_events_length scanK_def
   by (simp only: cellsCM.simps length_replicate pack_events_length distrib_right; arith)
 show ?thesis using a b p unfolding fitsCM_def by blast
qed

lemma scan_run:
 assumes x: "valid_ref_word t xs" and ds: "tape_valid t ds" and es: "live_events t es"
   and bound: "length (encode_refs ds) + event_mass es + scanK t * length xs + 3 \<le> k"
   and rest: "runsCM t k (Traversing ds es) out"
   and pos: "j+i=length xs"
 shows "runsCM t k (Scanning ds es xs j (scanned t (map fst ds) xs i))
          (writeSpans (inlines t (map fst ds) xs) @ out)"
 using pos
proof (induction j arbitrary: i)
 case 0
 have end_scan: "resolveRuns (pieces (scanned t (map fst ds) xs i)) = inlines t (map fst ds) xs"
    using 0 by (simp add: scan_state_projection inlines_def)
 show ?case by (rule runsCM.move[OF scan_fits[OF x ds es bound 0] _ rest]) (simp add: end_scan)
next
 case (Suc j)
 have eq: "j + Suc i = length xs" using Suc.prems by arith
 note move = runsCM.move[OF scan_fits[OF x ds es bound Suc.prems] _ Suc.IH[OF eq], where out="[]"]
 show ?case using move by (simp add: scan_last)
qed

lemma traversal_run:
 assumes ds: "tape_valid t ds" and valid: "live_events t es"
   and cap: "length (encode_refs ds) + scanK t * event_mass es + 3 \<le> k"
 shows "runsCM t k (Traversing ds es) (printed t ds es)"
 using valid cap
proof (induction es)
 case Nil
 have fit: "fitsCM t k (Traversing ds [])"
   using Nil ds pack_events_valid[of "[]" t] by (simp add: fitsCM_def pack_events_length; arith)
 show ?case by (simp only: list.map writeTree.simps; rule runsCM.finished[OF fit]) simp
next
 case (Cons e es)
 have tail: "live_events t es" using Cons.prems(1) by (simp add: live_events_def)
 have h: "length (encode_refs ds) + scanK t * event_mass es + 3 \<le> k"
   using Cons.prems(2) by (simp only: list.map sum_list.Cons distrib_left; arith)
 note r = Cons.IH[OF tail h]
 have b: "event_mass (e#es) \<le> scanK t * event_mass (e#es)"
   by (simp only: scanK_def distrib_right; arith)
 have a: "set (pack_events (e#es)) \<subseteq> block_cells t"
   by (rule pack_events_valid) (use Cons.prems(1) in \<open>simp only: live_events_def\<close>)
 have fit: "fitsCM t k (Traversing ds (e#es))"
   unfolding fitsCM_def using ds a b Cons.prems(2)
   by (simp only: canonicalCM.simps validCM.simps saveCM.simps cellsCM.simps pack_events_length; intro conjI; (assumption | arith))
 show ?case
 proof (cases e)
  case (Inl d)
  have step: "stepCM t (Traversing ds (e#es)) = Some ([outTag d], Traversing ds es)" by (simp add: Inl)
  show ?thesis using runsCM.move[OF fit step r] by (simp add: Inl)
 next
  case (Inr xs)
  have v: "valid_ref_word t xs" using Cons.prems(1) Inr by (simp add: live_events_def)
  have le: "event_mass es \<le> scanK t * event_mass es"
    by (simp only: scanK_def distrib_right; arith)
  have k: "length (encode_refs ds) + event_mass es + scanK t * length xs + 3 \<le> k"
    using le Cons.prems(2) unfolding Inr by (simp only: list.map sum_list.Cons event_cost.simps distrib_left mult_Suc_right; arith)
  have st: "stepCM t (Traversing ds (e#es)) = Some ([], Scanning ds es xs (length xs) (scanned t (map fst ds) xs 0))"
   by (simp add: Inr)
  have pos: "length xs + 0 = length xs" by simp
  show ?thesis using runsCM.move[OF fit st scan_run[OF v ds tail k r pos]] by (simp add: Inr)
 qed
qed
end
