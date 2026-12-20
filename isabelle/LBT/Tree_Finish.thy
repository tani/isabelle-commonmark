theory Tree_Finish
imports Tree_Scanner Tree_Mealy
begin

section \<open>Selecting the pieces and framing the output of inline resolution\<close>

abbreviation spansL where
 "spansL t \<equiv> listL (symbolL (span_alphabet (ref_chars t)))"

definition resolveDomainL where
 "resolveDomainL t ps \<equiv> set (enc_stack ps) \<subseteq> span_alphabet (ref_chars t) \<and>
    (\<forall>p\<in>set ps. run_canonical p)"

text \<open>A projection on the disjoint scanner alphabet discards the previous
character and bracket cells. It reads neither the shape of pieces nor
the depth of the bracket stack.\<close>

fun selectSpanL :: "unit \<Rightarrow> scanner_cell \<Rightarrow> unit \<times> span_cell list" where
 "selectSpanL q (Inr (Inr c)) = ((),[c])"
| "selectSpanL q _ = ((),[])"

abbreviation spanStreamL where
 "spanStreamL \<equiv> mealyL selectSpanL (\<lambda>_. []) ()"

lemma spanStreamL_scanner:
 "spanStreamL (enc_scanner xs s) = enc_stack (pieces s)"
proof -
 have keep: "spanStreamL (map Inr (map Inr vs)) = vs" for vs by (induction vs) simp_all
 have drop: "spanStreamL (map Inr (map Inl bs) @ vs) = spanStreamL vs" for bs vs
   by (induction bs) simp_all
 show ?thesis
   by (simp only: enc_scanner_def map_append mealyL.simps selectSpanL.simps
                  snd_conv fst_conv append_Nil drop keep)
qed

abbreviation finalPiecesL where "finalPiecesL z \<equiv> fst (snd (unpack_scan z))"

lemma finish_fieldsL:
 assumes state: "finishDomainL t z"
 shows "set z \<subseteq> scanner_cells t"
       "spanStreamL z = enc_stack (finalPiecesL z)"
       "resolveDomainL t (finalPiecesL z)"
       "set (enc_nodes (resolveRuns (finalPiecesL z))) \<subseteq> span_alphabet (ref_chars t)"
proof -
 obtain d e xs where r: "reachableL t (ScannerStore d e xs [] z)"
   using state unfolding finishDomainL_def by blast
 have valid: "valid_ref_word t xs" and mem: "set z \<subseteq> scanner_cells t"
   using reachableL_valid[OF r] by simp_all
 show "set z \<subseteq> scanner_cells t" by (rule mem)
 obtain q where c: "canonicalCM t q" and eq: "ScannerStore d e xs [] z = saveCM q"
   using reachableL_task[OF r] by blast
 obtain ds es n s where q: "q = Scanning ds es xs n s" and z: "z = enc_scanner xs s"
   using eq by (cases q) auto
 obtain i where i: "i \<le> length xs" and s: "s = scanned t (map fst ds) xs i"
   using c unfolding q canonicalCM.simps by (metis add_leD2 order_refl)
 have canonical: "\<forall>p\<in>set (pieces s). run_canonical p"
   by (rule scanner_bracket_bound(4)[OF nextInline_suffix i s])
 have alphabet: "valid_stack (ref_chars t) (pieces s)"
   unfolding s by (rule scan_letters[OF valid])
 have pieces: "finalPiecesL z = pieces s"
   unfolding z unpack_scan_inverse[OF canonical] squash_def by simp
 show "spanStreamL z = enc_stack (finalPiecesL z)"
   unfolding pieces by (simp only: z spanStreamL_scanner)
 show "resolveDomainL t (finalPiecesL z)"
   unfolding pieces resolveDomainL_def by (rule conjI[OF enc_stack_alphabet[OF alphabet] canonical])
 show "set (enc_nodes (resolveRuns (finalPiecesL z))) \<subseteq> span_alphabet (ref_chars t)"
   unfolding pieces by (rule enc_nodes_alphabet[OF reduce_letters[OF alphabet]])
qed

theorem builds_finish:
 assumes resolve: "builds (resolveDomainL t)
     (\<lambda>ps. spansL t (enc_stack ps)) (\<lambda>ps. spansL t (enc_nodes (resolveRuns ps)))"
 shows "builds (finishDomainL t) (listL (symbolL (scanner_cells t)))
   (\<lambda>z. outL t (writeSpans (resolveRuns (finalPiecesL z))))"
proof -
 let ?P = "finishDomainL t"
 let ?A = "listL (symbolL (scanner_cells t))"
 let ?nodes = "\<lambda>z. enc_nodes (resolveRuns (finalPiecesL z))"
 have stream: "builds ?P ?A (\<lambda>z. spansL t (spanStreamL z))"
   by (rule builds_weaken[OF builds_mealy[OF scanner_cells_finite
      inj_symbolL[OF scanner_cells_finite]]]) (simp_all add: finish_fieldsL(1))
 have stack: "builds ?P ?A (\<lambda>z. spansL t (enc_stack (finalPiecesL z)))"
   by (rule scanner_resultL[OF stream]) (simp add: finish_fieldsL(2))
 have nodes: "builds ?P ?A (\<lambda>z. spansL t (?nodes z))"
   by (rule builds_seq[where f=finalPiecesL, OF stack resolve]) (rule finish_fieldsL(3))
 note finite = finite_span_alphabet[OF finite_ref_chars]
 have translate: "builds (\<lambda>c. c \<in> span_alphabet (ref_chars t))
       (symbolL (span_alphabet (ref_chars t))) (\<lambda>c. symbolL (output_cells t) (outSpan (Some c)))"
   by (rule builds_finite[OF finite inj_symbolL[OF finite]])
 have body: "builds ?P ?A (\<lambda>z. outL t (map (\<lambda>c. outSpan (Some c)) (?nodes z)))"
   by (rule builds_map[where h="\<lambda>c. outSpan (Some c)" and f="symbolL (output_cells t)",
       OF nodes translate]) (auto dest: finish_fieldsL(4))
 have last: "builds ?P ?A (\<lambda>_. outL t [outSpan None])" by (rule builds_const)
 show ?thesis unfolding writeSpans_def by (rule builds_append[OF body last])
qed

end
