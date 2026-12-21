theory CommonMark_LBATG
  imports LBATG_Soundness Output_G
begin

section \<open>CommonMark productions\<close>

text \<open>Extract the ordered reference tape before parsing text leaves.
  Each block inherits the same keys, including forward definitions.
  Keep destinations shared until the streaming production uses them.\<close>
definition documentG where
 "documentG t xs =
    (let (bs,ds) = extractBlocks t xs
     in (ds, map (buildTree t (map fst ds)) bs))"

definition serializeG where
 "serializeG d = htmlBitsW (render (resolveRefs d))"

abbreviation normalG where
 "normalG xs \<equiv> set xs \<subseteq> {..1114111} \<and> normalize xs = xs"

lemma normalizeG_closed: "normalG (normalize xs)"
proof -
 let ?N = "mealyL normStepL (\<lambda>_. [])"
 have stable: "?N False (?N cr ys) = ?N cr ys" for cr ys
   by (induction ys arbitrary: cr)
      (simp_all add: normStepL_def scalar_def split: if_splits)
 show ?thesis using normalized_subset[of xs] stable[of False xs]
   by (simp only: normalize_mealy)
qed

lemma documentG_parse: "documentG t (normalize xs) = parse t xs"
 by (cases "extractBlocks t (normalize xs)")
    (simp add: documentG_def parse_def grammar_result)

text \<open>The two local rules and their space certificates are fixed before
  seeing an input. The grammar owns the document loop and the output loop.\<close>

record rulesG =
  wordStepG :: programG
  frameLimitG :: nat
  planG :: programG

definition certifiedG where
 "certifiedG t (r::rulesG) \<longleftrightarrow>
  implementsG (reachableL t) (storeL t) (decisionL t) (wordStepG r) \<and>
  (\<forall>xs w u. word_at t (word_start xs) w u \<longrightarrow>
      \<parallel>frameL t (u,w)\<parallel> \<le> frameLimitG r * Suc (length xs)) \<and>
  implementsG (validH t) (inputH t) (\<lambda>d. wire (prepareG (compiledH d))) (planG r)"

lemma certifiedG_exists: "\<exists>r. certifiedG t r"
proof -
 have tick: "(reachableL t) \<turnstile>\<^sub>L (storeL t) \<longmapsto> (decisionL t)"
   by (rule builds_phases[OF builds_blockTick[OF builds_activeResultL builds_handover]
       builds_scanner[OF builds_scannerTickL[OF builds_frontTickL] builds_finish[OF builds_resolveRuns]]])
 have tokens: "(validH t) \<turnstile>\<^sub>L (inputH t) \<longmapsto> (\<lambda>d. wire (map tokenH (encodeDoc d)))"
   unfolding wire_list_def
   by (rule builds_map[OF builds_id builds_finite[OF output_finite inj_symbolL[OF output_finite]]]) auto
 have prepare: "(validH t) \<turnstile>\<^sub>L (inputH t) \<longmapsto> (\<lambda>d. wire (prepareG (compiledH d)))"
   by (rule builds_seq[OF tokens C_comp[OF C_pipelineH C_prepareG]]) simp
 obtain b where b: "implementsG (reachableL t) (storeL t) (decisionL t) b"
   using tick unfolding implementsG_iff by blast
 obtain p where p: "implementsG (validH t) (inputH t) (\<lambda>d. wire (prepareG (compiledH d))) p"
   using prepare unfolding implementsG_iff by blast
 show ?thesis by (rule exI[where x="\<lparr>wordStepG=b, frameLimitG=frameFactorL t, planG=p\<rparr>"])
   (use b frame_bound[of t] p in \<open>simp add: certifiedG_def\<close>)
qed

section \<open>Document construction and serialization\<close>

definition normalLettersG where
 "normalLettersG S = lf # map scalar (sorted_list_of_set S)"

abbreviation readyG where
 "readyG S xs \<equiv> normalG xs \<and> set xs \<subseteq> set (normalLettersG S)"

lemma ready_normalizeG:
 assumes "finite S" "set xs \<subseteq> S"
 shows "readyG S (normalize xs)"
proof -
 have sub: "set (mealyL normStepL (\<lambda>_. []) cr ys) \<subseteq> insert lf (scalar ` set ys)" for cr ys
   by (induction ys arbitrary: cr) (auto simp: normStepL_def split: if_splits)
 show ?thesis using normalizeG_closed[of xs] sub[of False xs] assms
   by (auto simp: normalLettersG_def normalize_mealy)
qed

definition advanceDocG where "advanceDocG r = accumulateG (wordStepG r)"

lemma advanceDocG_correct:
 assumes "certifiedG t r"
 shows "implementsG (\<lambda>s. reachableL t (fst s)) (frameL t) (driverL t) (advanceDocG r)"
proof -
 have step: "atG (wordStepG r) (storeL t u) (decisionL t u)" if "reachableL t u" for u
   using assms that unfolding certifiedG_def implementsG_def atG_def by blast
 show ?thesis unfolding implementsG_def atG_def[symmetric] advanceDocG_def
 proof (intro allI impI)
   fix s :: driver_state assume live: "reachableL t (fst s)"
   show "atG (accumulateG (wordStepG r)) (frameL t s) (driverL t s)"
     using step[OF live] unfolding decisionL_def driverL_def frameL_def
     by (cases "word_step t (fst s)") (auto intro: accumulate_stopG accumulate_moreG split: prod.splits)
 qed
qed

definition documentProgramG where
 "documentProgramG S r =
    (ThenL (fst (openProgramG (normalLettersG S))) (LoopL (fst (advanceDocG r))),
     snd (openProgramG (normalLettersG S)) + snd (advanceDocG r) * frameLimitG r)"

lemma documentG_closed:
 assumes ok: "certifiedG t r"
 shows "implementsG (readyG S) (sourceL {..1114111})
         (\<lambda>xs. inputH t (documentG t xs)) (documentProgramG S r)"
proof -
 let ?a = "snd (openProgramG (normalLettersG S))"
 let ?b = "snd (advanceDocG r)"
 let ?c = "frameLimitG r"
 let ?p = "fst (openProgramG (normalLettersG S))"
 let ?q = "fst (advanceDocG r)"
 note tick = advanceDocG_correct[OF ok, unfolded implementsG_def]
 note size = ok[unfolded certifiedG_def, THEN conjunct2, THEN conjunct1]
 show ?thesis unfolding implementsG_def documentProgramG_def fst_conv snd_conv
 proof (intro allI impI)
  fix xs assume x: "readyG S xs"
  let ?src = "sourceL {..1114111} xs"
  let ?l = "(?a+?b*?c)*\<parallel>?src\<parallel>"
  have valid: "set (normalLettersG S) \<subseteq> {..1114111}"
    by (auto simp: normalLettersG_def scalar_range)
  note start = openProgram_correct[OF conjunct2[OF x] valid conjunct2[OF conjunct1[OF x]], where t=t]
  have st: "?l \<turnstile>\<^sub>E ?p : ?src \<Down> (frameL t (word_start xs,[]))"
   by (rule evalL_mono[OF start[unfolded atG_def]]) (simp add: add_mult_distrib)
  have one: "?l \<turnstile>\<^sub>E ?q : (frameL t (u,w)) \<Down> (driverL t (u,w))"
   if h: "word_at t (word_start xs) w u" for u w
  proof -
   have live: "reachableL t (fst (u,w))" unfolding reachableL_def using h by auto
   have l: "\<parallel>frameL t (u,w)\<parallel> \<le> ?c * \<parallel>?src\<parallel>"
     by (rule order_trans[OF size[rule_format, OF h] mult_le_mono2[OF listL_length_bound]])
   show ?thesis by (rule evalL_mono[OF tick[rule_format, OF live]], rule order_trans[OF mult_le_mono2[OF l]])
      (simp add: add_mult_distrib mult.assoc)
  qed
  have eq: "documentG t xs = parse t xs" using documentG_parse[of t xs] x by simp
  have loop: "?l \<turnstile>\<^sub>E (LoopL ?q) : (frameL t (word_start xs,[])) \<Down> (inputH t (documentG t xs))"
   using driver_execute[OF word_machine_correct[of t xs] word_at.start one] by (simp add: eq)
  show "?l \<turnstile>\<^sub>E (ThenL ?p (LoopL ?q)) : ?src \<Down> (inputH t (documentG t xs))"
    by (rule evalL.seq[OF st loop])
 qed
qed

definition serializeProgramG where
 "serializeProgramG r = applyG (planG r) chunksGrammarG"

lemma serializeG_closed:
 assumes ok: "certifiedG t r"
 shows "realizesG (validH t) (inputH t) (serializeProgramG r) serializeG"
proof -
 have plan: "implementsG (validH t) (inputH t) (\<lambda>d. wire (prepareG (compiledH d))) (planG r)"
   using ok unfolding certifiedG_def by blast
 show ?thesis unfolding realizesG_def serializeProgramG_def applyG_def serializeG_def
   by (intro allI impI, rule derivesG.pass[OF plan[unfolded implementsG_def, rule_format]
       chunksGrammarG_correct])
qed

section \<open>Composition of the CommonMark grammar\<close>

definition bodyG where
 "bodyG S r = applyG (documentProgramG S r) (serializeProgramG r)"

definition commonmarkG where
 "commonmarkG S r =
    PassG (normalizeExprG (symbolL S) (symbolL {..1114111}) (sorted_list_of_set S))
      (scanWidthG 3 (Suc 85)) (bodyG S r)"

lemma binary_sizeG:
 "n < (2::nat)^k \<Longrightarrow> \<parallel>binaryCodeL n\<parallel> \<le> 1 + 4*k"
proof (induction k arbitrary: n)
 case 0 then have "n=0" by simp
 then show ?case by (simp add: binaryCodeL.simps[of 0])
next
 case (Suc k)
 have h: "n div 2 < 2^k" using Suc.prems by (simp add: power_Suc; arith)
 show ?case using Suc.IH[OF h] by (subst binaryCodeL.simps) (auto split: if_splits)
qed

lemma unicode_widthG:
 "c \<le> 1114111 \<Longrightarrow> \<parallel>symbolL {..1114111} (c::nat)\<parallel> \<le> 85"
 by (simp add: symbolL_def treeCode_nat_def, rule binary_sizeG[where k=21, simplified]) simp

definition compileCommonMarkG where
 "compileCommonMarkG (letters::nat list) (r::rulesG) =
    compileTableG (commonmarkG (set letters) r)"

export_code compileCommonMarkG checking SML

theorem commonmarkG_correct:
 assumes fin: "finite S" and ok: "certifiedG t r"
 shows "realizesG (\<lambda>xs. set xs \<subseteq> S) (sourceL S) (commonmarkG S r)
          (\<lambda>xs. htmlBitsW (html t xs))"
proof -
 have body: "realizesG (readyG S) (sourceL {..1114111}) (bodyG S r)
               (\<lambda>xs. serializeG (documentG t xs))"
   unfolding bodyG_def
 proof (rule composeG[OF documentG_closed[OF ok] serializeG_closed[OF ok]])
   fix xs assume "readyG S xs"
   then show "validH t (documentG t xs)"
     using documentG_parse[of t xs] conjunct1[OF output_linear, of t xs] by simp
 qed
 have closed: "realizesG (\<lambda>xs. set xs \<subseteq> S) (sourceL S) (commonmarkG S r)
               (\<lambda>xs. serializeG (documentG t (normalize xs)))"
   unfolding commonmarkG_def realizesG_def
 proof (intro allI impI)
   fix xs assume xs: "set xs \<subseteq> S"
   have inj: "inj_on (symbolL S) (set (sorted_list_of_set S))"
     using inj_symbolL[OF fin] by (simp add: fin)
   have dom: "set xs \<subseteq> set (sorted_list_of_set S)" using xs by (simp add: fin)
   show "derivesG (PassG (normalizeExprG (symbolL S) (symbolL {..1114111}) (sorted_list_of_set S))
         (scanWidthG 3 (Suc 85)) (bodyG S r)) (sourceL S xs)
         (serializeG (documentG t (normalize xs)))"
     by (rule derivesG.pass[OF normalizeExprG_correct[OF inj dom,
            where f="symbolL {..1114111}"]])
        (rule unicode_widthG, assumption, use body ready_normalizeG[OF fin xs] in
          \<open>auto simp: realizesG_def\<close>)
 qed
 show ?thesis using closed by (simp only: documentG_parse serializeG_def html_def)
qed

lemma commonmark_derives:
 assumes "finite S" "set xs \<subseteq> S" "certifiedG t r"
 shows "derivesG (commonmarkG S r) (sourceL S xs) (htmlBitsW (html t xs))"
 by (rule commonmarkG_correct[OF assms(1,3), unfolded realizesG_def, rule_format, OF assms(2)])

theorem compileCommonMarkG_correct:
 assumes ok: "certifiedG t r" and input: "set xs \<subseteq> set letters"
 shows "let (p,k,rows) = compileCommonMarkG letters r;
            x = sourceL (set letters) xs
        in \<exists>z. reachL (lookupW rows) (initialG p k x) z \<and>
           stepL (lookupW rows) z = None \<and> control z = ([],AtTop) \<and>
           result z = htmlBitsW (html t xs) \<and> tape_size z = Suc (k * \<parallel>x\<parallel>)"
 unfolding compileCommonMarkG_def compileTableG_def Let_def case_prod_conv
 by (rule compileTableG_correct[OF commonmark_derives[OF finite_set input ok]])

theorem commonmark_conditions:
 assumes "finite S" "set xs \<subseteq> S" "certifiedG t r"
 shows "requiresG (commonmarkG S r) R (sourceL S xs) \<longleftrightarrow> R (htmlBitsW (html t xs))"
proof -
 note out = commonmark_derives[OF assms]
 show ?thesis unfolding requiresG_iff
   using out derivesG_unique[OF out] by blast
qed

theorem commonmark_execution:
 assumes "finite S" "set xs \<subseteq> S" "certifiedG t r"
 shows "\<exists>m n. evaluateG (commonmarkG S r) m (sourceL S xs) = Some (htmlBitsW (html t xs))
    \<and> runTableG n (commonmarkG S r) (sourceL S xs) = Some (htmlBitsW (html t xs))"
proof -
 obtain m where h: "evaluateG (commonmarkG S r) m (sourceL S xs) = Some (htmlBitsW (html t xs))"
   using commonmark_derives[OF assms] unfolding evaluateG_iff by blast
 show ?thesis using h evaluateG_to_table[OF h] by blast
qed

section \<open>Reduction through the general grammar theorem\<close>

text \<open>Fix the two certified productions once per dictionary, independently
  of both the source alphabet and the input word. Only the initial scans of
  the grammar are specialized to the alphabet.\<close>
theorem commonmark_LBATG:
 "\<exists>r. certifiedG t r \<and> (\<forall>S. finite S \<longrightarrow>
    realizesG (\<lambda>xs. set xs \<subseteq> S) (sourceL S) (commonmarkG S r)
      (\<lambda>xs. htmlBitsW (html t xs)))"
proof -
 obtain r where cert: "certifiedG t r" using certifiedG_exists by blast
 show ?thesis
   by (rule exI[where x=r], rule conjI[OF cert], intro allI impI,
       rule commonmarkG_correct[OF _ cert], assumption)
qed

theorem commonmark_finite_LBT:
 assumes "finite S"
 shows "tableComputesW S (\<lambda>xs. htmlBitsW (html t xs))"
proof -
 from commonmark_LBATG[of t] obtain r where instanceG: "certifiedG t r \<and>
    (\<forall>A. finite A \<longrightarrow> realizesG (\<lambda>xs. set xs \<subseteq> A) (sourceL A)
      (commonmarkG A r) (\<lambda>xs. htmlBitsW (html t xs)))" ..
 note grammar = conjunct2[OF instanceG, rule_format]
 show ?thesis by (rule LBATG_to_LBT[OF assms grammar[OF assms]])
qed

theorem commonmark_to_html:
 "tableComputesW {..1114111} (\<lambda>xs. htmlBitsW (html t xs))"
 by (rule commonmark_finite_LBT[OF finite_atMost])

section \<open>Executable refinement\<close>

abbreviation yieldsG where "yieldsG S g xs w \<equiv> derivesG g (sourceL S xs) w"

theorem commonmark_yieldsG:
 assumes "finite S" "set xs \<subseteq> S" "certifiedG t r"
 shows "yieldsG S (commonmarkG S r) xs (htmlBitsW ys) \<longleftrightarrow> ys = html t xs"
 using commonmark_conditions[OF assms, where R="\<lambda>w. w = htmlBitsW ys"]
 by (simp add: requiresG_iff inj_eq[OF htmlBitsW_inj] eq_commute)

text \<open>Compute the decoded value from the synthesized document.
  The grammar relation characterizes this function on each finite alphabet.\<close>
definition lbHtml where
 "lbHtml t xs = (let plan = compiledH (documentG t (normalize xs))
     in playH (snd plan) (fst plan))"

text \<open>Compile directly from the block events at runtime. This avoids
  encoding and immediately decoding the reference tape. Build long sequences
  by folds so the target runtime does not recurse once per character.\<close>

lemma text_cells_codeG [code]:
 "text_cells xs = BeginText # map GlyphToken (rev xs)"
 by (induction xs) simp_all

lemma node_sequence_codeG [code]:
 "node_sequence xs = BeginNodes # concat (map (\<lambda>x. x @ [AddNode]) (rev xs))"
 by (induction xs) simp_all

lemma chunks_codeG [code]:
 "chunks xs = foldr (\<lambda>w ws. Inl MoreT # w @ ws) xs [Inl EndT]"
 by (induction xs) simp_all

lemma lbHtml_plan [code]:
 "lbHtml t xs = (let d = documentG t (normalize xs)
    in playH (fst d) (fullH (hd (goH (streamB (snd d)) []))))"
 by (simp only: lbHtml_def Let_def compiled_correctH resolveRefs_def blocks_playH)

theorem lbHtml_code:
 "lbHtml t xs = html t xs"
 by (simp only: lbHtml_def Let_def compiled_correctH documentG_parse html_def)

theorem lbHtml_iff:
 assumes "finite S" "set xs \<subseteq> S" "certifiedG t r"
 shows "lbHtml t xs = ys \<longleftrightarrow> yieldsG S (commonmarkG S r) xs (htmlBitsW ys)"
 by (simp only: lbHtml_code commonmark_yieldsG[OF assms] eq_commute)

theorem lbHtml_table_iff:
 assumes "finite S" "set xs \<subseteq> S" "certifiedG t r"
 shows "(\<exists>n. runTableG n (commonmarkG S r) (sourceL S xs) = Some (htmlBitsW ys))
       \<longleftrightarrow> lbHtml t xs = ys"
proof -
 have d: "yieldsG S (commonmarkG S r) xs (htmlBitsW (lbHtml t xs))"
   using lbHtml_iff[OF assms] by blast
 show ?thesis using runTableG_correct[OF d] runTableG_unique[OF d] htmlBitsW_inj
   by (metis injD)
qed

section \<open>Executable checks of renderer attributes\<close>

definition checkAttributesG where
 "checkAttributesG hit =
   (let key = (if hit then [1,2] else [1,3]) :: glyphs;
        ds = [([1],([5],[])),([1,2],([3],[4])),([1,2],([6],[]))] :: (glyphs \<times> target) list;
        expected = (if hit then ([3],[4]) else ([],[])) :: target;
        xs = (if hit then [38,60,62,34,65] else []) :: glyphs
    in evaluateG referenceGrammarG 200 (wire (key,ds)) = Some (bitsL (wire expected)) \<and>
       evaluateG escapeGrammarG 2048 (wire xs) = Some (bitsL (wire (escapeHTML xs))))"

ML \<open>
  val _ = if List.all @{code checkAttributesG} [false,true] then ()
          else error "Reference lookup or escaping failed in the grammar evaluator"
\<close>

text \<open>Audit the complete dependency graph of the grammar theorems.\<close>
ML \<open>
  val _ =
    let
      val facts = @{thms lookupStepG_correct referenceGrammarG_correct expandG_eval escapeGrammarG_correct
        evaluateG_iff conditionsG_iff evaluateG_to_table commonmark_execution
        patternG_eval runTableG_correct runLocalG_correct runLocalG_eq_table scanG_correct normalizeExprG_correct
        compileTableG_correct requiresG_iff commonmark_conditions compileG_correct runG
        advanceDocG_correct chunksGrammarG_correct prepare_correctG openProgram_correct
        binary_roundtripL compileCommonMarkG_correct commonmark_derives certifiedG_exists
        LBATG_to_LBT commonmark_finite_LBT derivesG_unique streamG composeG
        LBATG_sound LBATG_to_table normalizeG_closed documentG_closed serializeG_closed commonmarkG_correct
        commonmark_LBATG commonmark_to_html commonmark_yieldsG lbHtml_code lbHtml_plan lbHtml_iff
        runTableG_unique lbHtml_table_iff}
    in
      if exists (fn th => Thm.nprems_of th <> 0) @{thms commonmark_LBATG commonmark_to_html lbHtml_code}
         orelse not (null (Thm_Deps.all_oracles facts)) orelse exists (not o null o Thm.hyps_of) facts
      then error "Unexpected oracle or local hypothesis in LBATG"
      else writeln "LBATG proof audit passed"
    end
\<close>

text \<open>Generate the same Scala backend for the CLI and the browser.\<close>
export_code grammar parse resolveRefs render html lbHtml in Scala
 module_name CommonMark file_prefix "CommonMark"

end
