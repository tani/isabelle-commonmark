theory CommonMark_LBATG
  imports LBATG
begin

section \<open>Derived productions for tree computations and output streams\<close>

text \<open>Enumerate only the finite control of a fixed stack program. Order is
  immaterial by rows_agreeG. Choice specifies an enumeration, not a transition.\<close>
definition stackBodyG where
 "stackBodyG p = quoteG (SOME rs.
   set rs = finite_table (stackStates (statesS p)) UNIV machineS)"

text \<open>Every stack program produces a finite typed grammar. Only equality
  tests on opaque state names and columns survive in the productions.\<close>
lemma stack_repG:
 "representsG (stackStates (statesS p)) UNIV UNIV (stackBodyG p) machineS"
proof -
 let ?Q = "stackStates (statesS p)"
 have ctl: "finite_control ?Q UNIV UNIV machineS" by (rule stack_finite[OF controlS_finite])
 have tab: "set (SOME rs. set rs = finite_table ?Q UNIV machineS) = finite_table ?Q UNIV machineS"
   by (rule someI_ex, rule finite_list, rule local_table_finite[OF ctl])
 show ?thesis unfolding stackBodyG_def representsG_def
   by (intro conjI ctl quote_checksG[OF ctl tab[THEN equalityD1]] ballI)
      (simp add: quote_lookupG lookup_tableW[OF tab])
qed

text \<open>Combine two closed tree terms. The parser constructs a shared
  document. Its continuation emits a bit at a time and finally drops the
  end marker. Each scale is a natural literal fixed for all input lengths.\<close>
definition pipelineG where
 "pipelineG S p c r b =
    (let q = SeqS (compileL p) (SeqS (streamCodeW r) dropL);
         k = (widthL p + widthL r * b) * c * Suc (symbol_widthL S)
     in GrammarG q k (stackBodyG q))"

text \<open>Transport a successful stack execution to the fixed marked layout.\<close>
lemma stack_acceptsG:
 assumes h: "successfulL Q p (k * Suc (length xs)) (sourceBitsL S xs) w"
 shows "length (sourceBitsL S xs) < Suc (k * Suc (length xs)) \<and>
    acceptsG Q machineS (startG S p k xs) (Suc (k * Suc (length xs))) w"
proof -
 have room: "length (sourceBitsL S xs) \<le> k * Suc (length xs)"
   using h unfolding successfulL_def Let_def by blast
 have init: "stackConfig (k * Suc (length xs)) [p] (bank (sourceBitsL S xs)) [] = startG S p k xs"
   unfolding bank_def startG_def Let_def by (rule stack_input[OF room])
 show ?thesis using h room unfolding successfulL_def Let_def init acceptsG_def by simp
qed

text \<open>Admissible composition rule. The intermediate encoding B is a
  proof parameter only. The compiled production carries no HOL function B or F.\<close>
theorem pipelineG_correct:
 assumes fin: "finite S"
 and parser: "\<And>xs. set xs \<subseteq> S \<Longrightarrow> (c * \<parallel>sourceL S xs\<parallel>) \<turnstile>\<^sub>E p : (sourceL S xs) \<Down> (B xs)"
 and stream: "\<And>xs. set xs \<subseteq> S \<Longrightarrow> (b * \<parallel>B xs\<parallel>) \<turnstile>\<^sub>H r : (B xs) \<Down> (F xs)"
 shows "computesG S (pipelineG S p c r b) F"
proof -
 have suffix: "\<And>xs k. set xs \<subseteq> S \<Longrightarrow> widthL r * b * \<parallel>B xs\<parallel> \<le> k \<Longrightarrow>
    k \<turnstile>\<^sub>S (SeqS (streamCodeW r) dropL) : (bank (bitsL (B xs))) \<midarrow> F xs \<rightarrow> bank []"
   by (rule stream_outputW[OF stream]) (assumption, simp add: mult.assoc)
 show ?thesis unfolding pipelineG_def Let_def
   by (rule realizeG[OF stack_repG], rule stack_acceptsG,
       rule pipeline_runL[OF fin parser suffix], assumption)
qed

section \<open>CommonMark instance\<close>

text \<open>Specify a closed parser term and one uniform scale. This contract
  covers the complete typed grammar through parse_total, including its ordered
  table and all unresolved syntax. The witness is chosen once per alphabet.\<close>
definition parseCodeG where
 "parseCodeG S t = (SOME pc. \<forall>xs. set xs \<subseteq> S \<longrightarrow>
    (snd pc * \<parallel>sourceL S xs\<parallel>) \<turnstile>\<^sub>E fst pc : (sourceL S xs) \<Down>
      (outL t (encodeDoc (parse t xs))))"

text \<open>Choose the streaming program independently of the input and the
  parsed document. The proof rendererW_proved supplies existence.\<close>
definition outputCodeG where
 "outputCodeG t = (SOME rb. \<forall>d. set (encodeDoc d) \<subseteq> output_cells t \<longrightarrow>
    (let s = outL t (encodeDoc d) in
       (snd rb * \<parallel>s\<parallel>) \<turnstile>\<^sub>H fst rb : s \<Down> (htmlBitsW (render (resolveRefs d)))))"

text \<open>Expand the document and renderer macros into a single grammar.
  All choice is at elaboration time. Its rules have only the five constructors
  of productionG. The existing compiler proofs give existential code witnesses,
  so this expansion is a HOL definition, not an executable grammar printer.\<close>
definition commonmarkG where
 "commonmarkG S t =
   (let pc = parseCodeG S t; rb = outputCodeG t
    in pipelineG S (fst pc) (snd pc) (fst rb) (snd rb))"

text \<open>Derive the CommonMark grammar from the two independent implementation
  proofs. No appeal to completeness or to commonmark_to_html is required.\<close>
theorem commonmarkG_correct:
 assumes "finite S"
 shows "computesG S (commonmarkG S t) (\<lambda>xs. htmlBitsW (html t xs))"
proof -
 let ?B = "\<lambda>xs. outL t (encodeDoc (parse t xs))"
 let ?pc = "parseCodeG S t"
 let ?rb = "outputCodeG t"
 have parser: "\<forall>xs. set xs \<subseteq> S \<longrightarrow>
   (snd ?pc * \<parallel>sourceL S xs\<parallel>) \<turnstile>\<^sub>E fst ?pc : (sourceL S xs) \<Down> (?B xs)"
 proof -
   obtain p c where h: "\<And>xs. set xs \<subseteq> S \<Longrightarrow>
      (c * \<parallel>sourceL S xs\<parallel>) \<turnstile>\<^sub>E p : (sourceL S xs) \<Down> (?B xs)"
     using grammar_program[OF assms, where t=t] by (elim buildsE) blast
   show ?thesis unfolding parseCodeG_def by (rule someI[where x="(p,c)"]) (simp add: h)
 qed
 have stream: "\<forall>d. set (encodeDoc d) \<subseteq> output_cells t \<longrightarrow>
    (let s = outL t (encodeDoc d) in
       (snd ?rb * \<parallel>s\<parallel>) \<turnstile>\<^sub>H fst ?rb : s \<Down> (htmlBitsW (render (resolveRefs d))))"
 proof -
   obtain r b where h: "\<forall>d. set (encodeDoc d) \<subseteq> output_cells t \<longrightarrow>
    (let s = outL t (encodeDoc d) in
       (b * \<parallel>s\<parallel>) \<turnstile>\<^sub>H r : s \<Down> (htmlBitsW (render (resolveRefs d))))"
     using rendererW_proved[where t=t] unfolding rendererW_def by blast
   show ?thesis unfolding outputCodeG_def by (rule someI[where x="(r,b)"]) (simp only: fst_conv snd_conv, rule h)
 qed
 show ?thesis unfolding commonmarkG_def Let_def
 proof (rule pipelineG_correct[OF assms, where B="?B"])
   fix xs assume "set xs \<subseteq> S"
   then show "(snd ?pc * \<parallel>sourceL S xs\<parallel>) \<turnstile>\<^sub>E fst ?pc : (sourceL S xs) \<Down> (?B xs)"
      using parser by blast
 next
   fix xs
   show "(snd ?rb * \<parallel>?B xs\<parallel>) \<turnstile>\<^sub>H fst ?rb : (?B xs) \<Down> (htmlBitsW (html t xs))"
     using spec[OF stream, of "parse t xs"] conjunct1[OF output_linear, of t xs]
     unfolding Let_def html_def by blast
 qed
qed

text \<open>The single grammar over the full Unicode interval works for all
  word lengths. Its derivations are independent of any conformance corpus.\<close>
theorem commonmark_LBATG:
 "computesG {..1114111} (commonmarkG {..1114111} t) (\<lambda>xs. htmlBitsW (html t xs))"
 by (rule commonmarkG_correct[OF finite_atMost])


section \<open>Executable refinement\<close>

text \<open>The rules are deterministic. Any two terminal derivations from
  the same inherited attributes yield the same output, even without typing.\<close>
lemma yields_uniqueG:
 assumes "yieldsG S G xs y" "yieldsG S G xs z"
 shows "y=z"
proof (cases G)
 case (GrammarG p k g)
 let ?d = "lowerG g"
 let ?s = "startG S p k xs"
 have run: "\<exists>u. reachL ?d ?s u \<and> stepL ?d u = None \<and> result u = w"
   if "yieldsG S G xs w" for w
 proof -
   note given = that
   obtain u where h: "reachL ?d ?s u" "\<nexists>v. stepL ?d u = Some v" "result u = w"
     using given unfolding GrammarG yieldsG.simps lowerG_correct rewriteG_iff by blast
   have "stepL ?d u = None" using h(2) by (cases "stepL ?d u") auto
   then show ?thesis using h by blast
 qed
 obtain u where a: "reachL ?d ?s u" "stepL ?d u = None" "result u = y"
   using run[OF assms(1)] by blast
 obtain v where b: "reachL ?d ?s v" "stepL ?d v = None" "result v = z"
   using run[OF assms(2)] by blast
 have "v=u" by (rule reachL_from_halt[OF reachL_to_halt[OF a(1,2) b(1)] b(2)])
 then show ?thesis using a b by simp
qed

text \<open>Every finite source alphabet containing the input gives the same
  decoded HTML. The concrete Unicode instance is fixed for all valid inputs.\<close>
theorem commonmark_yieldsG:
 assumes "finite S" "set xs \<subseteq> S"
 shows "yieldsG S (commonmarkG S t) xs (htmlBitsW ys) \<longleftrightarrow> ys = html t xs"
proof -
 have out: "yieldsG S (commonmarkG S t) xs (htmlBitsW (html t xs))"
   using commonmarkG_correct[OF assms(1), where t=t] assms(2) unfolding computesG_def by blast
 show ?thesis
 proof
   assume "yieldsG S (commonmarkG S t) xs (htmlBitsW ys)"
   then show "ys = html t xs" by (rule injD[OF htmlBitsW_inj yields_uniqueG[OF _ out]])
 next
   assume "ys = html t xs" then show "yieldsG S (commonmarkG S t) xs (htmlBitsW ys)" using out by simp
 qed
qed

text \<open>Define the executable interface by the unique decoded grammar
  output. Quantifying over finite alphabets gives a total HOL interface even
  for natural-number lists outside the Unicode interval.\<close>
definition lbHtml where
 "lbHtml t xs = (THE ys. \<forall>S. finite S \<longrightarrow> set xs \<subseteq> S \<longrightarrow>
      yieldsG S (commonmarkG S t) xs (htmlBitsW ys))"

text \<open>Use a proved evaluation equation instead of enumerating the
  machine. No interpreter, choice operator or unbounded search remains at runtime.\<close>
theorem lbHtml_code [code]:
 "lbHtml t xs = html t xs"
 unfolding lbHtml_def
proof (rule the_equality)
 show "\<forall>S. finite S \<longrightarrow> set xs \<subseteq> S \<longrightarrow> yieldsG S (commonmarkG S t) xs (htmlBitsW (html t xs))"
   by (intro allI impI, subst commonmark_yieldsG) auto
next
 fix ys assume h: "\<forall>S. finite S \<longrightarrow> set xs \<subseteq> S \<longrightarrow> yieldsG S (commonmarkG S t) xs (htmlBitsW ys)"
 show "ys = html t xs" using h[rule_format, OF finite_set order_refl]
   by (simp add: commonmark_yieldsG)
qed

text \<open>Audit the complete dependency graph of the grammar theorems.\<close>
ML \<open>
  val _ =
    let
      val facts = @{thms resource_preservation advanceG_iff type_introG lowerG_correct LBATG_sound LBATG_complete
        LBATG_simulation typed_spaceG LBATG_iff_table commonmark_LBATG commonmark_yieldsG lbHtml_code}
    in
      if not (null (Thm_Deps.all_oracles facts)) orelse exists (not o null o Thm.hyps_of) facts
      then error "Unexpected oracle or local hypothesis in LBATG"
      else writeln "LBATG proof audit passed"
    end
\<close>

text \<open>Generate the same Scala backend for the CLI and the browser.\<close>
export_code grammar parse resolveRefs render html lbHtml in Scala
 module_name CommonMark file_prefix "CommonMark"

end
