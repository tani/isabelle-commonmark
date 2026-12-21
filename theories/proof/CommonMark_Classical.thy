theory CommonMark_Classical
imports CommonMark_LBT.Classical_CommonMark HTML_Renderer
begin

text \<open>Establish the finite-table transducer theorem for CommonMark to HTML. First
  implement the parser, then attach the bounded stream program and identify the
  emitted bit string.\<close>

section \<open>Running on a list of transition rows\<close>

text \<open>A stack program can contain functions on the finite set of stack
tops. We remove even that operation from the transition rule. The only
parameters of the rule below are a finite list of rows, the control
state and the single cell under the head.\<close>

text \<open>List the instructions keyed by a control state and a work symbol.\<close>
type_synonym ('q,'a,'b) rowsW = "('q \<times> 'a \<times> ('q,'a,'b) instruction option) list"

text \<open>Find the instruction for a local configuration in the finite table.\<close>
fun lookupW :: "('q,'a,'b) rowsW \<Rightarrow> ('q,'a,'b) transition" where
 "lookupW [] q a = None"
| "lookupW ((p,b,i)#rs) q a = (if p=q \<and> b=a then i else lookupW rs q a)"

text \<open>Recover the instruction for a state and symbol when the corresponding row occurs in
  the list and all rows agree with the transition function. Used in lookup_tableW.\<close>
lemma lookup_rowW:
 assumes "set rs \<subseteq> finite_table Q A d" "(q,a,d q a) \<in> set rs"
 shows "lookupW rs q a = d q a"
 using assms
proof (induction rs)
 case Nil then show ?case by simp
next
 case (Cons r rs)
 obtain p b i where r: "r = (p,b,i)" by (cases r) auto
 have i: "i = d p b" using Cons.prems(1) by (auto simp: r finite_table_def)
 show ?case using Cons.prems Cons.IH by (auto simp: r i)
qed

text \<open>Relate lookup in the enumerated table to the original transition function. Used in
  lookup_controlW.\<close>
lemma lookup_tableW:
 assumes "set rs = finite_table Q UNIV d" "q \<in> Q"
 shows "lookupW rs q a = d q a"
 by (rule lookup_rowW[where Q=Q and A=UNIV]) (use assms in \<open>auto simp: finite_table_def\<close>)

text \<open>Preserve control restrictions when transitions are selected by table lookup. Used
  in machine_table.\<close>
lemma lookup_controlW:
 assumes tab: "set rs = finite_table Q UNIV d" and ctl: "finite_control Q UNIV B d"
 shows "finite_control Q UNIV B (lookupW rs)"
 using ctl unfolding finite_control_def by (simp add: lookup_tableW[OF tab])

text \<open>Simulate one local machine step by a lookup in the finite table. Used in
  lookup_reachW.\<close>
lemma lookup_stepW:
 assumes tab: "set rs = finite_table Q UNIV d" and good: "alphabet_ok Q UNIV UNIV s"
 shows "stepL (lookupW rs) s = stepL d s"
proof (cases s)
 case (Conf q l r out)
 have q: "q \<in> Q" using good Conf by simp
 show ?thesis unfolding Conf by (cases r) (simp_all add: lookup_tableW[OF tab q])
qed

text \<open>Iterate table simulation over every reachable configuration. Used in machine_table.\<close>
lemma lookup_reachW:
 assumes tab: "set rs = finite_table Q UNIV d" and ctl: "finite_control Q UNIV UNIV d"
     and good: "alphabet_ok Q UNIV UNIV s"
 shows "(lookupW rs) \<turnstile>\<^sub>T s \<longrightarrow>\<^sup>* u \<longleftrightarrow> d \<turnstile>\<^sub>T s \<longrightarrow>\<^sup>* u"
proof
 assume "(lookupW rs) \<turnstile>\<^sub>T s \<longrightarrow>\<^sup>* u"
 then show "d \<turnstile>\<^sub>T s \<longrightarrow>\<^sup>* u" using good
 proof (induction rule: reachL.induct)
  case refl show ?case by (rule reachL.refl)
 next
  case (extend a u v)
  have ok: "alphabet_ok Q UNIV UNIV u" by (rule local_alphabet_invariant[OF extend.IH[OF extend.prems] ctl extend.prems])
  show ?case by (rule reachL.extend[OF extend.IH[OF extend.prems]]) (use extend.hyps(2) lookup_stepW[OF tab ok] in simp)
 qed
next
 assume "d \<turnstile>\<^sub>T s \<longrightarrow>\<^sup>* u"
 then show "(lookupW rs) \<turnstile>\<^sub>T s \<longrightarrow>\<^sup>* u" using good
 proof (induction rule: reachL.induct)
  case refl show ?case by (rule reachL.refl)
 next
  case (extend a u v)
  have ok: "alphabet_ok Q UNIV UNIV u" by (rule local_alphabet_invariant[OF extend.hyps(1) ctl extend.prems])
  show ?case by (rule reachL.extend[OF extend.IH[OF extend.prems]]) (simp only: lookup_stepW[OF tab ok] extend.hyps(2))
 qed
qed

section \<open>Unconditional refinement of the document grammar\<close>

text \<open>Implement the next block state from its stored fields on the active domain. This
  discharges the block premise of grammar_program_if_ticks.\<close>
theorem builds_activeResultL:
 "(activeBlockL t) \<turnstile>\<^sub>L (blockInputL t) \<longmapsto> (activeResultL t)"
 by (rule builds_activeW[OF C_block_step])

text \<open>Discharge the two local implementation obligations for block and scanner steps. The
  resulting program computes the encoded document on any fixed finite source
  alphabet. Used in commonmark_LBT.\<close>
theorem grammar_program:
 "finite S \<Longrightarrow> (\<lambda>xs. set xs \<subseteq> S) \<turnstile>\<^sub>L (sourceL S) \<longmapsto> (\<lambda>xs. outL t (encodeDoc (parse t xs)))"
 by (rule grammar_program_if_ticks[OF _ builds_activeResultL builds_frontTickL])

text \<open>Compile the document program to a local machine for a finite input alphabet, before
  reference expansion. Used in unicode_LBT.\<close>
theorem commonmark_LBT:
 "finite S \<Longrightarrow> wordMachineL S (\<lambda>xs. syntaxBitsL t (parse t xs))"
 by (rule build_word_machine[OF _ grammar_program])

text \<open>Fix the source alphabet to the Unicode range so the parser theorem applies to all
  code point sequences in that range. Used in unicode_table.\<close>
theorem unicode_LBT:
 "wordMachineL {..1114111} (\<lambda>xs. syntaxBitsL t (parse t xs))"
 by (rule commonmark_LBT[OF finite_atMost])

section \<open>A finite list of instructions for the whole grammar\<close>

text \<open>Fix the dictionaries once. The list of rows, the start state and
the coefficient are chosen before quantifying over inputs. The reference
table and the syntax forest are the two components of a document.
A candidate document with an out-of-alphabet symbol is never a result.\<close>

text \<open>Connect equality of document codes with the successful result of grammar
  evaluation. This identifies the syntax computed by the machine.\<close>
lemma document_bitsW:
 "(set (encodeDoc d) \<subseteq> output_cells t \<and> syntaxBitsL t (parse t xs) = syntaxBitsL t d) =
    (evaluate t grammar (SourceD xs) = Some (DocumentD d))"
proof (cases "set (encodeDoc d) \<subseteq> output_cells t")
 case True then show ?thesis by (simp add: grammar_bits_iff[OF True])
next
 case False
 have "parse t xs \<noteq> d" using False conjunct1[OF output_linear, of t xs] by auto
 then show ?thesis by (simp add: False parse_total)
qed

text \<open>Specify linear tape length, initialization, termination and output for a table
  computing a word function.\<close>
definition tableComputesW where
 "tableComputesW S F \<longleftrightarrow> (\<exists>Q rows p K.
     finite_control Q UNIV UNIV (lookupW rows) \<and>
     (\<forall>xs. set xs \<subseteq> S \<longrightarrow>
       (let bs = sourceBitsL S xs; n = Suc (K * Suc (length xs));
            start = Conf ([p::progS],AtTop) []
              (markFirst True (map bitColumn bs @ replicate (n - length bs) blankColumn)) []
        in length bs < n \<and>
           (\<exists>z. (lookupW rows) \<turnstile>\<^sub>T start \<longrightarrow>\<^sup>* z \<and> stepL (lookupW rows) z = None \<and>
                control z = ([],AtTop) \<and> result z = F xs \<and>
                (\<forall>u. (lookupW rows) \<turnstile>\<^sub>T start \<longrightarrow>\<^sup>* u \<longrightarrow>
                    tape_size u = n \<and> alphabet_ok Q UNIV UNIV u \<and>
                    (lookupW rows) \<turnstile>\<^sub>T u \<longrightarrow>\<^sup>* z \<and> (stepL (lookupW rows) u = None \<longrightarrow> u=z))))))"

text \<open>Enumerate the reachable control and alphabet choices as rows. This turns the local
  machine specification into the explicit table contract. Used in unicode_table.\<close>
theorem machine_table:
 assumes "wordMachineL S F"
 shows "tableComputesW S F"
proof -
 obtain p K Q where ctl: "finite_control Q UNIV UNIV machineS"
     and tab: "finite (finite_table Q UNIV machineS)"
     and exec: "\<And>xs. set xs \<subseteq> S \<Longrightarrow> successfulL Q p (K * Suc (length xs))
                         (sourceBitsL S xs) (F xs)"
   using assms unfolding wordMachineL_def by blast
 obtain rows where rows: "set rows = finite_table Q UNIV machineS"
   using finite_list[OF tab] by blast
 have control: "finite_control Q UNIV UNIV (lookupW rows)" by (rule lookup_controlW[OF rows ctl])
 show ?thesis
   unfolding tableComputesW_def Let_def
   apply (intro exI[where x=Q] exI[where x=rows] exI[where x=p] exI[where x=K]
                conjI control allI impI)
   subgoal for xs using exec[of xs] unfolding successfulL_def Let_def by simp
   subgoal premises h for xs
   proof -
    let ?k = "K * Suc (length xs)"
    let ?n = "Suc ?k"
    let ?bs = "sourceBitsL S xs"
    let ?start = "Conf ([p],AtTop) [] (markFirst True
        (map bitColumn ?bs @ replicate (?n - length ?bs) blankColumn)) ([] :: bool list)"
    obtain z where path: "machineS \<turnstile>\<^sub>T ?start \<longrightarrow>\<^sup>* z" and stop: "stepL machineS z = None"
       and final: "control z = ([],AtTop)" and result: "result z = F xs"
       and inv: "\<And>u. machineS \<turnstile>\<^sub>T ?start \<longrightarrow>\<^sup>* u \<Longrightarrow> tape_size u = ?n \<and> alphabet_ok Q UNIV UNIV u"
      using successfulL_raw[OF exec[OF h]] by blast
    have ok: "alphabet_ok Q UNIV UNIV ?start" by (rule conjunct2[OF inv[OF reachL.refl]])
    have eq: "((lookupW rows) \<turnstile>\<^sub>T ?start \<longrightarrow>\<^sup>* u) =
              (machineS \<turnstile>\<^sub>T ?start \<longrightarrow>\<^sup>* u)" for u
      by (rule lookup_reachW[OF rows ctl ok])
    have path': "(lookupW rows) \<turnstile>\<^sub>T ?start \<longrightarrow>\<^sup>* z" using path by (simp only: eq)
    have stop': "stepL (lookupW rows) z = None"
      using stop by (simp only: lookup_stepW[OF rows conjunct2[OF inv[OF path]]])
    show ?thesis
      apply (intro exI[where x=z] conjI path' stop' final result allI impI)
      subgoal by (rule conjunct1[OF inv], simp only: eq[symmetric])
      subgoal by (rule conjunct2[OF inv], simp only: eq[symmetric])
      subgoal by (rule reachL_to_halt[OF path' stop'])
      subgoal by (rule reachL_from_halt[OF reachL_to_halt[OF path' stop']])
      done
   qed
   done
qed

text \<open>Give the Unicode parser a finite transition table. Its output still contains
  unresolved references.\<close>
theorem unicode_table:
 "tableComputesW {..1114111} (\<lambda>xs. syntaxBitsL t (parse t xs))"
 by (rule machine_table[OF unicode_LBT])

section \<open>Incremental output from a bounded tree program\<close>

text \<open>A step either returns NilL or pairs a bit with the next state.
Only the current step is charged to the work tape. The length of the
inductively generated trace has no a priori linear bound.\<close>

text \<open>Under the given budget, repeatedly run the same program to emit the
  remaining HTML bits.\<close>

text \<open>Iterate a bounded tree program that returns either a bit and continuation or a
  final leaf.\<close>
inductive streamW ::
  "nat \<Rightarrow> expL \<Rightarrow> datumL \<Rightarrow> bool list \<Rightarrow> bool"
  ("_ \<turnstile>\<^sub>H _ : _ \<Down> _" [51, 51, 51, 51] 50)
  for k p where
  stop:
   "k \<turnstile>\<^sub>E p : s \<Down> NilL \<Longrightarrow>
    k \<turnstile>\<^sub>H p : s \<Down> ([] :: bool list)"
| emit:
   "k \<turnstile>\<^sub>E p : s \<Down> (PairL (wire b) r) \<Longrightarrow>
    k \<turnstile>\<^sub>H p : r \<Down> bs \<Longrightarrow>
    k \<turnstile>\<^sub>H p : s \<Down> (b#bs)"

text \<open>Test the encoded Boolean before choosing which output instruction to execute.\<close>
abbreviation bitGuardW where "bitGuardW \<equiv> (\<lambda>t::tops. t W = Some True)"

text \<open>Emit the bit of the current pair and expose the continuation underneath.\<close>
definition sendW where
 "sendW = SeqS dropL (SeqS (IfS bitGuardW (DoS (EmitS True)) (DoS (EmitS False)))
             (SeqS (IfS bitGuardW (SeqS dropL dropL) SkipS) dropL))"

text \<open>Verify that sending a bit removes its code and leaves the continuation ready for
  the next iteration. Used in streamW_correct.\<close>
lemma sendW_correct:
 assumes fit: "\<parallel>PairL (wire b) r\<parallel> \<le> k"
 shows "k \<turnstile>\<^sub>S sendW : (bank (bitsL (PairL (wire b) r))) \<midarrow> [b] \<rightarrow> (bank (bitsL r))"
proof -
 let ?xs = "bitsL r"
 let ?ys = "bitsL (wire b) @ ?xs"
 have a: "k \<turnstile>\<^sub>A dropL : (True#?ys) \<Down> ?ys" by (rule popL) (use fit in simp)
 have e: "k \<turnstile>\<^sub>S (IfS bitGuardW (DoS (EmitS True)) (DoS (EmitS False))) :
             (bank ?ys) \<midarrow> [b] \<rightarrow> (bank ?ys)"
 proof -
  obtain tail where t: "?ys = b # tail" by (cases b) auto
  show ?thesis unfolding t by (rule emitS_top) (use execS_fits[OF a] in \<open>simp add: t\<close>)
 qed
 have d: "k \<turnstile>\<^sub>A (SeqS (IfS bitGuardW (SeqS dropL dropL) SkipS) dropL) : ?ys \<Down> ?xs"
 proof (cases b)
  case True
  have bound: "Suc (Suc (Suc (length ?xs))) \<le> k" using fit True by simp
  have pair: "k \<turnstile>\<^sub>A (SeqS dropL dropL) : (True#False#False#?xs) \<Down> (False#?xs)"
    by (rule seqL[OF popL popL]) (use bound in simp_all)
  show ?thesis apply (simp only: True wire_eqs bitsL.simps append_Cons append_Nil)
    by (rule seqL[OF execS.yes[OF _ pair] popL]) (use bound in \<open>simp_all add: topsS_def bank_def\<close>)
 next
  case False
  have bound: "Suc (length ?xs) \<le> k" using fit False by simp
  show ?thesis apply (simp only: False wire_eqs bitsL.simps append_Cons append_Nil)
    by (rule seqL[OF execS.no[OF _ execS.skip] popL])
       (use bound in \<open>simp_all add: topsS_def bank_def fitsS_def\<close>)
 qed
 show ?thesis using execS.seq[OF a execS.seq[OF e d]] by (simp add: sendW_def)
qed

text \<open>Compile the bounded step and send loop into one stack program.\<close>
definition streamCodeW where
 "streamCodeW p = SeqS (compileL p) (WhileS bitGuardW (SeqS sendW (compileL p)))"

text \<open>Implement the bounded stream judgement by compiling the step and iterating the send
  program. Used in stream_outputW.\<close>
lemma streamW_correct:
 assumes "k \<turnstile>\<^sub>H p : s \<Down> bs" "widthL p * k \<le> l"
 shows "\<exists>m. l \<turnstile>\<^sub>S (compileL p) : (bank (bitsL s)) \<midarrow> [] \<rightarrow> m \<and>
             l \<turnstile>\<^sub>S (WhileS bitGuardW (SeqS sendW (compileL p))) : m \<midarrow> bs \<rightarrow> (bank [False])"
 using assms(1)
proof (induction rule: streamW.induct)
 case (stop s)
 have a: "l \<turnstile>\<^sub>A (compileL p) : (bitsL s) \<Down> [False]"
   using compileL_correct[OF stop.hyps, where w="[]" and l=l] assms(2) by simp
 show ?case
   by (rule exI[where x="bank [False]"], rule conjI[OF a], rule execS.stop, simp add: topsS_def bank_def)
      (use execS_fits[OF a] in simp)
next
 case (emit s b r bs)
 let ?ys = "bitsL (PairL (wire b) r)"
 let ?loop = "WhileS bitGuardW (SeqS sendW (compileL p))"
 have a: "l \<turnstile>\<^sub>A (compileL p) : (bitsL s) \<Down> ?ys"
   using compileL_correct[OF emit.hyps(1), where w="[]" and l=l] assms(2) by simp
 have e: "l \<turnstile>\<^sub>S sendW : (bank ?ys) \<midarrow> [b] \<rightarrow> (bank (bitsL r))"
   by (rule sendW_correct) (use execS_fits[OF a] in simp)
 obtain m where f: "l \<turnstile>\<^sub>S (compileL p) : (bank (bitsL r)) \<midarrow> [] \<rightarrow> m"
   and g: "l \<turnstile>\<^sub>S ?loop : m \<midarrow> bs \<rightarrow> (bank [False])"
   using emit.IH by blast
 have test: "bitGuardW (topsS (bank ?ys))" by (simp add: topsS_def bank_def)
 have "l \<turnstile>\<^sub>S ?loop : (bank ?ys) \<midarrow> (b#bs) \<rightarrow> (bank [False])"
   using execS.loop[OF test execS.seq[OF e f] g] by simp
 then show ?case using a by blast
qed

text \<open>Use the stack implementation of streaming output as the final stage of a bounded
  computation. Used in commonmark_to_html.\<close>
lemma stream_outputW:
 assumes "k \<turnstile>\<^sub>H p : s \<Down> bs" "widthL p * k \<le> l"
 shows "l \<turnstile>\<^sub>S (SeqS (streamCodeW p) dropL) : (bank (bitsL s)) \<midarrow> bs \<rightarrow> (bank [])"
proof -
 obtain m where a: "l \<turnstile>\<^sub>S (compileL p) : (bank (bitsL s)) \<midarrow> [] \<rightarrow> m"
    and b: "l \<turnstile>\<^sub>S (WhileS bitGuardW (SeqS sendW (compileL p))) : m \<midarrow> bs \<rightarrow> (bank [False])"
   using streamW_correct[OF assms] by blast
 have c: "l \<turnstile>\<^sub>A dropL : [False] \<Down> []" by (rule popL) (use execS_fits[OF b] in simp)
 show ?thesis using execS.seq[OF execS.seq[OF a b] c] by (simp add: streamCodeW_def)
qed

section \<open>CommonMark to HTML\<close>

text \<open>Identify the output word as the prefix code of the entire HTML character list.\<close>
abbreviation htmlBitsW :: "glyphs \<Rightarrow> bool list" where "htmlBitsW xs \<equiv> bitsL (wire xs)"

text \<open>Show that distinct HTML strings cannot share an output code. Equality of machine
  outputs therefore determines the actual HTML.\<close>
lemma htmlBitsW_inj: "inj htmlBitsW"
 unfolding wire_list_def by (rule injI, rule listL_inj[OF inj_wire_nat _ _ bitsL_inj]) auto

text \<open>Require a single bounded streaming program to turn valid document codes into HTML
  bits.\<close>
definition rendererW where
 "rendererW t \<longleftrightarrow> (\<exists>p c. \<forall>d. set (encodeDoc d) \<subseteq> output_cells t \<longrightarrow>
     (let s = outL t (encodeDoc d) in
       (c * \<parallel>s\<parallel>) \<turnstile>\<^sub>H p : s \<Down> (htmlBitsW (render (resolveRefs d)))))"

text \<open>Iterate the renderer step under one common budget. The trace describes the
  remaining output at every recursive call. Used in rendererW_proved.\<close>
lemma executeH:
 assumes step: "\<And>j. jobOKH t j \<Longrightarrow> (k * \<parallel>jobCodeH t j\<parallel>) \<turnstile>\<^sub>E p : (jobCodeH t j) \<Down>
                        (transitionH t (jobStateH j))"
 and bound: "\<forall>s. \<parallel>wire (nextH s)\<parallel> \<le> c * \<parallel>wire s\<parallel>"
 and ok: "jobOKH t j" and trace: "traceH (jobStateH j) = bs"
 and space: "\<And>s. jobStateH j = Some s \<Longrightarrow> capH c s \<le> B"
 and fits: "\<parallel>jobCodeH t j\<parallel> \<le> L" and room: "4 + \<parallel>markerH t\<parallel> + B \<le> L"
 shows "(k * L) \<turnstile>\<^sub>H p : (jobCodeH t j) \<Down> bs"
 using trace ok space fits
proof (induction bs arbitrary: j)
 case Nil
 have r: "jobStateH j = None"
 proof (cases "jobStateH j")
  case (Some s)
  then show ?thesis using Nil.prems(1) next_traceH[of s] by simp
 qed simp
 show ?case by (rule streamW.stop, rule evalL_mono[OF _ mult_le_mono2[OF Nil.prems(4)]])
    (use step[OF Nil.prems(2)] in \<open>simp add: r transitionH_def\<close>)
next
 case (Cons b bs)
 obtain s where s: "jobStateH j = Some s" using Cons.prems(1) by (cases "jobStateH j") auto
 have h: "fst (nextH s) = b" "traceH (snd (nextH s)) = bs"
   using Cons.prems(1) next_traceH[of s] by (simp_all add: s)
 let ?r = "Inr (snd (nextH s)) :: jobH"
 have v: "\<And>u. jobStateH ?r = Some u \<Longrightarrow> capH c u \<le> B"
   by (rule order_trans[OF cap_nextH[OF bound] Cons.prems(3)[OF s]]) simp
 have f: "\<parallel>jobCodeH t ?r\<parallel> \<le> L"
 proof (cases "snd (nextH s)")
  case None then show ?thesis using room by simp
 next
  case (Some u)
  have "capH c u \<le> B" by (rule v) (simp add: Some)
  then show ?thesis using room by (simp add: capH_def Some; arith)
 qed
 have a: "(k * L) \<turnstile>\<^sub>E p : (jobCodeH t j) \<Down> (PairL (wire b) (jobCodeH t ?r))"
    using evalL_mono[OF step[OF Cons.prems(2)] mult_le_mono2[OF Cons.prems(4), of k]]
    by (simp add: transitionH_def s h)
 show ?case by (rule streamW.emit[OF a Cons.IH[OF _ _ v f]]) (simp_all add: h)
qed

text \<open>Construct one bounded stream program for all valid documents using the command plan
  and continuation bound. This discharges the rendering obligation in
  commonmark_to_html.\<close>
theorem rendererW_proved: "rendererW t"
proof -
 obtain p k where step: "\<And>j. jobOKH t j \<Longrightarrow> (k * \<parallel>jobCodeH t j\<parallel>) \<turnstile>\<^sub>E p :
    (jobCodeH t j) \<Down> (transitionH t (jobStateH j))"
    using step_programH[where t=t] by (elim buildsE) blast
 obtain q a where init: "\<And>d. validH t d \<Longrightarrow> (a * \<parallel>inputH t d\<parallel>) \<turnstile>\<^sub>E q :
      (inputH t d) \<Down> (wire (Some (startH d)))"
    using initialH[where t=t] by (elim buildsE) blast
 obtain c where c: "\<forall>s. \<parallel>wire (nextH s)\<parallel> \<le> c * \<parallel>wire s\<parallel>" using next_costH by blast
 let ?r = "(1+c)*a"
 let ?K = "4 + \<parallel>markerH t\<parallel> + ?r"
 show ?thesis unfolding rendererW_def Let_def
 proof (intro exI[where x=p] exI[where x="k*?K"] allI impI)
  fix d assume valid: "validH t d"
  let ?n = "\<parallel>inputH t d\<parallel>"
  have lim: "\<parallel>wire (startH d)\<parallel> \<le> a * ?n"
    using conjunct2[OF evalL_cost[OF init[OF valid]]] by simp
  have cap: "capH c (startH d) \<le> ?r * ?n"
  proof -
   have "capH c (startH d) \<le> (1+c) * \<parallel>wire (startH d)\<parallel>"
     by (simp add: capH_def add_mult_distrib max_def split: if_splits)
   also have "... \<le> (1+c) * (a * ?n)" by (rule mult_le_mono2[OF lim])
   finally show ?thesis by (simp only: mult.assoc)
  qed
  have pos: "1 \<le> ?n" using bitsL_positive[of "inputH t d"] by arith
  have room: "4 + \<parallel>markerH t\<parallel> + ?r * ?n \<le> ?K * ?n"
    using mult_le_mono2[OF pos, of "4 + \<parallel>markerH t\<parallel>"] by (simp only: add_mult_distrib mult_1_right; arith)
  have fit: "?n \<le> ?K * ?n" by (simp add: add_mult_distrib; arith)
  have out: "traceH (jobStateH (Inl d)) = htmlBitsW (render (resolveRefs d))"
    using compiled_correctH[of d] by (cases "compiledH d") simp
  show "(k * ?K * ?n) \<turnstile>\<^sub>H p : (inputH t d) \<Down> (htmlBitsW (render (resolveRefs d)))"
    using executeH[OF step c _ out _ _ room] valid cap fit
    by (simp only: jobOKH.simps jobStateH.simps jobCodeH.simps option.inject mult.assoc) blast
 qed
qed

text \<open>Combine the parser, streaming renderer and finite transition table. The resulting
  one-head machine writes the injective HTML code while using linear work space.\<close>
theorem commonmark_to_html:
 "tableComputesW {..1114111} (\<lambda>xs. htmlBitsW (html t xs))"
proof -
 obtain p c where step: "\<And>d. set (encodeDoc d) \<subseteq> output_cells t \<Longrightarrow>
    (c * \<parallel>outL t (encodeDoc d)\<parallel>) \<turnstile>\<^sub>H p : (outL t (encodeDoc d)) \<Down>
      (htmlBitsW (render (resolveRefs d)))"
    using rendererW_proved[where t=t] unfolding rendererW_def Let_def by blast
 show "tableComputesW {..1114111} (\<lambda>xs. htmlBitsW (html t xs))"
   unfolding html_def
   by (rule machine_table, rule build_pipeline[OF finite_atMost grammar_program[OF finite_atMost, where t=t],
       where d="widthL p * c" and post="SeqS (streamCodeW p) dropL"],
       rule stream_outputW[OF step[OF conjunct1[OF output_linear]]], simp add: mult.assoc)
qed

text \<open>The dependency check covers the entire proof graph, including
auxiliary facts introduced internally by definition packages.\<close>

text \<open>Audit the exported results for premises, hypotheses and proof oracles so the build
  fails if a dependency weakens the main claims.\<close>
ML \<open>
  val _ =
    let
      val endpoints = @{thms builds_activeResultL builds_frontTickL unicode_LBT unicode_table
                             document_bitsW rendererW_proved commonmark_to_html htmlBitsW_inj}
      fun closed th = Thm.nprems_of th = 0 andalso null (Thm.hyps_of th)
    in
      if not (forall closed endpoints) then error "Open CommonMark proof obligation"
      else if not (null (Thm_Deps.all_oracles endpoints)) then
        error "Unexpected proof oracle in the CommonMark transducer theorems"
      else writeln "CommonMark proof audit passed (8 unconditional statements, no proof oracles)"
    end
\<close>

end
