theory LBATG_Transducer
  imports Composition_G
begin

section \<open>Finite transition tables for attributed grammars\<close>

text \<open>The source representation applies a fixed code to each letter.
  In particular, it cannot perform a computation on the whole input word.
  The control set, rows, program and linear coefficient precede the input
  quantifier. Every reachable configuration leads to the same final one.\<close>

text \<open>Specify linear tape length, initialization, termination and output for a table
  computing a word function.\<close>
definition tableComputesG where
 "tableComputesG S e F \<longleftrightarrow> (\<exists>Q rows p K.
     finite_control Q UNIV UNIV (lookupW rows) \<and>
     (\<forall>xs. set xs \<subseteq> S \<longrightarrow>
       (let bs = bitsL (listL e xs); n = Suc (K * Suc (length xs));
            start = Conf ([p::progS],AtTop) []
              (markFirst True (map bitColumn bs @ replicate (n - length bs) blankColumn)) []
        in length bs < n \<and>
           (\<exists>z. (lookupW rows) \<turnstile>\<^sub>T start \<longrightarrow>\<^sup>* z \<and> stepL (lookupW rows) z = None \<and>
                control z = ([],AtTop) \<and> result z = F xs \<and>
                (\<forall>u. (lookupW rows) \<turnstile>\<^sub>T start \<longrightarrow>\<^sup>* u \<longrightarrow>
                    tape_size u = n \<and> alphabet_ok Q UNIV UNIV u \<and>
                    (lookupW rows) \<turnstile>\<^sub>T u \<longrightarrow>\<^sup>* z \<and> (stepL (lookupW rows) u = None \<longrightarrow> u=z))))))"

lemma table_from_rows:
 assumes ctl: "finite_control Q UNIV UNIV machineS"
 and rows: "set rows = finite_table Q UNIV machineS"
 and exec: "\<And>xs. set xs \<subseteq> S \<Longrightarrow> successfulL Q p (K * Suc (length xs))
                         (bitsL (listL e xs)) (F xs)"
 shows "tableComputesG S e F"
proof -
 have control: "finite_control Q UNIV UNIV (lookupW rows)"
   using ctl unfolding finite_control_def by (simp add: lookup_tableW[OF rows])
 have step: "stepL (lookupW rows) s = stepL machineS s" if good: "alphabet_ok Q UNIV UNIV s" for s
 proof (cases s)
   case (Conf q l r out)
   have q: "q \<in> Q" using good Conf by simp
   show ?thesis unfolding Conf by (cases r) (simp_all add: lookup_tableW[OF rows q])
 qed
 show ?thesis
   unfolding tableComputesG_def Let_def
   apply (intro exI[where x=Q] exI[where x=rows] exI[where x=p] exI[where x=K]
                conjI control allI impI)
   subgoal for xs using exec[of xs] unfolding successfulL_def Let_def by simp
   subgoal premises h for xs
   proof -
    let ?k = "K * Suc (length xs)"
    let ?n = "Suc ?k"
    let ?bs = "bitsL (listL e xs)"
    let ?start = "Conf ([p],AtTop) [] (markFirst True
        (map bitColumn ?bs @ replicate (?n - length ?bs) blankColumn)) ([] :: bool list)"
    obtain z where path: "machineS \<turnstile>\<^sub>T ?start \<longrightarrow>\<^sup>* z" and stop: "stepL machineS z = None"
       and final: "control z = ([],AtTop)" and result: "result z = F xs"
       and inv: "\<And>u. machineS \<turnstile>\<^sub>T ?start \<longrightarrow>\<^sup>* u \<Longrightarrow> tape_size u = ?n \<and> alphabet_ok Q UNIV UNIV u"
      using successfulL_raw[OF exec[OF h]] by blast
    have ok: "alphabet_ok Q UNIV UNIV ?start" by (rule conjunct2[OF inv[OF reachL.refl]])
    have eq: "((lookupW rows) \<turnstile>\<^sub>T ?start \<longrightarrow>\<^sup>* u) =
              (machineS \<turnstile>\<^sub>T ?start \<longrightarrow>\<^sup>* u)" for u
      apply (rule iffI)
      subgoal by (erule transfer_runW[OF _ control ok], rule step, assumption)
      subgoal by (erule transfer_runW[OF _ ctl ok], rule sym, rule step, assumption)
      done
    have path': "(lookupW rows) \<turnstile>\<^sub>T ?start \<longrightarrow>\<^sup>* z" using path by (simp only: eq)
    have stop': "stepL (lookupW rows) z = None"
      using stop by (simp only: step[OF conjunct2[OF inv[OF path]]])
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

text \<open>A finite alphabet bounds the cost of each letter. The extra
  unit pays for a pairing node or the final leaf of the source list.\<close>
definition letterWidthG where
 "letterWidthG S e = Max (insert 0 ((\<lambda>x. \<parallel>e x\<parallel>) ` S))"

lemma source_boundG:
 assumes fin: "finite S" and dom: "set xs \<subseteq> S"
 shows "\<parallel>listL e xs\<parallel> \<le> Suc (letterWidthG S e) * Suc (length xs)"
proof -
 have letter: "\<parallel>e x\<parallel> \<le> letterWidthG S e" if "x \<in> set xs" for x
   unfolding letterWidthG_def by (rule Max_ge) (use fin dom that in auto)
 have "\<parallel>listL e xs\<parallel> \<le> Suc (Suc (letterWidthG S e) * length xs)"
   by (rule listL_upper[OF letter])
 then show ?thesis by (simp; arith)
qed

theorem LBATG_to_LBT:
 assumes fin: "finite S"
     and spec: "realizesG (\<lambda>xs. set xs \<subseteq> S) (listL e) g F"
 shows "tableComputesG S e F"
proof (rule table_from_rows[OF stack_finite[OF controlS_finite] rowsG_set,
          where p="compileG g" and K="widthG g * Suc (letterWidthG S e)"])
 fix xs assume dom: "set xs \<subseteq> S"
 have run: "derivesG g (listL e xs) (F xs)" using spec dom unfolding realizesG_def by blast
 show "successfulL (stackStates (statesS (compileG g))) (compileG g)
    (widthG g * Suc (letterWidthG S e) * Suc (length xs)) (bitsL (listL e xs)) (F xs)"
   unfolding mult.assoc
   by (rule conjunct2[OF execS_correct], rule compileG_correct[OF run],
       rule mult_le_mono2[OF source_boundG[OF fin dom]])
qed

end
