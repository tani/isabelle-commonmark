theory Execute_G
imports Evaluate_G
begin

section \<open>Execution of finite transition tables\<close>

text \<open>A fuel limit bounds the test harness. It does not participate in
  compilation or change the number of tape cells.\<close>
fun advanceG where
 "advanceG d 0 s = s"
| "advanceG d (Suc n) s =
    (case stepL d s of None \<Rightarrow> s | Some u \<Rightarrow> advanceG d n u)"

lemma advanceG_snoc:
 "advanceG d (Suc n) s = (case stepL d (advanceG d n s) of
      None \<Rightarrow> advanceG d n s | Some u \<Rightarrow> u)"
proof (induction n arbitrary: s)
 case 0 then show ?case by (simp split: option.splits)
next
 case (Suc n)
 show ?case
 proof (cases "stepL d s")
   case None then show ?thesis by simp
 next
   case (Some t)
   have move: "advanceG d (Suc m) s = advanceG d m t" for m by (simp add: Some)
   show ?thesis by (simp only: move Suc.IH)
 qed
qed

lemma advanceG_iff:
 "reachL d s t \<longleftrightarrow> (\<exists>n. advanceG d n s = t)"
proof
 assume "reachL d s t"
 then show "\<exists>n. advanceG d n s = t"
 proof (induction rule: reachL.induct)
   case refl then show ?case by (intro exI[where x=0]) simp
 next
   case (extend a u v)
   obtain n where n: "advanceG d n a = u" using extend.IH by blast
   show ?case by (intro exI[where x="Suc n"])
     (simp only: advanceG_snoc n extend.hyps(2) option.case)
 qed
next
 assume "\<exists>n. advanceG d n s = t"
 then obtain n where "t = advanceG d n s" by blast
 show "reachL d s t" by (subst \<open>t = advanceG d n s\<close>, induction n)
   (simp add: reachL.refl, subst advanceG_snoc, auto intro: reachL.extend split: option.splits)
qed

definition readResultG where
 "readResultG d s = (case stepL d s of
    Some _ \<Rightarrow> None | None \<Rightarrow> if control s = ([],AtTop) then Some (result s) else None)"

definition runTableG where
 "runTableG n g x = (let (p,k,rows) = compileTableG g; d = lookupW rows
      in readResultG d (advanceG d n (initialG p k x)))"

theorem runTableG_correct:
 assumes "derivesG g x w"
 shows "\<exists>n. runTableG n g x = Some w"
proof -
 let ?p = "compileG g"
 let ?d = "lookupW (rowsG ?p)"
 obtain z where run: "reachL ?d (initialG ?p (widthG g) x) z"
    and halt: "stepL ?d z = None" "control z = ([],AtTop)" "result z = w"
   using compileTableG_correct[OF assms] by blast
 obtain n where n: "advanceG ?d n (initialG ?p (widthG g) x) = z"
   using run unfolding advanceG_iff by blast
 show ?thesis by (intro exI[where x=n])
   (simp add: runTableG_def compileTableG_def Let_def n readResultG_def halt)
qed

theorem runTableG_unique:
 assumes a: "derivesG g x w" and b: "runTableG n g x = Some v"
 shows "v = w"
proof -
 let ?p = "compileG g"
 let ?d = "lookupW (rowsG ?p)"
 let ?s = "initialG ?p (widthG g) x"
 let ?u = "advanceG ?d n ?s"
 obtain z where z: "reachL ?d ?s z" "stepL ?d z = None" "result z = w"
   using compileTableG_correct[OF a] by blast
 have path: "reachL ?d ?s ?u" unfolding advanceG_iff by blast
 have halt: "stepL ?d ?u = None" "result ?u = v" using b
   by (auto simp: runTableG_def compileTableG_def Let_def readResultG_def
       split: option.splits if_splits)
 have "?u = z" by (rule reachL_from_halt[OF reachL_to_halt[OF z(1,2) path] halt(1)])
 then show ?thesis using z(3) halt(2) by simp
qed

text \<open>Evaluate rows on demand for larger programs. The same initial
  configuration is used by the finite table runner.\<close>
definition runLocalG where
 "runLocalG n g x =
    readResultG machineS (advanceG machineS n (initialG (compileG g) (widthG g) x))"

theorem runLocalG_eq_table:
 "runLocalG n g x = runTableG n g x"
proof -
 let ?p = "compileG g"
 let ?s = "initialG ?p (widthG g) x"
 let ?d = "lookupW (rowsG ?p)"
 let ?Q = "stackStates (statesS ?p)"
 have ok: "alphabet_ok ?Q UNIV UNIV ?s" by (simp add: initialG_def)
 have ctl: "finite_control ?Q UNIV UNIV machineS" by (rule stack_finite[OF controlS_finite])
 have eq: "stepL machineS (advanceG machineS m ?s) = stepL ?d (advanceG machineS m ?s)" for m
 proof -
   let ?u = "advanceG machineS m ?s"
   have path: "reachL machineS ?s ?u" unfolding advanceG_iff by blast
   have a: "alphabet_ok ?Q UNIV UNIV ?u" by (rule local_alphabet_invariant[OF path ctl ok])
   show ?thesis
   proof (cases ?u)
     case (Conf q l r out)
     have q: "q \<in> ?Q" using a Conf by simp
     show ?thesis unfolding Conf by (cases r) (simp_all add: rowsG_correct[OF q])
   qed
 qed
 have same: "advanceG ?d n ?s = advanceG machineS n ?s"
   by (induction n) (simp, simp only: advanceG_snoc eq)
 show ?thesis unfolding runLocalG_def runTableG_def compileTableG_def
   by (simp only: Let_def case_prod_conv same readResultG_def eq)
qed

theorem runLocalG_correct:
 "derivesG g x w \<Longrightarrow> \<exists>n. runLocalG n g x = Some w"
 unfolding runLocalG_eq_table by (rule runTableG_correct)

text \<open>An identity stream consumes a list of encoded Booleans.\<close>
lemma identityStreamG:
 "derivesG (StreamG IdL 1) (listL wire bs) bs"
proof -
 have "k \<turnstile>\<^sub>H IdL : (listL wire bs) \<Down> bs" if "\<parallel>listL wire bs\<parallel> \<le> k" for k
   using that by (induction bs) (auto intro: streamW.stop[OF evalL.id] streamW.emit[OF evalL.id])
 then show ?thesis by (intro derivesG.stream) simp
qed

theorem evaluateG_to_table:
 "evaluateG g m x = Some w \<Longrightarrow> \<exists>n. runTableG n g x = Some w"
 by (rule runTableG_correct[OF evaluateG_sound])

definition checkStreamG where
 "checkStreamG b = (let g = StreamG IdL 1; x = listL wire [b] in
     evaluateG g 1 x = None \<and> evaluateG g 10 x = Some [b] \<and>
     evaluateG (PassG IdL 0 DrainG) 10 x = None \<and>
     runLocalG 0 g x = None \<and> runLocalG 500 g x = evaluateG g 10 x \<and>
     runTableG 500 g x = evaluateG g 10 x)"

ML \<open>
  val _ = if List.all @{code checkStreamG} [false,true] then ()
          else error "Compiled stream returned a different bit"
\<close>

export_code runTableG runLocalG checking SML

end
