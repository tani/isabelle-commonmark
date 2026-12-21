theory Transition_Table
imports LBATG
begin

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

text \<open>Lookup agrees with the transition function on the finite control.
  During induction the remaining rows need only contain the requested entry.\<close>
lemma lookup_tableW:
 assumes "set rs = finite_table Q UNIV d" "q \<in> Q"
 shows "lookupW rs q a = d q a"
proof -
 have "set rs \<subseteq> finite_table Q UNIV d" "(q,a,d q a) \<in> set rs"
   using assms by (auto simp: finite_table_def)
 then show ?thesis
 proof (induction rs)
   case Nil then show ?case by simp
 next
   case (Cons r rs)
   obtain p b i where r: "r = (p,b,i)" by (cases r) auto
   have i: "i = d p b" using Cons.prems(1) by (auto simp: r finite_table_def)
   show ?case using Cons.prems Cons.IH by (auto simp: r i)
 qed
qed

text \<open>Transfer a run whenever two transition functions agree on the invariant
  of the source machine. Apply this once in each direction for table lookup.\<close>
lemma transfer_runW:
 assumes path: "d \<turnstile>\<^sub>T s \<longrightarrow>\<^sup>* u"
 and ctl: "finite_control Q UNIV UNIV d" and ok: "alphabet_ok Q UNIV UNIV s"
 and step: "\<And>v. alphabet_ok Q UNIV UNIV v \<Longrightarrow> stepL d v = stepL e v"
 shows "e \<turnstile>\<^sub>T s \<longrightarrow>\<^sup>* u"
 using path ok
proof (induction rule: reachL.induct)
 case refl show ?case by (rule reachL.refl)
next
 case (extend a u v)
 have eq: "stepL d u = stepL e u"
   by (rule step[OF local_alphabet_invariant[OF extend.hyps(1) ctl extend.prems]])
 show ?case by (rule reachL.extend[OF extend.IH[OF extend.prems]])
   (use extend.hyps(2) eq in simp)
qed

section \<open>Constructive enumeration of the compiled control\<close>

primrec positionsG :: "progS \<Rightarrow> progS list \<Rightarrow> progS list list" where
 "positionsG SkipS ks = [SkipS#ks]"
| "positionsG (DoS a) ks = [DoS a#ks]"
| "positionsG (SeqS p q) ks =
      (SeqS p q#ks) # (positionsG p (q#ks) @ positionsG q ks)"
| "positionsG (IfS g p q) ks =
      (IfS g p q#ks) # (positionsG p ks @ positionsG q ks)"
| "positionsG (WhileS g p) ks =
      (WhileS g p#ks) # positionsG p (WhileS g p#ks)"

lemma positionsG_set: "set (positionsG p ks) = positionsS p ks"
 by (induction p arbitrary: ks) simp_all

definition phasesG where
 "phasesG = [AtTop,ReturnLeft] @
     map (case_prod ShiftRight) Enum.enum @ map SeekBlank Enum.enum @
     map (case_prod CarryLeft) Enum.enum @ map (case_prod SetLeft) Enum.enum"

lemma phasesG_set: "set phasesG = UNIV"
 by (rule set_eqI, rename_tac a, case_tac a)
    (auto simp: phasesG_def image_iff UNIV_enum[symmetric])

definition controlsG where
 "controlsG p = List.product ([] # positionsG p []) phasesG"

lemma controlsG_set: "set (controlsG p) = stackStates (statesS p)"
 by (auto simp: image_iff controlsG_def positionsG_set phasesG_set statesS_def stackStates_def)

definition rowsG where
 "rowsG p = map (\<lambda>(q,a). (q,a,machineS q a))
              (List.product (controlsG p) Enum.enum)"

theorem rowsG_set:
 "set (rowsG p) = finite_table (stackStates (statesS p)) UNIV machineS"
 by (auto simp: rowsG_def controlsG_set UNIV_enum[symmetric] finite_table_def image_iff)

theorem rowsG_correct:
 "q \<in> stackStates (statesS p) \<Longrightarrow> lookupW (rowsG p) q a = machineS q a"
 by (rule lookup_tableW[OF rowsG_set])

text \<open>The program, coefficient and table depend only on the grammar.
  The initial work tape contains the inherited prefix code and blank padding.\<close>
definition compileTableG where
 "compileTableG g = (compileG g, widthG g, rowsG (compileG g))"

definition initialG where
 "initialG p k x = stackConfig (k * \<parallel>x\<parallel>) [p] (bank (bitsL x)) []"

theorem compileTableG_correct:
 assumes h: "derivesG g x w"
 defines "p \<equiv> compileG g" and "s \<equiv> initialG (compileG g) (widthG g) x"
 shows "\<exists>z. reachL (lookupW (rowsG p)) s z \<and> stepL (lookupW (rowsG p)) z = None \<and>
          control z = ([],AtTop) \<and> result z = w \<and> tape_size z = Suc (widthG g * \<parallel>x\<parallel>)"
proof -
 let ?Q = "stackStates (statesS p)"
 have ok: "alphabet_ok ?Q UNIV UNIV s" by (simp add: s_def p_def initialG_def)
 have ctl: "finite_control ?Q UNIV UNIV machineS" by (rule stack_finite[OF controlS_finite])
 have eq: "stepL machineS u = stepL (lookupW (rowsG p)) u"
   if a: "alphabet_ok ?Q UNIV UNIV u" for u
 proof (cases u)
   case (Conf q l r out)
   have q: "q \<in> ?Q" using a Conf by simp
   show ?thesis unfolding Conf by (cases r) (simp_all add: rowsG_correct[OF q])
 qed
 obtain z where path: "reachL machineS s z" and halt: "stepL machineS z = None"
    and final: "control z = ([],AtTop)" "result z = w"
   using conjunct2[OF execS_correct[OF compileG_correct[OF h order_refl]]]
   unfolding successfulL_def Let_def s_def p_def initialG_def by blast
 have run: "reachL (lookupW (rowsG p)) s z" by (rule transfer_runW[OF path ctl ok eq])
 have stop: "stepL (lookupW (rowsG p)) z = None"
   using eq[OF local_alphabet_invariant[OF path ctl ok]] halt by simp
 have size: "tape_size z = Suc (widthG g * \<parallel>x\<parallel>)"
   using tape_invariant[OF path] by (simp add: s_def initialG_def stackConfig_def)
 show ?thesis using run stop final size by blast
qed

export_code compileTableG initialG lookupW stepL checking SML

end
