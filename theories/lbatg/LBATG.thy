theory LBATG
  imports CommonMark_Local.CommonMark_Classical
begin

section \<open>A linear attributed grammar in tail-call normal form\<close>

text \<open>Nonterminal names, inherited letters and synthesized letters are opaque
  literals. A production can test its name or focus, stop, or tail-call a
  nonterminal with a replacement letter, a direction and at most one emission.
  The two inherited lists form a zipper. Neither continuation nor tape can be copied.\<close>
datatype ('q,'a,'b) productionG =
    StopG
  | CallG 'q 'a motion "'b option"
  | NameG 'q "('q,'a,'b) productionG" "('q,'a,'b) productionG"
  | ReadG 'a "('q,'a,'b) productionG" "('q,'a,'b) productionG"
  | GuardG 'q 'a "('q,'a,'b) productionG" "('q,'a,'b) productionG"

text \<open>Resolve guarded choice on the two visible attributes.\<close>
fun selectG where
 "selectG StopG q a = None"
| "selectG (CallG p b m o') q a = Some (p,b,m,o')"
| "selectG (NameG p l r) q a = selectG (if q=p then l else r) q a"
| "selectG (ReadG b l r) q a = selectG (if a=b then l else r) q a"
| "selectG (GuardG p b l r) q a = selectG (if q=p \<and> a=b then l else r) q a"

text \<open>Emissions accumulate in reverse order. No production can inspect the output.\<close>
definition pushG where "pushG y w = (case y of None \<Rightarrow> w | Some x \<Rightarrow> x#w)"

text \<open>One derivation step. Each rule uses the two inherited lists linearly.
  Moving through an endpoint is blocked, including the corresponding emission.\<close>
inductive rewriteG for g where
 stay: "selectG g q a = Some (p,b,Stay,y) \<Longrightarrow>
   rewriteG g (Conf q l (a#r) w) (Conf p l (b#r) (pushG y w))"
| left: "selectG g q a = Some (p,b,MoveLeft,y) \<Longrightarrow>
   rewriteG g (Conf q (c#l) (a#r) w) (Conf p l (c#b#r) (pushG y w))"
| right: "selectG g q a = Some (p,b,MoveRight,y) \<Longrightarrow>
   rewriteG g (Conf q l (a#c#r) w) (Conf p (b#l) (c#r) (pushG y w))"

text \<open>Finite derivations give the grammar its operational semantics.\<close>
abbreviation derivesG where "derivesG g \<equiv> (rewriteG g)\<^sup>*\<^sup>*"

section \<open>Resource typing\<close>

text \<open>The environment fixes the finite nonterminals and both alphabets.
  Every branch is checked, including shadowed branches. Both alternatives
  reuse the same cell budget because only one is taken.\<close>
fun checksG where
 "checksG Q A B StopG = True"
| "checksG Q A B (CallG p b m y) = (p \<in> Q \<and> b \<in> A \<and> set_option y \<subseteq> B)"
| "checksG Q A B (NameG p l r) = (p \<in> Q \<and> checksG Q A B l \<and> checksG Q A B r)"
| "checksG Q A B (ReadG a l r) = (a \<in> A \<and> checksG Q A B l \<and> checksG Q A B r)"
| "checksG Q A B (GuardG p a l r) = (p \<in> Q \<and> a \<in> A \<and> checksG Q A B l \<and> checksG Q A B r)"

text \<open>The affine resource index is a coefficient and a fixed overhead.
  The type of a sentential form accounts for all inherited cells.\<close>
definition fitsG where
 "fitsG Q A B k c n s \<longleftrightarrow> alphabet_ok Q A B s \<and> tape_size s \<le> k*n+c"

text \<open>Well-typed production trees contain only legal successor literals.\<close>
lemma selectG_safe:
 "checksG Q A B g \<Longrightarrow> selectG g q a = Some (p,b,m,y) \<Longrightarrow>
  p \<in> Q \<and> b \<in> A \<and> set_option y \<subseteq> B"
 by (induction g) (auto split: if_splits)

text \<open>Subject reduction is independent of compilation and termination.\<close>
theorem resource_preservation:
 assumes "checksG Q A B g" "derivesG g s t" "fitsG Q A B k c n s"
 shows "fitsG Q A B k c n t"
 using assms(2,3)
proof (induction rule: rtranclp_induct)
 case base then show ?case .
next
 case (step u v)
 from step.hyps(2) step.IH[OF assms(3)] show ?case
   by (cases rule: rewriteG.cases)
      (auto simp: fitsG_def pushG_def dest: selectG_safe[OF assms(1)] split: option.splits)
qed

section \<open>Compilation and quotation\<close>

text \<open>Compile a decision tree to a local transition. The environment
  restricts the required table to a finite product.\<close>
definition lowerG where
 "lowerG g q a = map_option (\<lambda>(p,b,m,y). Write p b m y) (selectG g q a)"

text \<open>Compilation preserves closure of control and alphabets.\<close>
lemma lowerG_finite:
 assumes "finite Q" "finite A" "finite B" "checksG Q A B g"
 shows "finite_control Q A B (lowerG g)"
 using assms unfolding finite_control_def lowerG_def
 by (auto split: option.splits prod.splits dest: selectG_safe[OF assms(4)])

text \<open>Local bisimulation includes blocked moves in both directions.\<close>
lemma rewriteG_iff:
 "rewriteG g s t \<longleftrightarrow> stepL (lowerG g) s = Some t"
proof
 assume "rewriteG g s t"
 then show "stepL (lowerG g) s = Some t"
   by cases (auto simp: lowerG_def Let_def pushG_def[symmetric] split: option.splits)
next
 assume h: "stepL (lowerG g) s = Some t"
 show "rewriteG g s t"
 proof (cases s)
   case (Conf q l r w)
   then show ?thesis using h
     by (cases r; auto simp: lowerG_def Let_def pushG_def[symmetric] split: option.splits prod.splits motion.splits list.splits if_splits
          intro: rewriteG.intros; metis list.exhaust rewriteG.right)
 qed
qed

text \<open>Finite grammar derivations and machine runs have identical endpoints.\<close>
theorem lowerG_correct:
 "derivesG g s t \<longleftrightarrow> reachL (lowerG g) s t"
proof
 assume "derivesG g s t"
 then show "reachL (lowerG g) s t"
   by (induction rule: rtranclp_induct) (auto simp: rewriteG_iff intro: reachL.intros)
next
 assume "reachL (lowerG g) s t"
 then show "derivesG g s t"
   by (induction rule: reachL.induct) (auto intro: rtranclp.rtrancl_into_rtrancl rewriteG_iff[THEN iffD2])
qed

text \<open>Execute exactly n rewrites on a concrete grammar. Equality on the
  two sorts of literals is the only observation used by a decision tree.\<close>
primrec advanceG where
 "advanceG g 0 s = Some s"
| "advanceG g (Suc n) s = Option.bind (advanceG g n s) (stepL (lowerG g))"

text \<open>Finite execution is both sound and complete for the derivation
  relation. No fuel bound on all inputs is postulated.\<close>
theorem advanceG_iff:
 "derivesG g s t \<longleftrightarrow> (\<exists>n. advanceG g n s = Some t)"
proof
 assume "derivesG g s t"
 then show "\<exists>n. advanceG g n s = Some t"
 proof (induction rule: rtranclp_induct)
   case base show ?case by (rule exI[of _ 0]) simp
 next
   case (step u v)
   obtain n where "advanceG g n s = Some u" using step.IH by blast
   then show ?case using step.hyps(2) by (intro exI[where x="Suc n"]) (simp add: rewriteG_iff)
 qed
next
 assume "\<exists>n. advanceG g n s = Some t"
 then obtain n where "advanceG g n s = Some t" by blast
 then show "derivesG g s t"
   unfolding lowerG_correct
   by (induction n arbitrary: t) (auto simp: bind_eq_Some_conv intro: reachL.intros)
qed

text \<open>A two-cell example writes a bit while transferring the focus
  to its right neighbour. The next rule is a stop.\<close>
lemma exampleG:
 "advanceG (GuardG (0::nat) True (CallG 1 False MoveRight (Some True)) StopG)
    1 (Conf 0 [] [True,True] []) = Some (Conf 1 [False] [True] [True])"
 by (simp add: lowerG_def Let_def)

text \<open>Translate an instruction to a tail call, retaining absence as a stop.\<close>
fun actionG where
 "actionG None = StopG"
| "actionG (Some (Write p b m y)) = CallG p b m y"

text \<open>Factor an ordered table into nested attribute tests. Only the selected
  branch runs. In particular, an explicit stop shadows later matches.\<close>
fun quoteG where
 "quoteG [] = StopG"
| "quoteG ((q,a,i)#rs) =
    GuardG q a (actionG i) (quoteG rs)"

text \<open>The decision tree preserves lookup, even for tables with duplicate keys.\<close>
lemma quote_lookupG:
 "lowerG (quoteG rs) = lookupW rs"
proof (induction rs)
 case Nil show ?case by (intro ext) (simp add: lowerG_def)
next
 case (Cons row rs)
 obtain p b i where row: "row = (p,b,i)" by (cases row) auto
 have act: "lowerG (actionG i) q a = i" for q a
 proof (cases i)
   case None then show ?thesis by (simp add: lowerG_def)
 next
   case (Some v) then show ?thesis by (cases v) (simp add: lowerG_def)
 qed
 show ?case
   using Cons.IH act unfolding lowerG_def
   by (intro ext) (auto simp: row fun_eq_iff split: if_splits)
qed

text \<open>All literals in the quotation of a closed table are well sorted.\<close>
lemma quote_checksG:
 assumes ctl: "finite_control Q A B d" and rows: "set rs \<subseteq> finite_table Q A d"
 shows "checksG Q A B (quoteG rs)"
 using rows
proof (induction rs)
 case Nil then show ?case by simp
next
 case (Cons row rs)
 obtain q a i where row: "row = (q,a,i)" by (cases row) auto
 have key: "q \<in> Q" "a \<in> A" "d q a = i" using Cons.prems by (auto simp: row finite_table_def)
 have tail: "checksG Q A B (quoteG rs)" using Cons by auto
 have "checksG Q A B (actionG i)"
 proof (cases i)
   case None then show ?thesis by simp
 next
   case (Some op)
   obtain p b m y where op: "op = Write p b m y" by (cases op)
   have h: "d q a = Some (Write p b m y)" using key Some op by simp
   have "p \<in> Q \<and> b \<in> A \<and> (case y of None \<Rightarrow> True | Some z \<Rightarrow> z \<in> B)"
     using ctl key(1,2) h unfolding finite_control_def by blast
   then show ?thesis by (cases y) (simp_all add: Some op)
 qed
 then show ?case using key tail by (simp add: row Let_def)
qed

text \<open>Represent the finite part of an arbitrary transition function by a list.
  The list order is immaterial because all entries for a key agree.\<close>
lemma rows_agreeG:
 assumes rows: "set rs = finite_table Q A d" and key: "q \<in> Q" "a \<in> A"
 shows "lookupW rs q a = d q a"
proof -
 have "set rs \<subseteq> finite_table Q A d" "(q,a,d q a) \<in> set rs"
   using rows key by (auto simp: finite_table_def)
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

text \<open>Agreement on visible attributes suffices for all legal configurations,
  including those blocked by a work-tape boundary.\<close>
lemma same_stepG:
 assumes eq: "\<And>q a. q \<in> Q \<Longrightarrow> a \<in> A \<Longrightarrow> d q a = e q a"
 and ok: "alphabet_ok Q A B s"
 shows "stepL d s = stepL e s"
proof (cases s)
 case (Conf q l r w)
 show ?thesis
 proof (cases r)
   case Nil then show ?thesis by (simp add: Conf)
 next
   case (Cons a t)
   have "d q a = e q a" using ok by (intro eq) (simp_all add: Conf Cons)
   then show ?thesis by (simp add: Conf Cons)
 qed
qed

text \<open>Transport runs over an arbitrary finite alphabet, preserving all
  configurations rather than only the final string.\<close>
lemma transferG:
 assumes path: "reachL d s t" and ctl: "finite_control Q A B d"
 and ok: "alphabet_ok Q A B s"
 and eq: "\<And>q a. q \<in> Q \<Longrightarrow> a \<in> A \<Longrightarrow> d q a = e q a"
 shows "reachL e s t"
 using path ok
proof (induction rule: reachL.induct)
 case refl show ?case by (rule reachL.refl)
next
 case (extend a u v)
 have "stepL d u = stepL e u" by (rule same_stepG[OF eq local_alphabet_invariant[OF extend.hyps(1) ctl extend.prems]])
 then show ?case using extend.hyps(2) extend.IH[OF extend.prems] by (metis reachL.extend)
qed

text \<open>A representation preserves choice on all well-sorted keys. Both
  operational semantics are closed over the same alphabets.\<close>
definition representsG where
 "representsG Q A B g d \<longleftrightarrow>
    finite_control Q A B d \<and> checksG Q A B g \<and>
    (\<forall>q\<in>Q. \<forall>a\<in>A. lowerG g q a = d q a)"

text \<open>Soundness for any finite environment. Structural compilation does
  not depend on a proof of termination or a particular input.\<close>
theorem LBATG_sound:
 "finite Q \<Longrightarrow> finite A \<Longrightarrow> finite B \<Longrightarrow> checksG Q A B g \<Longrightarrow>
  representsG Q A B g (lowerG g)"
 unfolding representsG_def by (blast intro: lowerG_finite)

text \<open>Completeness constructs one finite decision tree for every closed
  machine, independent of the input word and the affine space bound.\<close>
theorem LBATG_complete:
 assumes ctl: "finite_control Q A B d"
 shows "\<exists>g. representsG Q A B g d"
proof -
 obtain rs where tab: "set rs = finite_table Q A d"
   using finite_list[OF local_table_finite[OF ctl]] by blast
 show ?thesis
   by (intro exI[of _ "quoteG rs"], unfold representsG_def,
       intro conjI ctl quote_checksG[OF ctl tab[THEN equalityD1]] ballI)
      (simp add: quote_lookupG rows_agreeG[OF tab])
qed

text \<open>Full operational equivalence, including the absence of successors.\<close>
theorem LBATG_simulation:
 assumes rep: "representsG Q A B g d" and ok: "alphabet_ok Q A B s"
 shows "derivesG g s t \<longleftrightarrow> reachL d s t"
       "rewriteG g s t \<longleftrightarrow> stepL d s = Some t"
proof -
 have ctl: "finite_control Q A B d" and chk: "checksG Q A B g"
   and eq: "\<And>q a. q \<in> Q \<Longrightarrow> a \<in> A \<Longrightarrow> lowerG g q a = d q a"
   using rep unfolding representsG_def by blast+
 have c: "finite_control Q A B (lowerG g)"
   using ctl chk unfolding finite_control_def by (metis lowerG_finite finite_control_def)
 show "derivesG g s t \<longleftrightarrow> reachL d s t"
   unfolding lowerG_correct
   apply (rule iffI)
   subgoal by (erule transferG[OF _ c ok], rule eq, assumption+)
   subgoal by (erule transferG[OF _ ctl ok], rule sym, rule eq, assumption+)
   done
 show "rewriteG g s t \<longleftrightarrow> stepL d s = Some t"
   by (simp only: rewriteG_iff same_stepG[OF eq ok])
qed

section \<open>Word transductions with a fixed external encoding\<close>

text \<open>The ABI of the existing single-head theorem uses opaque program labels,
  a finite column alphabet (four optional bits and a marker) and output bits.
  The grammar can only compare labels and columns for equality.\<close>
type_synonym bodyG = "(progS list \<times> stackPhase, stackCell, bool) productionG"

text \<open>One start symbol, a constant space coefficient and a closed grammar.
  The factor is fixed before the input is known.\<close>
datatype grammarG = GrammarG progS nat bodyG

text \<open>Reconstruct the input word with the same end marker and padding as the
  transducer interface. An undersized tape fails the typing condition below.\<close>
definition startG where
 "startG S p k xs =
   (let bs = sourceBitsL S xs; n = Suc (k * Suc (length xs))
    in Conf ([p::progS],AtTop) []
      (markFirst True (map bitColumn bs @ replicate (n - length bs) blankColumn)) ([]::bool list))"

text \<open>Structural typing and a single input-capacity obligation. Neither
  reachability nor output correctness is a premise of this judgement.\<close>
fun typedG where
 "typedG S Q (GrammarG p k g) =
  (finite Q \<and> ([p],AtTop) \<in> Q \<and> checksG Q UNIV UNIV g \<and>
   (\<forall>xs. set xs \<subseteq> S \<longrightarrow> length (sourceBitsL S xs) < Suc (k * Suc (length xs))))"

text \<open>A finite sufficient check for the capacity obligation. The
  maximum code width is calculated over the alphabet, not over input words.\<close>
lemma type_introG:
 assumes "finite S" "finite Q" "([p],AtTop) \<in> Q" "checksG Q UNIV UNIV g"
 and width: "Suc (symbol_widthL S) \<le> k"
 shows "typedG S Q (GrammarG p k g)"
proof -
 have room: "length (sourceBitsL S xs) \<le> k * Suc (length xs)" if "set xs \<subseteq> S" for xs
   by (rule order_trans[OF source_lengthL[OF assms(1) that] mult_le_mono1[OF width]])
 show ?thesis using room assms by (auto simp: less_Suc_eq_le)
qed

text \<open>A terminal derivation synthesizes the output in the designated
  accepting state. The judgement does not require a resource certificate.\<close>
fun yieldsG where
 "yieldsG S (GrammarG p k g) xs w =
    (\<exists>z. derivesG g (startG S p k xs) z \<and> (\<nexists>v. rewriteG g z v) \<and>
         control z = ([],AtTop) \<and> result z = w)"

text \<open>Represent a total function on the source alphabet. Totality is a
  separate semantic requirement since a resource-safe computation may loop.\<close>
definition computesG where
 "computesG S G F \<longleftrightarrow> (\<exists>Q. typedG S Q G) \<and>
    (\<forall>xs. set xs \<subseteq> S \<longrightarrow> yieldsG S G xs (F xs))"

text \<open>Marking the first cell preserves tape length.\<close>
lemma mark_sizeG: "length (markFirst b l) = length l"
 by (induction l arbitrary: b) simp_all

text \<open>All intermediate forms, including prefixes of infinite derivations,
  use at most one plus the coefficient times the successor of input length.\<close>
theorem typed_spaceG:
 assumes ty: "typedG S Q (GrammarG p k g)" and src: "set xs \<subseteq> S"
 and path: "derivesG g (startG S p k xs) u"
 shows "fitsG Q UNIV UNIV k (Suc k) (length xs) u"
proof -
 have chk: "checksG Q UNIV UNIV g" and entry: "([p],AtTop) \<in> Q"
   and len: "length (sourceBitsL S xs) < Suc (k * Suc (length xs))"
   using ty src by auto
 show ?thesis
   by (rule resource_preservation[OF chk path])
      (insert len, simp add: fitsG_def startG_def Let_def mark_sizeG entry; (arith)?)
qed

text \<open>A machine acceptance condition with the initial configuration factored
  out. The size, convergence and uniqueness clauses are part of tableComputesW.\<close>
definition acceptsG where
 "acceptsG Q d s n w \<longleftrightarrow>
   (\<exists>z. reachL d s z \<and> stepL d z = None \<and> control z = ([],AtTop) \<and> result z = w \<and>
        (\<forall>u. reachL d s u \<longrightarrow> tape_size u = n \<and> alphabet_ok Q UNIV UNIV u \<and>
         reachL d u z \<and> (stepL d u = None \<longrightarrow> u=z)))"

text \<open>Factor the existing machine specification without changing its quantifiers.\<close>
lemma table_formG:
 "tableComputesW S F \<longleftrightarrow> (\<exists>Q rs p k. finite_control Q UNIV UNIV (lookupW rs) \<and>
    (\<forall>xs. set xs \<subseteq> S \<longrightarrow> length (sourceBitsL S xs) < Suc (k * Suc (length xs)) \<and>
      acceptsG Q (lookupW rs) (startG S p k xs) (Suc (k * Suc (length xs))) (F xs)))"
 by (simp add: tableComputesW_def acceptsG_def startG_def Let_def)

text \<open>A successful run supplies a legal initial configuration.\<close>
lemma entryG:
 "acceptsG Q d s n w \<Longrightarrow> alphabet_ok Q UNIV UNIV s"
 unfolding acceptsG_def by (metis reachL.refl)

text \<open>The extra machine obligations follow from determinism, preservation
  and the existence of a finite accepting derivation.\<close>
lemma acceptanceG:
 assumes rep: "representsG Q UNIV UNIV g d"
 and entry: "([p],AtTop) \<in> Q"
 and room: "length (sourceBitsL S xs) < Suc (k * Suc (length xs))"
 shows "yieldsG S (GrammarG p k g) xs w \<longleftrightarrow>
   acceptsG Q d (startG S p k xs) (Suc (k * Suc (length xs))) w"
proof -
 let ?s = "startG S p k xs"
 have ok: "alphabet_ok Q UNIV UNIV ?s" by (simp add: startG_def entry Let_def)
 have len: "tape_size ?s = Suc (k * Suc (length xs))"
   using room by (simp add: startG_def Let_def mark_sizeG; arith)
 have ctl: "finite_control Q UNIV UNIV d" using rep unfolding representsG_def by blast
 have inv: "alphabet_ok Q UNIV UNIV u" if "reachL d ?s u" for u
   by (rule local_alphabet_invariant[OF that ctl ok])
 have stop: "(\<nexists>v. rewriteG g z v) \<longleftrightarrow> stepL d z = None" if "reachL d ?s z" for z
   by (simp only: LBATG_simulation(2)[OF rep inv[OF that]]) (cases "stepL d z"; simp)
 show ?thesis
   unfolding yieldsG.simps acceptsG_def LBATG_simulation(1)[OF rep ok]
 proof (intro iffI)
   assume "\<exists>z. reachL d ?s z \<and> (\<nexists>v. rewriteG g z v) \<and> control z = ([],AtTop) \<and> result z = w"
   then obtain z where h: "reachL d ?s z" "stepL d z = None" "control z = ([],AtTop)" "result z = w"
     using stop by blast
   show "\<exists>z. reachL d ?s z \<and> stepL d z = None \<and> control z = ([],AtTop) \<and> result z = w \<and>
      (\<forall>u. reachL d ?s u \<longrightarrow> tape_size u = Suc (k * Suc (length xs)) \<and> alphabet_ok Q UNIV UNIV u \<and>
       reachL d u z \<and> (stepL d u = None \<longrightarrow> u=z))"
     apply (intro exI[where x=z] conjI h allI impI)
     subgoal by (metis tape_invariant len)
     subgoal by (rule inv, assumption)
     subgoal by (rule reachL_to_halt[OF h(1,2)], assumption)
     subgoal by (rule reachL_from_halt[OF reachL_to_halt[OF h(1,2)]], assumption+)
     done
 next
   show "\<exists>z. reachL d ?s z \<and> (\<nexists>v. rewriteG g z v) \<and> control z = ([],AtTop) \<and> result z = w"
     if "\<exists>z. reachL d ?s z \<and> stepL d z = None \<and> control z = ([],AtTop) \<and> result z = w \<and>
      (\<forall>u. reachL d ?s u \<longrightarrow> tape_size u = Suc (k * Suc (length xs)) \<and> alphabet_ok Q UNIV UNIV u \<and>
       reachL d u z \<and> (stepL d u = None \<longrightarrow> u=z))"
     using that stop by blast
 qed
qed


text \<open>Enumerate the finite support of the compiled grammar. This yields an
  actual list of transition rows, with no oracle for production evaluation.\<close>
lemma grammar_rowsG:
 assumes ty: "typedG S Q (GrammarG p k g)"
 shows "\<exists>rs. representsG Q UNIV UNIV g (lookupW rs)"
proof -
 have ctl: "finite_control Q UNIV UNIV (lowerG g)"
   by (rule lowerG_finite) (use ty in auto)
 obtain rs where tab: "set rs = finite_table Q UNIV (lowerG g)"
   using finite_list[OF local_table_finite[OF ctl]] by blast
 have eq: "lookupW rs q a = lowerG g q a" if "q \<in> Q" for q a
   by (rule lookup_tableW[OF tab that])
 have "finite_control Q UNIV UNIV (lookupW rs)"
   using ctl unfolding finite_control_def by (simp add: eq)
 then show ?thesis using ty unfolding representsG_def typedG.simps by (intro exI[where x=rs]) (auto simp: eq)
qed

text \<open>Every typed grammar computing a total word function has a finite
  single-head implementation with exactly its declared capacity.\<close>
theorem grammar_soundG:
 assumes "computesG S G F"
 shows "tableComputesW S F"
proof -
 obtain p k g where G: "G = GrammarG p k g" by (cases G) auto
 obtain Q where ty: "typedG S Q (GrammarG p k g)"
   and out: "\<And>xs. set xs \<subseteq> S \<Longrightarrow> yieldsG S (GrammarG p k g) xs (F xs)"
   using assms unfolding computesG_def G by blast
 obtain rs where rep: "representsG Q UNIV UNIV g (lookupW rs)"
   using grammar_rowsG[OF ty] by blast
 have ctl: "finite_control Q UNIV UNIV (lookupW rs)" using rep unfolding representsG_def by blast
 have entry: "([p],AtTop) \<in> Q" using ty by simp
 show ?thesis unfolding table_formG
 proof (intro exI[where x=Q] exI[where x=rs] exI[where x=p] exI[where x=k] conjI ctl allI impI)
   fix xs assume src: "set xs \<subseteq> S"
   show "length (sourceBitsL S xs) < Suc (k * Suc (length xs))" using ty src by auto
 next
   fix xs assume src: "set xs \<subseteq> S"
   have room: "length (sourceBitsL S xs) < Suc (k * Suc (length xs))" using ty src by auto
   show "acceptsG Q (lookupW rs) (startG S p k xs) (Suc (k * Suc (length xs))) (F xs)"
     by (rule acceptanceG[OF rep entry room, THEN iffD1], rule out[OF src])
 qed
qed

text \<open>Compile a certified machine into a grammar. Only the empty input
  is needed to infer membership of the start nonterminal.\<close>
lemma realizeG:
 assumes rep: "representsG Q UNIV UNIV g d"
 and run: "\<And>xs. set xs \<subseteq> S \<Longrightarrow> length (sourceBitsL S xs) < Suc (k * Suc (length xs)) \<and>
      acceptsG Q d (startG S p k xs) (Suc (k * Suc (length xs))) (F xs)"
 shows "computesG S (GrammarG p k g) F"
proof -
 have init: "alphabet_ok Q UNIV UNIV (startG S p k [])"
   by (rule entryG[OF conjunct2[OF run]]) simp
 have entry: "([p],AtTop) \<in> Q" using init by (simp add: startG_def Let_def)
 have ty: "typedG S Q (GrammarG p k g)"
   using entry rep run unfolding typedG.simps representsG_def finite_control_def by blast
 show ?thesis unfolding computesG_def
 proof (intro conjI exI[where x=Q] ty allI impI)
   fix xs assume src: "set xs \<subseteq> S"
   show "yieldsG S (GrammarG p k g) xs (F xs)"
     by (rule acceptanceG[OF rep entry conjunct1[OF run[OF src]], THEN iffD2],
         rule conjunct2[OF run[OF src]])
 qed
qed

text \<open>Exact equality of word-function classes under the source and output
  conventions of the single-head table model.\<close>
theorem LBATG_iff_table:
 "(\<exists>G. computesG S G F) \<longleftrightarrow> tableComputesW S F"
proof
 assume "\<exists>G. computesG S G F"
 then show "tableComputesW S F" by (blast intro: grammar_soundG)
next
 assume "tableComputesW S F"
 then obtain Q rs p k where ctl: "finite_control Q UNIV UNIV (lookupW rs)"
   and run: "\<And>xs. set xs \<subseteq> S \<Longrightarrow> length (sourceBitsL S xs) < Suc (k * Suc (length xs)) \<and>
      acceptsG Q (lookupW rs) (startG S p k xs) (Suc (k * Suc (length xs))) (F xs)"
   unfolding table_formG by blast
 obtain g where rep: "representsG Q UNIV UNIV g (lookupW rs)"
   using LBATG_complete[OF ctl] by blast
 show "\<exists>G. computesG S G F" by (rule exI, rule realizeG[OF rep run])
qed

end
