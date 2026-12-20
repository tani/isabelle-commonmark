theory Tree_Arity
imports Tree_Field
begin

section \<open>Reversing a sequence of fields without separators\<close>

text \<open>Read one token for each pending argument, then add one argument
  for each child of that token. A zero count ends a field. Its reversed
  prefix is then restored to forward order and prepended to the output.
  Only the finite alphabet and the start count are fixed by the program.\<close>

type_synonym 'a arityStateL = "nat \<times> 'a list \<times> 'a list \<times> 'a list"

abbreviation arityCountL where "arityCountL h \<equiv> listL (\<lambda>_. NilL) (replicate h ())"
abbreviation arityRestL where "arityRestL s \<equiv> fst (snd s)"
abbreviation arityCurL where "arityCurL s \<equiv> fst (snd (snd s))"
abbreviation arityOutL where "arityOutL s \<equiv> snd (snd (snd s))"
abbreviation arityUpdateL where
 "arityUpdateL a s \<equiv> (fst s - 1) + a (hd (arityRestL s))"

definition arityDataL :: "('a \<Rightarrow> datumL) \<Rightarrow> 'a arityStateL \<Rightarrow> datumL" where
 "arityDataL e s =
    PairL (arityCountL (fst s))
      (PairL (listL e (arityRestL s))
        (PairL (listL e (arityCurL s)) (listL e (arityOutL s))))"

definition arityNextL :: "('a \<Rightarrow> datumL) \<Rightarrow> ('a \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> 'a list \<Rightarrow> 'a arityStateL \<Rightarrow> datumL" where
 "arityNextL e a n pre s =
  (let xs = arityRestL s; ys = arityCurL s; zs = arityOutL s;
       h = arityUpdateL a s; cur = hd xs # ys in
    if xs = [] then doneL (listL e zs)
    else if h = 0 then moreL (arityDataL e (n, drop (length pre) (tl xs), [], pre @ rev cur @ zs))
    else moreL (arityDataL e (h, tl xs, cur, zs)))"

definition arityDomL :: "'a set \<Rightarrow> 'a arityStateL \<Rightarrow> bool" where
 "arityDomL S s \<longleftrightarrow> set (arityRestL s) \<subseteq> S \<and> (arityRestL s \<noteq> [] \<longrightarrow> 0 < fst s)"

lemma arity_partsL:
 "builds P (arityDataL e) (\<lambda>s. arityCountL (fst s))"
 "builds P (arityDataL e) (\<lambda>s. listL e (arityRestL s))"
 "builds P (arityDataL e) (\<lambda>s. listL e (arityCurL s))"
 "builds P (arityDataL e) (\<lambda>s. listL e (arityOutL s))"
 unfolding arityDataL_def
 by (rule builds_left[OF builds_id],
     rule builds_left[OF builds_right[OF builds_id]],
     rule builds_left[OF builds_right[OF builds_right[OF builds_id]]],
     rule builds_right[OF builds_right[OF builds_right[OF builds_id]]])

lemma arity_count_zeroL: "arityCountL h = NilL \<longleftrightarrow> h = 0"
 by (cases h) simp_all

lemma builds_arity_dropL:
 assumes src: "builds P A (\<lambda>s. listL e (xs s))"
 shows "builds P A (\<lambda>s. listL e (drop k (xs s)))"
 using src
proof (induction k arbitrary: xs)
 case 0 then show ?case by simp
next
 case (Suc k)
 have tail: "builds P A (\<lambda>s. listL e (tl (xs s)))"
 proof (rule builds_test[OF Suc.prems])
  let ?P = "\<lambda>s. P s \<and> listL e (xs s) \<noteq> NilL"
  have both: "builds ?P A (\<lambda>s. PairL (e (hd (xs s))) (listL e (tl (xs s))))"
    apply (rule builds_cong[OF Suc.prems, where f=id])
    apply simp
    apply simp
    subgoal for s by (cases "xs s") auto
    done
  show "builds ?P A (\<lambda>s. listL e (tl (xs s)))" by (rule builds_right[OF both])
 next
  let ?Q = "\<lambda>s. P s \<and> listL e (xs s) = NilL"
  show "builds ?Q A (\<lambda>s. listL e (tl (xs s)))"
    apply (rule builds_cong[OF builds_nil[where P="?Q" and A=A], where f=id])
    apply simp
    apply simp
    subgoal for s by (cases "xs s") auto
    done
 qed
 show ?case unfolding drop_Suc by (rule Suc.IH[OF tail])
qed

lemma builds_arity_dataL:
 assumes "builds P A (\<lambda>s. arityCountL (h s))"
   "builds P A (\<lambda>s. listL e (xs s))" "builds P A (\<lambda>s. listL e (ys s))"
   "builds P A (\<lambda>s. listL e (zs s))"
 shows "builds P A (\<lambda>s. arityDataL e (h s, xs s, ys s, zs s))"
 unfolding arityDataL_def fst_conv snd_conv
 by (rule builds_fork[OF assms(1) builds_fork[OF assms(2) builds_fork[OF assms(3,4)]]])

lemma builds_arity_nextL:
 assumes syms: "finite S" and dec: "inj_on e S"
 shows "builds (arityDomL S) (arityDataL e) (arityNextL e a n pre)"
proof (rule builds_test[OF arity_partsL(2)])
 let ?P = "\<lambda>s. arityDomL S s \<and> listL e (arityRestL s) \<noteq> NilL"
 let ?x = "\<lambda>s. hd (arityRestL s)"
 let ?tail = "\<lambda>s. tl (arityRestL s)"
 let ?cur = "\<lambda>s. ?x s # arityCurL s"
 have nz: "\<And>s. ?P s \<Longrightarrow> arityRestL s \<noteq> []" by auto
 have pos: "\<And>s. ?P s \<Longrightarrow> 0 < fst s" using nz unfolding arityDomL_def by blast
 have valid: "\<And>s. ?P s \<Longrightarrow> ?x s \<in> S"
   using hd_in_set[OF nz] unfolding arityDomL_def by blast
 have parts: "builds ?P (arityDataL e) (\<lambda>s. PairL (e (?x s)) (listL e (?tail s)))"
   apply (rule builds_cong[OF arity_partsL(2)[where P="?P"], where f=id])
   apply simp
   apply simp
   subgoal for s using nz[of s] by (cases "arityRestL s") auto
   done
 have count: "builds ?P (arityDataL e) (\<lambda>s. doneL (arityCountL (fst s - 1)))"
   apply (rule builds_cong[OF arity_partsL(1)[where P="?P"], where f=id])
   apply simp
   apply simp
   subgoal for s using pos[of s] by (cases "fst s") auto
   done
 have extra: "builds ?P (arityDataL e) (\<lambda>s. arityCountL (a (?x s)))"
   by (rule builds_seq[OF builds_left[OF parts]
         builds_finite[OF syms dec, where f="\<lambda>x. arityCountL (a x)"] valid])
 have update: "builds ?P (arityDataL e) (\<lambda>s. arityCountL (arityUpdateL a s))"
   unfolding replicate_add by (rule builds_append[OF builds_right[OF count] extra])
 have cur: "builds ?P (arityDataL e) (\<lambda>s. listL e (?cur s))"
   unfolding listL.simps by (rule builds_fork[OF builds_left[OF parts] arity_partsL(3)])
 show "builds ?P (arityDataL e) (arityNextL e a n pre)"
 proof (rule builds_test[OF update])
  have stay: "builds ?P (arityDataL e)
      (\<lambda>s. moreL (arityDataL e (arityUpdateL a s, ?tail s, ?cur s, arityOutL s)))"
    by (rule builds_fork[OF builds_const builds_arity_dataL[OF update
        builds_right[OF parts] cur arity_partsL(4)]])
  show "builds (\<lambda>s. ?P s \<and> arityCountL (arityUpdateL a s) \<noteq> NilL)
             (arityDataL e) (arityNextL e a n pre)"
    by (rule builds_cong[OF stay, where f=id])
       (auto simp: arityNextL_def Let_def arity_count_zeroL dest: nz)
 next
  have out: "builds ?P (arityDataL e) (\<lambda>s. listL e (pre @ rev (?cur s) @ arityOutL s))"
    by (rule builds_append[OF builds_const builds_append[OF builds_rev[OF cur] arity_partsL(4)]])
  have move: "builds ?P (arityDataL e)
      (\<lambda>s. moreL (arityDataL e (n, drop (length pre) (?tail s), [],
                        pre @ rev (?cur s) @ arityOutL s)))"
    by (rule builds_fork[OF builds_const builds_arity_dataL[OF builds_const
        builds_arity_dropL[OF builds_right[OF parts]] builds_const out]])
  show "builds (\<lambda>s. ?P s \<and> arityCountL (arityUpdateL a s) = NilL)
             (arityDataL e) (arityNextL e a n pre)"
    by (rule builds_cong[OF move, where f=id])
       (auto simp: arityNextL_def Let_def arity_count_zeroL dest: nz)
 qed
next
 let ?E = "\<lambda>s. arityDomL S s \<and> listL e (arityRestL s) = NilL"
 have empty: "\<And>s. ?E s \<Longrightarrow> arityRestL s = []"
   by (rename_tac s, case_tac "arityRestL s") auto
 show "builds ?E (arityDataL e) (arityNextL e a n pre)"
   apply (rule builds_cong[OF builds_fork[OF builds_nil arity_partsL(4)[where P="?E"]], where f=id])
   apply simp
   apply simp
   subgoal for s using empty[of s] by (simp add: arityNextL_def Let_def)
   done
qed

subsection \<open>One field at a time\<close>

text \<open>Only the unprocessed input, reversed prefix and output carry
  tokens. In a field, each pending argument needs at least one more
  input token. At the end of the input the reset value is fixed.\<close>

abbreviation arityWtL where
 "arityWtL e xs ys zs \<equiv> costL (listL e xs) + costL (listL e ys) + costL (listL e zs)"
abbreviation arityBudgetL where "arityBudgetL c r n \<equiv> c * (3*r + 2*n + 4)"

lemma arity_count_costL: "costL (arityCountL h) = Suc (2*h)"
 by (induction h) simp_all

lemma eval_arity_stepL:
 assumes step: "\<And>s. arityDomL S s \<Longrightarrow>
    evalL (c * costL (arityDataL e s)) p (arityDataL e s) (arityNextL e a n pre s)"
   and dom: "set xs \<subseteq> S" "xs \<noteq> [] \<Longrightarrow> 0 < h"
   and count: "h \<le> n + length xs"
   and cap: "arityWtL e xs ys zs \<le> r"
 shows "evalL (arityBudgetL c r n) p (arityDataL e (h,xs,ys,zs)) (arityNextL e a n pre (h,xs,ys,zs))"
proof -
 have ok: "arityDomL S (h,xs,ys,zs)" using dom by (auto simp: arityDomL_def)
 have bound: "costL (arityDataL e (h,xs,ys,zs)) \<le> 3*r + 2*n + 4"
   using listL_length_bound[of xs e] count cap by (simp add: arityDataL_def arity_count_costL; arith)
 show ?thesis by (rule evalL_mono[OF step[OF ok] mult_le_mono2[OF bound]])
qed

lemma eval_arity_fieldL:
 assumes step: "\<And>s. arityDomL S s \<Longrightarrow>
    evalL (c * costL (arityDataL e s)) p (arityDataL e s) (arityNextL e a n pre s)"
   and field: "fieldL a h f"
   and dom: "set (f@xs) \<subseteq> S"
   and cap: "arityWtL e (f@xs) ys zs \<le> r"
   and rest: "evalL (arityBudgetL c r n) (LoopL p)
       (arityDataL e (n, drop (length pre) xs, [], pre @ rev ys @ f @ zs)) outcomeL"
 shows "evalL (arityBudgetL c r n) (LoopL p) (arityDataL e (h,f@xs,ys,zs)) outcomeL"
 using field dom cap rest
proof (induction arbitrary: ys rule: fieldL.induct)
 case (last h x)
 let ?s = "(Suc h, [x]@xs, ys, zs)"
 have act: "evalL (arityBudgetL c r n) p (arityDataL e ?s) (arityNextL e a n pre ?s)"
   by (rule eval_arity_stepL[OF step last.prems(1) _ _ last.prems(2)])
      (use last.hyps in auto)
 have first: "evalL (arityBudgetL c r n) p (arityDataL e ?s)
      (moreL (arityDataL e (n, drop (length pre) xs, [], pre @ rev ys @ [x] @ zs)))"
   using act last.hyps by (simp add: arityNextL_def Let_def)
 show ?case by (rule evalL.again[OF first last.prems(3)])
next
 case (more h x f)
 let ?s = "(Suc h, (x#f)@xs, ys, zs)"
 have h: "h + a x \<le> length f" by (rule fieldL_bound[OF more.hyps])
 have nz: "h + a x \<noteq> 0" using fieldL_nonzero[OF more.hyps] by simp
 have act: "evalL (arityBudgetL c r n) p (arityDataL e ?s) (arityNextL e a n pre ?s)"
   by (rule eval_arity_stepL[OF step more.prems(1) _ _ more.prems(2)])
      ((use h in \<open>simp; arith\<close>)+)
 have first: "evalL (arityBudgetL c r n) p (arityDataL e ?s)
      (moreL (arityDataL e (h + a x, f@xs, x#ys, zs)))"
   using act nz by (auto simp: arityNextL_def Let_def split: if_splits)
 show ?case
   apply (rule evalL.again[OF first more.IH])
   subgoal using more.prems(1) by simp
   subgoal using more.prems(2) by (simp; arith)
   subgoal using more.prems(3) by simp
   done
qed

abbreviation arityFlatL where "arityFlatL pre fs \<equiv> concat (map (\<lambda>f. pre @ f) fs)"

lemma eval_arity_fieldsL:
 assumes step: "\<And>s. arityDomL S s \<Longrightarrow>
    evalL (c * costL (arityDataL e s)) p (arityDataL e s) (arityNextL e a n pre s)"
   and dom: "set (arityFlatL pre fs) \<subseteq> S"
   and well: "\<forall>f\<in>set fs. fieldL a n f"
   and cap: "arityWtL e (arityFlatL pre fs) [] zs \<le> r"
 shows "evalL (arityBudgetL c r n) (LoopL p)
    (arityDataL e (n, drop (length pre) (arityFlatL pre fs), [], zs))
    (listL e (arityFlatL pre (rev fs) @ zs))"
 using dom well cap
proof (induction fs arbitrary: zs)
 case Nil
 have act: "evalL (arityBudgetL c r n) p (arityDataL e (n,[],[],zs))
                                          (arityNextL e a n pre (n,[],[],zs))"
   by (rule eval_arity_stepL[OF step]) (use Nil.prems(3) in simp_all)
 show ?case using act by (simp add: arityNextL_def evalL.stop)
next
 case (Cons f fs)
 let ?xs = "arityFlatL pre fs"
 let ?out = "pre @ f @ zs"
 have valid: "set (f @ ?xs) \<subseteq> S" "set ?xs \<subseteq> S" using Cons.prems(1) by auto
 have well: "fieldL a n f" "\<forall>g\<in>set fs. fieldL a n g" using Cons.prems(2) by auto
 have cap: "arityWtL e (pre @ f @ ?xs) [] zs \<le> r"
   using Cons.prems(3) by simp
 have room: "arityWtL e (f @ ?xs) [] zs \<le> r"
   using cap listL_append_cost[of e pre "f @ ?xs"] bitsL_positive[of "listL e pre"] by arith
 have left: "arityWtL e ?xs [] ?out \<le> r"
   using cap listL_append_cost[of e pre "f @ ?xs"] listL_append_cost[of e f ?xs]
             listL_append_cost[of e pre "f @ zs"] listL_append_cost[of e f zs] by arith
 have cont: "evalL (arityBudgetL c r n) (LoopL p)
     (arityDataL e (n, drop (length pre) ?xs, [], pre @ rev [] @ f @ zs))
     (listL e (arityFlatL pre (rev fs) @ ?out))"
   using Cons.IH[OF valid(2) well(2) left] by simp
 show ?case using eval_arity_fieldL[OF step well(1) valid(1) room cont] by simp
qed

text \<open>Each field can have a constant prefix outside the arity code.
  The program discards that many tokens on entry to a field and
  emits the fixed prefix on exit. The field boundaries themselves
  remain implicit in the input.\<close>

theorem builds_reverse_prefixed_fieldsL:
 assumes syms: "finite S" and dec: "inj_on e S"
 shows "builds (\<lambda>fs. set (arityFlatL pre fs) \<subseteq> S \<and> (\<forall>f\<in>set fs. fieldL a n f))
               (\<lambda>fs. listL e (arityFlatL pre fs))
               (\<lambda>fs. listL e (arityFlatL pre (rev fs)))"
proof -
 let ?P = "\<lambda>fs. set (arityFlatL pre fs) \<subseteq> S \<and> (\<forall>f\<in>set fs. fieldL a n f)"
 let ?A = "\<lambda>fs. listL e (arityFlatL pre fs)"
 let ?init = "\<lambda>fs. arityDataL e (n, drop (length pre) (arityFlatL pre fs), [], [])"
 obtain p c where step: "\<And>s. arityDomL S s \<Longrightarrow>
    evalL (c * costL (arityDataL e s)) p (arityDataL e s) (arityNextL e a n pre s)"
   using builds_arity_nextL[OF syms dec, where a=a and n=n and pre=pre] by (elim buildsE) blast
 have initial: "builds ?P ?A ?init"
   by (rule builds_arity_dataL[OF builds_const builds_arity_dropL[OF builds_id] builds_const builds_const])
 obtain q b where start: "\<And>fs. ?P fs \<Longrightarrow> evalL (b * costL (?A fs)) q (?A fs) (?init fs)"
   using initial by (elim buildsE) blast
 let ?C = "13 + 2*n"
 show ?thesis
 proof (rule buildsI[where p="ThenL q (LoopL p)" and c="b+c*?C"])
  fix fs assume dom: "?P fs"
  let ?m = "costL (?A fs)"
  have valid: "set (arityFlatL pre fs) \<subseteq> S" "\<forall>f\<in>set fs. fieldL a n f" using dom by auto
  have cap: "arityWtL e (arityFlatL pre fs) [] [] \<le> ?m+2" by simp
  have loop: "evalL (arityBudgetL c (?m+2) n) (LoopL p) (?init fs) (?A (rev fs))"
    using eval_arity_fieldsL[OF step valid cap] by simp
  have pos: "1 \<le> ?m" using bitsL_positive[of "?A fs"] by arith
  have big: "2*n*1 \<le> 2*n*?m" by (rule mult_le_mono2[OF pos])
  have bound: "3*(?m+2) + 2*n + 4 \<le> ?C * ?m"
    using big pos by (simp add: distrib_right; arith)
  show "evalL ((b+c*?C) * ?m) (ThenL q (LoopL p)) (?A fs) (?A (rev fs))"
    apply (rule evalL.seq[OF evalL_mono[OF start[OF dom]] evalL_mono[OF loop]])
    subgoal by (simp add: distrib_right)
    subgoal by (rule order_trans[OF mult_le_mono2[OF bound]]) (simp add: distrib_right mult.assoc)
    done
 qed
qed

theorem builds_reverse_fieldsL:
 assumes "finite S" "inj_on e S" "length pre \<le> 1"
 shows "builds (\<lambda>fs. set (concat (map (\<lambda>f. pre @ f) fs)) \<subseteq> S \<and> (\<forall>f\<in>set fs. fieldL a n f))
               (\<lambda>fs. listL e (concat (map (\<lambda>f. pre @ f) fs)))
               (\<lambda>fs. listL e (concat (map (\<lambda>f. pre @ f) (rev fs))))"
 by (rule builds_reverse_prefixed_fieldsL[OF assms(1,2)])
end
