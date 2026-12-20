theory Wire_While
imports Wire_Base
begin

section \<open>Scanning a list with a fixed environment\<close>

text \<open>The loop carries one copy of the environment, the accepted prefix
in reverse order, and the unexamined suffix. On a failing test it either
returns the suffix intact or continues without the rejected element.\<close>

definition scanKeepL where
 "scanKeepL stop p xs = (if stop then takeWhile p xs else filter p xs)"

definition scanRestL where
 "scanRestL stop p xs = (if stop then dropWhile p xs else [])"

definition scanStateL where
 "scanStateL u e s = PairL (u (fst s))
   (PairL (listL e (fst (snd s))) (listL e (snd (snd s))))"

definition scanStepL where
 "scanStepL stop p u e s =
  (let y = fst s; zs = fst (snd s); xs = snd (snd s);
       halt = doneL (PairL (listL e zs) (listL e xs))
   in if xs=[] then halt
      else if p y (hd xs) then moreL (scanStateL u e (y,hd xs#zs,tl xs))
      else if stop then halt else moreL (scanStateL u e (y,zs,tl xs)))"

lemma eval_scanWhileL:
 assumes step: "\<And>s. evalL (c * costL (scanStateL u e s)) r (scanStateL u e s)
                                  (scanStepL stop p u e s)"
     and cap: "costL (scanStateL u e (y,zs,xs)) \<le> n"
 shows "evalL (c*n) (LoopL r) (scanStateL u e (y,zs,xs))
             (PairL (listL e (rev (scanKeepL stop (p y) xs) @ zs))
                    (listL e (scanRestL stop (p y) xs)))"
 using cap
proof (induction xs arbitrary: zs)
 case Nil
 have last: "evalL (c*n) r (scanStateL u e (y,zs,[]))
                  (doneL (PairL (listL e zs) (listL e [])))"
   using evalL_mono[OF step mult_le_mono2[OF Nil.prems]] by (simp add: scanStepL_def)
 show ?case using evalL.stop[OF last] by (simp add: scanKeepL_def scanRestL_def)
next
 case (Cons x xs)
 note go = evalL_mono[OF step mult_le_mono2[OF Cons.prems]]
 show ?case
 proof (cases "p y x")
  case True
  have goStep: "evalL (c*n) r (scanStateL u e (y,zs,x#xs))
                          (moreL (scanStateL u e (y,x#zs,xs)))"
    using go by (simp add: scanStepL_def True)
  have fit: "costL (scanStateL u e (y,x#zs,xs)) \<le> n"
    using Cons.prems by (simp add: scanStateL_def; arith)
  show ?thesis using evalL.again[OF goStep Cons.IH[OF fit]]
    by (cases stop) (simp_all add: scanKeepL_def scanRestL_def True)
 next
  case False
  note rejected = False
  show ?thesis
  proof (cases stop)
   case True
   have last: "evalL (c*n) r (scanStateL u e (y,zs,x#xs))
                       (doneL (PairL (listL e zs) (listL e (x#xs))))"
     using go by (simp add: scanStepL_def True rejected)
   show ?thesis using evalL.stop[OF last]
     by (simp add: scanKeepL_def scanRestL_def rejected True)
  next
   case False
   have goStep: "evalL (c*n) r (scanStateL u e (y,zs,x#xs))
                          (moreL (scanStateL u e (y,zs,xs)))"
     using go by (simp add: scanStepL_def False rejected)
   have fit: "costL (scanStateL u e (y,zs,xs)) \<le> n"
     using Cons.prems by (simp add: scanStateL_def; arith)
   show ?thesis using evalL.again[OF goStep Cons.IH[OF fit]]
     by (simp add: scanKeepL_def scanRestL_def False rejected)
  qed
 qed
qed

lemma builds_scanStepL:
 assumes pred: "C wire (\<lambda>(y,x). p y x)"
 shows "builds (\<lambda>_. True) (scanStateL wire wire) (scanStepL stop p wire wire)"
proof -
 let ?A = "scanStateL wire wire"
 let ?B = "scanStepL stop p wire wire"
 let ?z = "\<lambda>s. fst (snd s)"
 let ?x = "\<lambda>s. snd (snd s)"
 let ?R = "\<lambda>s. True \<and> listL wire (?x s) \<noteq> NilL"
 have raw: "builds P ?A (\<lambda>s. PairL (wire (fst s))
      (PairL (listL wire (?z s)) (listL wire (?x s))))" for P
   unfolding scanStateL_def by (rule builds_id)
 note env = builds_left[OF raw]
 note rest = builds_right[OF raw]
 note acc = builds_left[OF rest]
 note src = builds_right[OF rest]
 note halt = builds_fork[OF builds_nil rest]
 show ?thesis
 proof (rule builds_test[OF src])
  have cons: "builds ?R ?A (\<lambda>s. PairL (wire (hd (?x s))) (listL wire (tl (?x s))))"
    apply (rule builds_change[OF src])
    subgoal for s by (cases "snd (snd s)") auto
    done
  note head = builds_left[OF cons]
  note tail = builds_right[OF cons]
  have args: "builds ?R ?A (\<lambda>s. wire (fst s, hd (?x s)))"
    by (simp only: wire_eqs, rule builds_fork[OF env head])
  have guard: "builds ?R ?A (\<lambda>s. wire (p (fst s) (hd (?x s))))"
    using builds_seq[OF args pred] by simp
  show "builds ?R ?A ?B"
  proof (rule builds_test[OF guard])
   have keep: "builds ?R ?A (\<lambda>s. moreL (PairL (wire (fst s))
      (PairL (PairL (wire (hd (?x s))) (listL wire (?z s))) (listL wire (tl (?x s))))))"
     by (rule builds_fork[OF builds_const builds_fork[OF env
             builds_fork[OF builds_fork[OF head acc] tail]]])
   show "builds (\<lambda>s. ?R s \<and> wire (p (fst s) (hd (?x s))) \<noteq> NilL) ?A ?B"
     by (rule builds_change[OF builds_weaken[OF keep]])
        (auto simp: scanStepL_def Let_def wire_bool_def scanStateL_def split: if_splits)
  next
   let ?N = "\<lambda>s. ?R s \<and> wire (p (fst s) (hd (?x s))) = NilL"
   show "builds ?N ?A ?B"
   proof (cases stop)
    case True
    show ?thesis by (rule builds_change[OF halt])
      (auto simp: scanStepL_def Let_def wire_bool_def True split: if_splits)
   next
    case False
    have drop: "builds ?R ?A (\<lambda>s. moreL (PairL (wire (fst s))
                (PairL (listL wire (?z s)) (listL wire (tl (?x s))))))"
      by (rule builds_fork[OF builds_const builds_fork[OF env builds_fork[OF acc tail]]])
    show ?thesis by (rule builds_change[OF builds_weaken[OF drop]])
      (auto simp: scanStepL_def Let_def wire_bool_def scanStateL_def False split: if_splits)
   qed
  qed
 next
  show "builds (\<lambda>s. True \<and> listL wire (?x s) = NilL) ?A ?B"
    apply (rule builds_change[OF halt])
    subgoal for s by (cases "snd (snd s)") (simp_all add: scanStepL_def)
    done
 qed
qed

lemma C_scan_pair:
 assumes env: "C A f" and src: "C A xs" and pred: "C wire (\<lambda>(y,x). p y x)"
 shows "C A (\<lambda>s. (rev (scanKeepL stop (p (f s)) (xs s)), scanRestL stop (p (f s)) (xs s)))"
proof -
 obtain r c where step: "\<And>s. evalL (c * costL (scanStateL wire wire s)) r
     (scanStateL wire wire s) (scanStepL stop p wire wire s)"
   using builds_scanStepL[OF pred, where stop=stop] by (elim buildsE) blast
 let ?state = "\<lambda>s. scanStateL wire wire (f s,[],xs s)"
 have init: "builds (\<lambda>_. True) A ?state"
   by (simp only: scanStateL_def fst_conv snd_conv listL.simps,
       rule builds_fork[OF env builds_fork[OF builds_nil src[unfolded wire_list_def]]])
 have execute: "builds (\<lambda>_. True) ?state
     (\<lambda>s. PairL (listL wire (rev (scanKeepL stop (p (f s)) (xs s))))
                 (listL wire (scanRestL stop (p (f s)) (xs s))))"
 proof (rule buildsI[where c=c and p="LoopL r"])
  fix s
  show "evalL (c * costL (?state s)) (LoopL r) (?state s)
       (PairL (listL wire (rev (scanKeepL stop (p (f s)) (xs s))))
              (listL wire (scanRestL stop (p (f s)) (xs s))))"
   using eval_scanWhileL[OF step order_refl, where y="f s" and xs="xs s" and zs="[]"] by simp
 qed
 show ?thesis unfolding wire_prod_def wire_list_def
   by (simp only: fst_conv snd_conv, rule builds_seq[OF _ execute, where f="\<lambda>s. s"]) (rule init, simp)
qed

section \<open>List operations with a computed environment\<close>

lemma C_takeWhile:
 assumes "C A f" "C A xs" "C wire (\<lambda>(y,x). p y x)"
 shows "C A (\<lambda>s. takeWhile (p (f s)) (xs s))"
 using C_rev[OF C_fst[OF C_scan_pair[OF assms, where stop=True]]]
 by (simp add: scanKeepL_def)

lemma C_dropWhile:
 assumes "C A f" "C A xs" "C wire (\<lambda>(y,x). p y x)"
 shows "C A (\<lambda>s. dropWhile (p (f s)) (xs s))"
 using C_snd[OF C_scan_pair[OF assms, where stop=True]]
 by (simp add: scanRestL_def)

lemma C_filter:
 assumes "C A f" "C A xs" "C wire (\<lambda>(y,x). p y x)"
 shows "C A (\<lambda>s. filter (p (f s)) (xs s))"
 using C_rev[OF C_fst[OF C_scan_pair[OF assms, where stop=False]]]
 by (simp add: scanKeepL_def)

lemma C_list_all:
 assumes "C A f" "C A xs" "C wire (\<lambda>(y,x). p y x)"
 shows "C A (\<lambda>s. list_all (p (f s)) (xs s))"
 by (rule builds_change[OF C_null[OF C_dropWhile[OF assms]]]) (simp add: list_all_iff)

lemma scan_existsL: "list_ex p xs = (filter p xs \<noteq> [])"
 by (induction xs) auto

lemma C_list_ex:
 assumes "C A f" "C A xs" "C wire (\<lambda>(y,x). p y x)"
 shows "C A (\<lambda>s. list_ex (p (f s)) (xs s))"
 by (rule builds_change[OF C_not[OF C_null[OF C_filter[OF assms]]]]) (simp only: scan_existsL)

lemma C_member [wired]:
 fixes f :: "'s \<Rightarrow> 'a::coded"
 assumes "C A f" "C A xs" "C wire (\<lambda>(y::'a,x). y=x)"
 shows "C A (\<lambda>s. List.member (xs s) (f s))"
proof -
 have mem: "List.member ys y = list_ex (\<lambda>x. y=x) ys" for ys and y :: "'a"
   by (induction ys) auto
 show ?thesis unfolding mem by (rule C_list_ex[OF assms])
qed

section \<open>Specialization to predicates without a free parameter\<close>

lemma C_ignore_context:
 assumes "C wire p"
 shows "C wire (\<lambda>(_::unit,x). p x)"
 unfolding case_prod_beta by (rule C_comp[OF C_snd[OF C_id] assms])

lemma C_takeWhile_const [wired]:
 "C wire p \<Longrightarrow> C A xs \<Longrightarrow> C A (\<lambda>s. takeWhile p (xs s))"
 by (rule C_takeWhile[where p="\<lambda>_. p" and f="\<lambda>_. ()", OF C_const _ C_ignore_context])

lemma C_dropWhile_const [wired]:
 "C wire p \<Longrightarrow> C A xs \<Longrightarrow> C A (\<lambda>s. dropWhile p (xs s))"
 by (rule C_dropWhile[where p="\<lambda>_. p" and f="\<lambda>_. ()", OF C_const _ C_ignore_context])

lemma C_filter_const [wired]:
 "C wire p \<Longrightarrow> C A xs \<Longrightarrow> C A (\<lambda>s. filter p (xs s))"
 by (rule C_filter[where p="\<lambda>_. p" and f="\<lambda>_. ()", OF C_const _ C_ignore_context])

lemma C_list_all_const [wired]:
 "C wire p \<Longrightarrow> C A xs \<Longrightarrow> C A (\<lambda>s. list_all p (xs s))"
 by (rule C_list_all[where p="\<lambda>_. p" and f="\<lambda>_. ()", OF C_const _ C_ignore_context])

lemma C_list_ex_const [wired]:
 "C wire p \<Longrightarrow> C A xs \<Longrightarrow> C A (\<lambda>s. list_ex p (xs s))"
 by (rule C_list_ex[where p="\<lambda>_. p" and f="\<lambda>_. ()", OF C_const _ C_ignore_context])

end
