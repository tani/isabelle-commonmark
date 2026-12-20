theory Tree_Red_Other
imports Tree_Red_Body
begin

section \<open>Scanning and closing delimiter runs\<close>

lemma builds_closeL:
 "builds (\<lambda>s. small_red s \<and> (\<exists>n b k ps todo. s=RClose n b k ps todo))
    (redDataL t) (redActionL t)"
proof -
 let ?R = "\<lambda>s::nat \<times> delimiter \<times> nat \<times> stack \<times> stack. True"
 let ?n = "\<lambda>s::nat \<times> delimiter \<times> nat \<times> stack \<times> stack. fst s"
 let ?b = "\<lambda>s::nat \<times> delimiter \<times> nat \<times> stack \<times> stack. fst (snd s)"
 let ?k = "\<lambda>s::nat \<times> delimiter \<times> nat \<times> stack \<times> stack. fst (snd (snd s))"
 let ?ps = "\<lambda>s::nat \<times> delimiter \<times> nat \<times> stack \<times> stack. fst (snd (snd (snd s)))"
 let ?todo = "\<lambda>s::nat \<times> delimiter \<times> nat \<times> stack \<times> stack. snd (snd (snd (snd s)))"
 let ?A = "\<lambda>s. redDataL t (RClose (?n s) (?b s) (?k s) (?ps s) (?todo s))"
 let ?B = "\<lambda>s. redActionL t (RClose (?n s) (?b s) (?k s) (?ps s) (?todo s))"
 have raw: "builds P ?A (\<lambda>s. PairL (widthTree 1)
     (PairL (widthTree (?n s)) (PairL (delimL (?b s)) (PairL (widthTree (?k s))
       (PairL (stackL t (?ps s)) (stackL t (?todo s)))))))" for P
    unfolding redDataL.simps by (rule builds_id)
 note fields = builds_right[OF raw]
 note fuel = builds_left[OF fields]
 note header = builds_right[OF fields]
 note width = builds_right[OF header]
 note both = builds_right[OF width]
 note ps = builds_left[OF both]
 note todo = builds_right[OF both]
 have step: "builds ?R ?A ?B"
 proof (rule builds_test[OF fuel])
  let ?P = "\<lambda>s. ?R s \<and> widthTree (?n s) \<noteq> NilL"
  have pred: "builds ?P ?A (\<lambda>s. doneL (widthTree (?n s - 1)))"
    by (rule builds_change[OF fuel], rename_tac s, case_tac "?n s") simp_all
  note tail = builds_fork[OF ps builds_fork[OF todo builds_fork[OF ps
    builds_const[where a="bodyL t []"]]]]
  note data = builds_fork[OF builds_right[OF pred] builds_fork[OF builds_left[OF header]
    builds_fork[OF builds_left[OF width] tail]]]
  show "builds ?P ?A ?B"
   by (rule builds_change[OF builds_fork[OF builds_const[where a="PairL NilL NilL"]
       builds_fork[OF builds_const[where a="widthTree 2"] data]]],
       rename_tac s, case_tac "?n s") (simp_all add: redActionL_def)
 next
  show "builds (\<lambda>s. ?R s \<and> widthTree (?n s) = NilL) ?A ?B"
   by (rule builds_change[OF builds_fork[OF builds_const[where a="PairL NilL NilL"]
       builds_fork[OF builds_nil both]]],
       rename_tac s, case_tac "?n s") (simp_all add: redActionL_def)
 qed
 show ?thesis
   by (rule builds_cong[OF step, where f="\<lambda>s. case s of RClose n b k ps todo \<Rightarrow> (n,b,k,ps,todo)
           | _ \<Rightarrow> (0,Delim 0 0 False False,0,[],[])"]) auto
qed

lemma builds_scanL:
 "builds (\<lambda>s. small_red s \<and> (\<exists>ps todo. s=RScan ps todo)) (redDataL t) (redActionL t)"
proof -
 let ?todo = "\<lambda>s::stack \<times> stack. snd s"
 let ?R = "\<lambda>s. small_ps (?todo s)"
 let ?A = "\<lambda>s. redDataL t (RScan (fst s) (?todo s))"
 let ?B = "\<lambda>s. redActionL t (RScan (fst s) (?todo s))"
 let ?p = "\<lambda>s. hd (?todo s)"
 let ?guard = "\<lambda>s. stackL t (?todo s)"
 have raw: "builds P ?A (\<lambda>s. PairL NilL (PairL (stackL t (fst s)) (?guard s)))" for P
   unfolding redDataL.simps by (rule builds_id)
 note ps = builds_left[OF builds_right[OF raw]]
 note todo = builds_right[OF builds_right[OF raw]]
 have step: "builds ?R ?A ?B"
 proof (rule builds_test[OF todo])
  let ?P = "\<lambda>s. ?R s \<and> ?guard s \<noteq> NilL"
  let ?tag = "\<lambda>s. case ?p s of Node v \<Rightarrow> NilL | Run d k \<Rightarrow> doneL (delimL d)"
  let ?run = "\<lambda>s. case ?p s of Node v \<Rightarrow> (Delim 42 0 False False,0) | Run d k \<Rightarrow> (d,k)"
  let ?d = "\<lambda>s. fst (?run s)"
  let ?k = "\<lambda>s. snd (?run s)"
  have cell: "builds ?P ?A (\<lambda>s. PairL (pieceL t (?p s)) (stackL t (tl (?todo s))))"
    by (rule builds_change[OF todo], rename_tac s, case_tac "?todo s") simp_all
  note head = builds_left[OF cell]
  note rest = builds_right[OF cell]
  have tag: "builds ?P ?A ?tag"
    apply (rule builds_left[where C="\<lambda>s. case ?p s of
        Node v \<Rightarrow> tokensL t (enc_span v) | Run d k \<Rightarrow> widthTree k"])
    by (rule builds_change[OF head], rename_tac s, case_tac "?p s") simp_all
  note push = builds_fork[OF builds_const[where a="PairL NilL NilL"]
    builds_fork[OF builds_nil builds_fork[OF builds_fork[OF head ps] rest]]]
  show "builds ?P ?A ?B"
  proof (rule builds_test[OF tag])
   let ?Q = "\<lambda>s. ?P s \<and> ?tag s \<noteq> NilL"
   have parts: "builds ?Q ?A (\<lambda>s. PairL (doneL (delimL (?d s))) (widthTree (?k s)))"
     apply (rule builds_change[OF builds_weaken[OF head]])
     subgoal by simp
     by (rename_tac s, case_tac "?p s") simp_all
   note width = builds_right[OF parts]
   note mark = builds_right[OF builds_left[OF parts]]
   show "builds ?Q ?A ?B"
   proof (rule builds_cases[OF mark delimSet_finite inj_symbolL[OF delimSet_finite]])
    fix s assume "?Q s"
    then show "?d s \<in> delimSetL" by (cases "?todo s") (auto split: piece.splits)
   next
    fix i assume "i \<in> delimSetL"
    show "builds (\<lambda>s. ?Q s \<and> ?d s = i) ?A ?B"
    proof (cases "closes i")
     case True
     have tail: "builds ?Q ?A (\<lambda>s. PairL (stackL t (fst s)) (stackL t (tl (?todo s))))"
       by (rule builds_fork[OF ps builds_weaken[OF rest]]) simp
     note emit = builds_fork[OF builds_const[where a="PairL NilL NilL"]
        builds_fork[OF builds_const[where a="widthTree 1"] builds_fork[OF width
        builds_fork[OF mark builds_fork[OF width tail]]]]]
     show ?thesis
       apply (rule builds_change[OF builds_weaken[OF emit]])
       subgoal by simp
       by (rename_tac s, case_tac "?todo s")
          (auto simp: redActionL_def True split: piece.splits)
    next
     case False
     show ?thesis
       apply (rule builds_change[OF builds_weaken[OF push]])
       subgoal by simp
       by (rename_tac s, case_tac "?todo s")
          (auto simp: redActionL_def False split: piece.splits)
    qed
   qed
  next
   show "builds (\<lambda>s. ?P s \<and> ?tag s = NilL) ?A ?B"
     apply (rule builds_change[OF builds_weaken[OF push]])
     subgoal by simp
     by (rename_tac s, case_tac "?todo s") (auto simp: redActionL_def split: piece.splits)
  qed
 next
  show "builds (\<lambda>s. ?R s \<and> ?guard s = NilL) ?A ?B"
    by (rule builds_change[OF builds_fork[OF builds_const[where a="PairL NilL NilL"]
         builds_fork[OF builds_const[where a="widthTree 3"]
         builds_fork[OF ps builds_const[where a="bodyL t []"]]]]],
         rename_tac s, case_tac "?todo s") (simp_all add: redActionL_def)
 qed
 show ?thesis
   by (rule builds_cong[OF step, where f="\<lambda>s. case s of RScan ps todo \<Rightarrow> (ps,todo) | _ \<Rightarrow> ([],[])"])
      auto
qed

section \<open>Finalizing the reduced stack\<close>

lemma builds_doneL:
 "builds (\<lambda>s. small_red s \<and> (\<exists>ps acc. s=RFinish ps acc)) (redDataL t) (redActionL t)"
proof -
 let ?ps = "\<lambda>s::stack \<times> inline list. fst s"
 let ?R = "\<lambda>s. small_ps (?ps s)"
 let ?A = "\<lambda>s. redDataL t (RFinish (?ps s) (snd s))"
 let ?B = "\<lambda>s. redActionL t (RFinish (?ps s) (snd s))"
 let ?guard = "\<lambda>s. stackL t (?ps s)"
 have raw: "builds P ?A (\<lambda>s. PairL (widthTree 3) (PairL (?guard s) (bodyL t (snd s))))" for P
   unfolding redDataL.simps by (rule builds_id)
 note ps = builds_left[OF builds_right[OF raw]]
 note acc = builds_right[OF builds_right[OF raw]]
 have step: "builds ?R ?A ?B"
 proof (rule builds_test[OF ps])
  let ?P = "\<lambda>s. ?R s \<and> ?guard s \<noteq> NilL"
  have cell: "builds ?P ?A (\<lambda>s. PairL (pieceL t (hd (?ps s))) (stackL t (tl (?ps s))))"
    by (rule builds_change[OF ps], rename_tac s, case_tac "?ps s") simp_all
  have node: "builds ?P ?A (\<lambda>s. tokensL t (enc_span (literalPiece (hd (?ps s)))))"
    by (rule builds_seq[OF builds_left[OF cell] builds_literalL],
        rename_tac s, case_tac "?ps s") simp_all
  note tail = builds_fork[OF builds_right[OF cell] builds_prependL[OF node acc]]
  show "builds ?P ?A ?B"
    by (rule builds_change[OF builds_fork[OF builds_const[where a="PairL NilL NilL"]
       builds_fork[OF builds_const[where a="widthTree 3"] tail]]],
       rename_tac s, case_tac "?ps s") (simp_all add: redActionL_def)
 next
  show "builds (\<lambda>s. ?R s \<and> ?guard s = NilL) ?A ?B"
    by (rule builds_change[OF builds_fork[OF builds_nil acc]],
        rename_tac s, case_tac "?ps s") (simp_all add: redActionL_def)
 qed
 show ?thesis
   by (rule builds_cong[OF step, where f="\<lambda>s. case s of RFinish ps acc \<Rightarrow> (ps,acc) | _ \<Rightarrow> ([],[])"])
      auto
qed

end
