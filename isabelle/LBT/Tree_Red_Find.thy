theory Tree_Red_Find
imports Tree_Red_Body Tree_Red_Found
begin

section \<open>Searching for a matching emphasis opener\<close>

text \<open>The delimiter test uses only the finite metadata, including
the initial length modulo three. The remaining widths stay on the
work tape and play no role in the decision table.\<close>

lemma builds_delimiter_case:
 assumes a: "builds P A (\<lambda>s. delimL (a s))"
     and b: "builds P A (\<lambda>s. delimL (b s))"
     and small: "\<And>s. P s \<Longrightarrow> small_d (a s) \<and> small_d (b s)"
     and yes: "builds P A Hit"
     and no: "builds P A Miss"
 shows "builds P A (\<lambda>s. if a s \<sim>\<^sub>d b s then Hit s else Miss s)"
proof (rule builds_cases[OF a delimSet_finite inj_symbolL[OF delimSet_finite]])
 show "\<And>s. P s \<Longrightarrow> a s\<in>delimSetL" using small by simp
next
 fix i assume "i \<in> delimSetL"
 let ?Q = "\<lambda>s. P s \<and> a s=i"
 have test: "builds ?Q A (\<lambda>s. delimL (b s))" by (rule builds_weaken[OF b]) simp
 show "builds ?Q A (\<lambda>s. if a s \<sim>\<^sub>d b s then Hit s else Miss s)"
 proof (rule builds_cases[OF test delimSet_finite inj_symbolL[OF delimSet_finite]])
  show "\<And>s. ?Q s \<Longrightarrow> b s\<in>delimSetL" using small by auto
 next
  fix j assume "j \<in> delimSetL"
  show "builds (\<lambda>s. ?Q s \<and> b s=j) A (\<lambda>s. if a s \<sim>\<^sub>d b s then Hit s else Miss s)"
  proof (cases "i \<sim>\<^sub>d j")
   case True
   show ?thesis by (rule builds_change[OF builds_weaken[OF yes]]) (auto simp: True)
  next
   case False
   show ?thesis by (rule builds_change[OF builds_weaken[OF no]]) (auto simp: False)
  qed
 qed
qed

type_synonym findTupleL = "nat \<times> delimiter \<times> nat \<times> stack \<times> stack \<times> stack \<times> inline list"

text \<open>A nonmatching piece is converted to a literal and prepended to the
accumulator. The original stack is retained until the search terminates.
On exhaustion the closing run is put back on that original stack.\<close>

theorem builds_findL:
 "builds (\<lambda>s. small_red s \<and> (\<exists>n b k ps todo rs acc. s=RFind n b k ps todo rs acc))
           (redDataL t) (redActionL t)"
proof -
 let ?n = "\<lambda>s::findTupleL. fst s"
 let ?b = "\<lambda>s::findTupleL. fst (snd s)"
 let ?k = "\<lambda>s::findTupleL. fst (snd (snd s))"
 let ?ps = "\<lambda>s::findTupleL. fst (snd (snd (snd s)))"
 let ?todo = "\<lambda>s::findTupleL. fst (snd (snd (snd (snd s))))"
 let ?rs = "\<lambda>s::findTupleL. fst (snd (snd (snd (snd (snd s)))))"
 let ?acc = "\<lambda>s::findTupleL. snd (snd (snd (snd (snd (snd s)))))"
 let ?R = "\<lambda>s. small_d (?b s) \<and> small_ps (?rs s)"
 let ?A = "\<lambda>s. PairL (widthTree 2) (PairL (widthTree (?n s)) (PairL (delimL (?b s))
           (PairL (widthTree (?k s)) (PairL (stackL t (?ps s)) (PairL (stackL t (?todo s))
             (PairL (stackL t (?rs s)) (bodyL t (?acc s))))))))"
 let ?B = "\<lambda>s. redActionL t (RFind (?n s) (?b s) (?k s) (?ps s) (?todo s) (?rs s) (?acc s))"
 have raw: "builds P ?A ?A" for P by (rule builds_id)
 note fields = builds_right[OF raw]
 note fuel = builds_left[OF fields]
 note metadata = builds_right[OF fields]
 note closer = builds_left[OF metadata]
 note counts = builds_right[OF metadata]
 note width = builds_left[OF counts]
 note stacks = builds_right[OF counts]
 note orig = builds_left[OF stacks]
 note pending = builds_right[OF stacks]
 note todo = builds_left[OF pending]
 note search = builds_right[OF pending]
 note rs = builds_left[OF search]
 note acc = builds_right[OF search]
 have step: "builds ?R ?A ?B"
 proof (rule builds_test[OF rs])
  let ?P = "\<lambda>s. ?R s \<and> stackL t (?rs s) \<noteq> NilL"
  let ?p = "\<lambda>s. hd (?rs s)"
  let ?rest = "\<lambda>s. tl (?rs s)"
  have pieces: "builds ?P ?A (\<lambda>s. PairL (pieceL t (?p s)) (stackL t (?rest s)))"
    by (rule builds_change[OF rs], rename_tac s, case_tac "?rs s") simp_all
  note head = builds_left[OF pieces]
  note tail = builds_right[OF pieces]
  have small: "\<And>s. ?P s \<Longrightarrow> small_p (?p s)"
    by (rename_tac s, case_tac "?rs s") auto
  have lit: "builds ?P ?A (\<lambda>s. tokensL t (enc_span (literalPiece (?p s))))"
    by (rule builds_seq[where f="?p" and B="pieceL t", OF head builds_literalL small])
  let ?skip = "\<lambda>s. moreL (redDataL t (RFind (?n s) (?b s) (?k s) (?ps s) (?todo s)
     (?rest s) (literalPiece (?p s)#?acc s)))"
  have skip: "builds ?P ?A ?skip"
    unfolding redDataL.simps
    by (rule builds_fork, rule builds_const, rule builds_fork, rule builds_const,
        rule builds_fork, rule fuel, rule builds_fork, rule closer, rule builds_fork, rule width,
        rule builds_fork, rule orig, rule builds_fork, rule todo, rule builds_fork, rule tail,
        rule builds_prependL[OF lit acc])
  let ?G = "\<lambda>s. case ?p s of Node v \<Rightarrow> NilL | Run d k \<Rightarrow> doneL (delimL d)"
  let ?V = "\<lambda>s. case ?p s of Node v \<Rightarrow> tokensL t (enc_span v) | Run d k \<Rightarrow> widthTree k"
  have parts: "builds ?P ?A (\<lambda>s. PairL (?G s) (?V s))"
    by (rule builds_change[OF head], rename_tac s, case_tac "?p s") simp_all
  show "builds ?P ?A ?B"
  proof (rule builds_test[OF builds_left[OF parts]])
   let ?Q = "\<lambda>s. ?P s \<and> ?G s \<noteq> NilL"
   let ?a = "\<lambda>s. case ?p s of Node v \<Rightarrow> Delim 42 0 False False | Run d j \<Rightarrow> d"
   let ?j = "\<lambda>s. case ?p s of Node v \<Rightarrow> 0 | Run d j \<Rightarrow> j"
   have mark: "builds ?Q ?A (\<lambda>s. delimL (?a s))"
     apply (rule builds_right[where B="\<lambda>_. NilL"], rule builds_change[OF builds_weaken[OF builds_left[OF parts]]])
     subgoal by simp
     by (rename_tac s, case_tac "?p s") simp_all
   have amount: "builds ?Q ?A (\<lambda>s. widthTree (?j s))"
     apply (rule builds_change[OF builds_weaken[OF builds_right[OF parts]]])
     subgoal by simp
     by (rename_tac s, case_tac "?p s") simp_all
   have bounded: "\<And>s. ?Q s \<Longrightarrow> small_d (?a s) \<and> small_d (?b s)"
   proof -
     fix s assume q: "?Q s"
     have h: "small_p (?p s)" by (rule small) (use q in simp)
     show "small_d (?a s) \<and> small_d (?b s)" using h q by (cases "?p s") auto
   qed
   have hit: "builds ?Q ?A (\<lambda>s. moreL (redDataL t
       (found_run (?n s) (?b s) (?k s) (?todo s) (?a s) (?j s) (?acc s) (?rest s))))"
     by (rule builds_foundL, rule fuel, rule closer, rule width, rule todo,
         rule mark, rule amount, rule acc, rule builds_weaken[OF tail]) simp
   have miss: "builds ?Q ?A ?skip" by (rule builds_weaken[OF skip]) simp
   show "builds ?Q ?A ?B"
     apply (rule builds_change[OF builds_delimiter_case[OF mark closer bounded hit miss]])
     subgoal by assumption
     subgoal for s
       apply (cases "?rs s")
       subgoal by simp
       subgoal for p z by (cases p) (simp_all add: redActionL_def split: if_splits)
       done
     done
  next
   show "builds (\<lambda>s. ?P s \<and> ?G s = NilL) ?A ?B"
     apply (rule builds_change[OF builds_weaken[OF skip]])
     subgoal by simp
     subgoal for s
       apply (cases "?rs s")
       subgoal by simp
       subgoal for p z by (cases p) (simp_all add: redActionL_def)
       done
     done
  qed
 next
  have exhausted: "builds P ?A (\<lambda>s. moreL (redDataL t
      (RScan (Run (?b s) (?k s)#?ps s) (?todo s))))" for P
    unfolding redDataL.simps listL.simps pieceL.simps
    by (rule builds_fork, rule builds_const, rule builds_fork, rule builds_nil,
        rule builds_fork, rule builds_fork, rule builds_fork,
        rule builds_fork, rule builds_nil, rule closer, rule width, rule orig, rule todo)
  show "builds (\<lambda>s. ?R s \<and> stackL t (?rs s) = NilL) ?A ?B"
    by (rule builds_change[OF exhausted], rename_tac s, case_tac "?rs s")
       (simp_all add: redActionL_def)
 qed
 show ?thesis
   by (rule builds_cong[OF step, where f="\<lambda>s. case s of RFind n b k ps todo rs acc \<Rightarrow>
           (n,b,k,ps,todo,rs,acc) | _ \<Rightarrow> (0,Delim 0 0 False False,0,[],[],[],[])"]) auto
qed

end
