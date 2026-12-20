theory Wire_Emit
imports Wire_State Wire_Flat Wire_Split Wire_Span
begin

section \<open>Returning the local scanner result\<close>

text \<open>The cursor and the few opening brackets inspected by an inline
transition carry explicit suffixes. Re-encoding them needs only the length
of each suffix, the two counters and a Boolean image flag.\<close>

lemma emit_lengthW:
 assumes x: "builds P A (\<lambda>s. wire (x s))"
 shows "builds P A (\<lambda>s. wire (length (x s)))"
 by (rule builds_seq[where B=wire and f=x and Q="\<lambda>_. True" and C="\<lambda>y. wire (length y)",
           OF x C_length[OF C_id]]) simp

lemma emit_diffW:
 fixes m n :: "'s \<Rightarrow> nat"
 assumes m: "builds P A (\<lambda>s. wire (m s))"
     and n: "builds P A (\<lambda>s. wire (n s))"
 shows "builds P A (\<lambda>s. listL g (replicate (m s - n s) c))"
proof -
 have arg: "builds P A (\<lambda>s. wire (m s,n s))" by (simp only: wire_eqs, rule builds_fork[OF m n])
 have sub: "C wire (\<lambda>p::nat \<times> nat. fst p - snd p)"
   by (rule C_minus[OF C_fst[OF C_id] C_snd[OF C_id]])
 have num: "builds P A (\<lambda>s. wire (m s - n s))"
   using builds_seq[where B=wire and f="\<lambda>s. (m s,n s)" and Q="\<lambda>_. True", OF arg sub] by simp
 show ?thesis using builds_repeated[OF num[unfolded wire_nat_def], where b=c and g=g] by simp
qed

lemma emit_flagW:
 assumes h: "builds P A (\<lambda>s. wire (imageFlag s))"
 shows "builds P A (\<lambda>s. g (BracketFlag (imageFlag s)))"
proof -
 have inj: "inj (wire::bool \<Rightarrow> datumL)" by (rule injI, rename_tac x y, case_tac x, case_tac y) auto
 have tab: "builds (\<lambda>b. b\<in>UNIV) wire (\<lambda>b. g (BracketFlag b))" by (rule builds_finite[OF _ inj]) simp
 show ?thesis by (rule builds_seq[where f=imageFlag and B=wire, OF h tab]) simp
qed

lemma emit_chainW:
 assumes r: "builds P A (\<lambda>s. wire (r s))"
     and h: "builds P A (\<lambda>s. wire (h s))"
     and e: "builds P A (\<lambda>s. wire (e s))"
     and bs: "builds P A (\<lambda>s. wire (map bracketState (bs s)))"
     and bound: "\<And>s. P s \<Longrightarrow> length (bs s) \<le> n"
 shows "builds P A (\<lambda>s. listL g (store_chain (r s) (h s) (e s) (bs s)))"
 using assms
proof (induction n arbitrary: P r h e bs)
 case 0
 show ?case by (rule builds_replace[OF builds_nil]) (use 0(5) in auto)
next
 case (Suc n)
 let ?Q = "\<lambda>s. P s \<and> wire (map bracketState (bs s)) \<noteq> NilL"
 let ?x = "\<lambda>s. bracketState (hd (bs s))"
 let ?r = "\<lambda>s. length (fst (?x s))"
 let ?h = "\<lambda>s. fst (snd (?x s))"
 let ?b = "\<lambda>s. fst (snd (snd (?x s)))"
 let ?e = "\<lambda>s. snd (snd (snd (?x s)))"
 let ?tail = "\<lambda>s. tl (bs s)"
 show ?case
 proof (rule builds_test[OF Suc.prems(4)])
  have split: "builds ?Q A (\<lambda>s. PairL (wire (?x s)) (wire (map bracketState (?tail s))))"
    apply (rule builds_replace[OF builds_weaken[OF Suc.prems(4)]])
    subgoal by simp
    by (rename_tac s, case_tac "bs s") simp_all
  have x: "builds ?Q A (\<lambda>s. PairL (wire (fst (?x s)))
        (PairL (wire (?h s)) (PairL (wire (?b s)) (wire (?e s)))))"
    using builds_left[OF split] by (simp only: wire_prod_def)
  note rr = emit_lengthW[OF builds_left[OF x]]
  note hh = builds_left[OF builds_right[OF x]]
  note flags = builds_left[OF builds_right[OF builds_right[OF x]]]
  note ee = builds_right[OF builds_right[OF builds_right[OF x]]]
  have tail: "builds ?Q A (\<lambda>s. listL g (store_chain (?r s) (?h s) (?e s) (?tail s)))"
    by (rule Suc.IH[OF rr hh ee builds_right[OF split]]) (use Suc.prems(5) in fastforce)
  have run: "builds ?Q A (\<lambda>s. listL g
       (replicate (?r s - r s) AdvanceRaw @ replicate (h s - ?h s) LowerHeight @
        replicate (e s - ?e s) LowerEpoch @
        BracketFlag (?b s) # store_chain (?r s) (?h s) (?e s) (?tail s)))"
    apply (rule builds_append, rule emit_diffW[OF rr builds_weaken[OF Suc.prems(1)]])
    subgoal by simp
    apply (rule builds_append, rule emit_diffW[OF builds_weaken[OF Suc.prems(2)] hh])
    subgoal by simp
    apply (rule builds_append, rule emit_diffW[OF builds_weaken[OF Suc.prems(3)] ee])
    subgoal by simp
    by (simp only: listL.simps, rule builds_fork[OF emit_flagW[OF flags] tail])
  show "builds ?Q A (\<lambda>s. listL g (store_chain (r s) (h s) (e s) (bs s)))"
    apply (rule builds_replace[OF run])
    subgoal for s
      apply (cases "bs s")
      subgoal by simp
      subgoal for a as by (cases a) simp
      done
    done
 next
  show "builds (\<lambda>s. P s \<and> wire (map bracketState (bs s)) = NilL) A
       (\<lambda>s. listL g (store_chain (r s) (h s) (e s) (bs s)))"
    by (rule builds_replace[OF builds_nil], rename_tac s, case_tac "bs s") simp_all
 qed
qed

section \<open>Recovering the two output words\<close>

text \<open>The local action returns a prefix up to the most recent openers
and a separate stream of span cells. The caller can therefore splice
the untouched older openers between them. The two table lookups below
are restricted to the alphabets of the fixed document machine.\<close>

lemma emit_priorW:
 assumes arg: "builds P A (\<lambda>s. wire (prior (u s)))"
     and ok: "\<And>s. P s \<Longrightarrow> set (enc_scanner (x s) (u s)) \<subseteq> scanner_cells t"
 shows "builds P A (\<lambda>s. symbolL (scanner_cells t) (Inl (prior (u s))))"
proof -
 have tab: "builds (\<lambda>c. c\<in>ref_chars t) wire (\<lambda>c. symbolL (scanner_cells t) (Inl c))"
   by (rule builds_finite[OF finite_ref_chars inj_on_subset[OF inj_wire_nat]]) simp
 show ?thesis
 proof (rule builds_seq[where f="\<lambda>s. prior (u s)" and B=wire, OF arg tab])
  fix s assume p: "P s"
  have "Inl (prior (u s)) \<in> scanner_cells t" using ok[OF p] by (simp add: enc_scanner_def)
  then show "prior (u s) \<in> ref_chars t" by (auto simp: scanner_cells_def)
 qed
qed

lemma emit_spansW:
 assumes arg: "builds P A (\<lambda>s. wire (enc_stack (pieces (u s))))"
     and ok: "\<And>s. P s \<Longrightarrow> set (enc_scanner (x s) (u s)) \<subseteq> scanner_cells t"
 shows "builds P A (\<lambda>s. scanCodeL t (frontPiecesL (u s)))"
proof -
 have tab: "builds (\<lambda>c. c\<in>span_alphabet (ref_chars t)) wire
                    (\<lambda>c. symbolL (scanner_cells t) (Inr (Inr c)))"
   by (rule builds_finite[OF finite_span_alphabet[OF finite_ref_chars]
        inj_on_subset[OF inj_wire_span]]) simp
 show ?thesis unfolding frontPiecesL_def
 proof (rule builds_map[where f="symbolL (scanner_cells t)" and h="\<lambda>c. Inr (Inr c)", OF arg[unfolded wire_list_def] tab])
  fix s c assume p: "P s" and c: "c\<in>set (enc_stack (pieces (u s)))"
  have "Inr (Inr c) \<in> scanner_cells t"
    by (rule subsetD[OF ok[OF p]]) (use c in \<open>auto simp: enc_scanner_def\<close>)
  then show "c\<in>span_alphabet (ref_chars t)" by (auto simp: scanner_cells_def)
 qed
qed

theorem builds_emitW:
 assumes size: "\<And>s. P s \<Longrightarrow> length (brackets (u s)) \<le> 3"
     and ok: "\<And>s. P s \<Longrightarrow> set (enc_scanner (x s) (u s)) \<subseteq> scanner_cells t"
 shows "builds P (\<lambda>s. wire (x s,frontState (u s)))
        (\<lambda>s. PairL (scanCodeL t (frontPrefixL (x s) (u s))) (scanCodeL t (frontPiecesL (u s))))"
proof -
 let ?A = "\<lambda>s. wire (x s,frontState (u s))"
 have args: "builds P ?A (\<lambda>s.
      PairL (wire (x s)) (PairL (wire (suffixI (u s))) (PairL (wire (prior (u s)))
        (PairL (wire (enc_stack (pieces (u s)))) (PairL (wire (heightI (u s)))
          (PairL (wire (map bracketState (brackets (u s)))) (wire (epoch (u s)))))))))"
    unfolding frontState_def wire_eqs by (rule builds_id)
 note len = emit_lengthW[OF builds_left[OF args]]
 note state = builds_right[OF args]
 note header = builds_right[OF state]
 note pr = builds_left[OF header]
 note stack = builds_right[OF header]
 note spans = builds_left[OF stack]
 note counts = builds_right[OF stack]
 note entries = builds_right[OF counts]
 note cursor = builds_fork[OF builds_left[OF state] builds_fork[OF builds_left[OF counts]
       builds_fork[OF builds_nil builds_right[OF entries]]]]
 have bs: "builds P ?A (\<lambda>s. wire (map bracketState (bracket_view (u s))))"
   by (rule builds_replace[OF builds_fork[OF cursor builds_left[OF entries]]]) simp
 have chain: "builds P ?A (\<lambda>s. listL (\<lambda>b. symbolL (scanner_cells t) (Inr (Inl b)))
                                         (bracket_code (x s) (u s)))"
   unfolding bracket_code_def
   by (rule emit_chainW[where n="Suc 3"], rule builds_const, rule len, rule len, rule bs)
      (simp add: size)
 have prefix: "builds P ?A (\<lambda>s. scanCodeL t (frontPrefixL (x s) (u s)))"
    unfolding frontPrefixL_def listL.simps listL_map
    by (rule builds_fork[OF emit_priorW[OF pr ok] chain])
 show ?thesis by (rule builds_fork[OF prefix emit_spansW[OF spans ok]])
qed

end
