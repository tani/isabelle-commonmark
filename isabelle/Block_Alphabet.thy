theory Block_Alphabet
imports Block_Stack Leaf_Alphabet
begin

section \<open>Alphabet validity of active and suspended containers\<close>

definition siblings_valid where
 "siblings_valid t s \<longleftrightarrow> (\<forall>b\<in>set (flushB s). leaf_valid t b) \<and>
    (\<forall>d k tight items. pendingB s = Some (Batch d k tight items) \<longrightarrow> d \<le> 127)"

fun cursor_valid where
 "cursor_valid t (Cursor s ds xs) = (siblings_valid t s \<and> tape_valid t ds \<and> rows_valid t xs)"

fun slot_valid where
 "slot_valid t Spent = True"
| "slot_valid t (Saved r s) = (r\<in>kindsB \<and> siblings_valid t s)"

definition machine_valid where
 "machine_valid t u \<longleftrightarrow> cursor_valid t (currentB u) \<and> (\<forall>k\<in>set (callsB u). slot_valid t k)
                    \<and> (\<forall>l. firstB u=Some l \<longrightarrow> valid_ref_word t (content l))"

lemma valid_emptyB [simp]: "siblings_valid t emptyB"
 by (simp add: siblings_valid_def flushB_def)

lemma valid_blankB: "siblings_valid t s \<Longrightarrow> siblings_valid t (blankB s)"
 by (simp add: siblings_valid_def blankB_def flushB_def split: option.splits batch.splits)

lemma valid_addB:
 assumes "siblings_valid t s" "\<And>b. v=Some b \<Longrightarrow> leaf_valid t b"
 shows "siblings_valid t (addB s v)"
 using assms by (cases v) (auto simp: siblings_valid_def addB_def flushB_def)

lemma valid_addItem:
 assumes s: "siblings_valid t s" and c: "siblings_valid t child"
     and d: "d \<le> 127" and k: "\<forall>n. start=Some n \<longrightarrow> n < 10^9"
 shows "siblings_valid t (addItem s d start child)"
proof -
 have cs: "\<forall>b\<in>set (flushB child). leaf_valid t b" using c by (simp add: siblings_valid_def)
 have ss: "\<forall>b\<in>set (flushB s). leaf_valid t b" using s by (simp add: siblings_valid_def)
 have fresh: "siblings_valid t (Siblings (flushB s)
    (Some (Batch d start tight [rev (flushB child)])) seen sep gap)" for tight seen sep gap
    using ss cs d k by (simp add: siblings_valid_def flushB_def list_all_iff)
 show ?thesis
 proof (cases "pendingB s")
  case None
  then show ?thesis by (simp add: addItem_def Let_def fresh)
 next
  case (Some batch)
  obtain a j old items where v: "batch = Batch a j old items" by (cases batch)
  show ?thesis
  proof (cases "a = d")
   case False
   then show ?thesis by (simp add: Some v addItem_def Let_def fresh)
  next
   case True
   then show ?thesis using ss cs d
     by (simp add: Some v addItem_def Let_def siblings_valid_def flushB_def list_all_iff)
  qed
 qed
qed

lemma valid_resumeB:
 assumes saved: "slot_valid t (Saved r s)" and z: "cursor_valid t c"
 shows "cursor_valid t (resumeB r s c)"
proof -
 obtain child ds xs where c: "c=Cursor child ds xs" by (cases c)
 have y: "siblings_valid t s" using saved by simp
 have ch: "siblings_valid t child" using z c by simp
 show ?thesis
 proof (cases r)
  case RQuote
  have q: "leaf_valid t (Quote (rev (flushB child)))" using ch by (simp add: siblings_valid_def list_all_iff)
  have "siblings_valid t (addB s (Some (Quote (rev (flushB child)))))"
    by (rule valid_addB[OF y]) (use q in auto)
  with z show ?thesis by (simp add: c RQuote)
 next
  case (RItem d st w)
  have bounds: "d \<le> 127 \<and> (\<forall>n. st=Some n \<longrightarrow> n < 10^9)"
    using saved RItem by (auto simp: kindsB_def startsB_def)
  have "siblings_valid t (addItem s d st child)" using bounds by (intro valid_addItem[OF y ch]) auto
  with z show ?thesis by (simp add: c RItem)
 qed
qed

lemma active_line_valid:
 assumes u: "u = InvokeB n fl e (Cursor s ds (x#xs)) ks"
   and valid: "machine_valid t u" "first_ok u"
   and fs: "(case fl of None \<Rightarrow> view (stack_path ks) (Line 0 x) | Some q \<Rightarrow> (q,True)) = (l,pres)"
 shows "valid_ref_word t (content l) \<and> colmass (content l) \<le> colmass x"
proof (cases fl)
 case None
 have src: "valid_ref_word t x" using u valid(1) by (simp add: machine_valid_def)
 have v: "view (stack_path ks) (Line 0 x) = (l,pres)" using fs None by simp
 show ?thesis using view_mass[OF v] view_chars[OF v src] by blast
next
 case (Some p)
 have a: "valid_ref_word t (content p)" using u valid(1) Some by (simp add: machine_valid_def)
 have b: "column p + colmass (content p) \<le> colmass x" using u valid(2) Some by (simp add: first_ok_def)
 show ?thesis using a b fs Some by (auto; arith)
qed

lemma advance_valid:
 assumes u: "u = InvokeB n fl e c ks" and valid: "machine_valid t u" "first_ok u"
   and h: "decision t (stack_path ks) fl e c = AdvanceB b z"
 shows "cursor_valid t z"
proof -
 obtain s ds src where c: "c=Cursor s ds src" by (cases c)
 obtain x xs where src: "src=x#xs" using h c by (cases src) (auto simp: decision_def)
 obtain l f where fs: "(case fl of None \<Rightarrow> view (stack_path ks) (Line 0 x) | Some q \<Rightarrow> (q,True)) = (l,f)"
   by (rule prod.exhaust)
 have u': "u = InvokeB n fl e (Cursor s ds (x#xs)) ks" by (simp add: u c src)
 have line: "valid_ref_word t (content l) \<and> colmass (content l) \<le> colmass x"
    by (rule active_line_valid[OF u' valid fs])
 let ?opn = "openLine t False True l"
 obtain v env ys where leaf: "leaf t (stack_path ks) ?opn l ds (x#xs) = (v,env,ys)"
   by (metis prod.exhaust)
 have z: "z = Cursor (blankB s) ds xs \<or> z = Cursor (addB s v) env ys"
   using h leaf by (cases ?opn)
      (auto simp: decision_def c src fs split: if_splits prod.splits)
 have data: "siblings_valid t s" "tape_valid t ds" "rows_valid t (x#xs)"
    using valid(1) by (simp_all add: machine_valid_def u')
 have ok: "(\<forall>b. v=Some b \<longrightarrow> leaf_valid t b) \<and> tape_valid t env \<and> rows_valid t ys"
    by (rule leaf_chars[OF data(3) line[THEN conjunct1] data(2) HOL.refl line[THEN conjunct2] leaf])
 have add: "siblings_valid t (addB s v)" by (rule valid_addB[OF data(1)]) (use ok in blast)
 show ?thesis using z data ok valid_blankB[OF data(1)] add by auto
qed

lemma descend_valid:
 assumes u: "u = InvokeB n fl e c ks" and valid: "machine_valid t u" "first_ok u"
   and h: "decision t (stack_path ks) fl e c = DescendB r s p b z"
 shows "slot_valid t (Saved r s) \<and> valid_ref_word t (content p) \<and> cursor_valid t z"
proof (rule decision_descend[OF h])
 fix ds x xs l
 assume c: "c = Cursor s ds (x#xs)" and z: "z = Cursor emptyB ds (x#xs)"
 assume fs: "(case fl of None \<Rightarrow> view (stack_path ks) (Line 0 x) | Some q \<Rightarrow> (q,True)) = (l,True)"
 assume kind: "(r=RQuote \<and> openLine t False True l = Quoted p) \<or>
    (\<exists>d k w. r=RItem d k w \<and> openLine t False True l = Item d k w p)"
 have u': "u = InvokeB n fl e (Cursor s ds (x#xs)) ks" by (simp add: u c)
 have l: "valid_ref_word t (content l)" using active_line_valid[OF u' valid fs] by blast
 have v: "valid_ref_word t (content p)" using l kind
   by (meson open_quoted_chars open_item_chars)
 show ?thesis using valid(1) v decision_kind[OF h] by (simp add: u' z machine_valid_def)
qed

lemma step_valid_B:
 assumes h: "block_step t u = Some v"
    and valid: "machine_valid t u" "first_ok u"
 shows "machine_valid t v"
proof (cases u)
 case (InvokeB n fl e c ks)
 have data: "cursor_valid t c" "\<forall>k\<in>set ks. slot_valid t k"
   using InvokeB valid(1) by (simp_all add: machine_valid_def)
 show ?thesis
 proof (cases n)
  case 0
  with h InvokeB data show ?thesis by (auto simp: machine_valid_def)
 next
  case (Suc m)
  show ?thesis
  proof (cases "decision t (stack_path ks) fl e c")
   case StopB
   with h InvokeB Suc data show ?thesis by (auto simp: machine_valid_def)
  next
   case (AdvanceB b z)
   have step: "v = InvokeB m None b z (Spent#ks)" using InvokeB h Suc AdvanceB by simp
   show ?thesis using advance_valid[OF InvokeB valid AdvanceB] data
     by (simp add: machine_valid_def step)
  next
   case (DescendB r s p b z)
   have step: "v = InvokeB m (Some p) b z (Saved r s#ks)" using InvokeB h Suc DescendB by simp
   show ?thesis using descend_valid[OF InvokeB valid DescendB] data
     by (simp add: machine_valid_def step)
  qed
 qed
next
 case (YieldB n c ks)
 show ?thesis
 proof (cases ks)
  case Nil
  with YieldB h show ?thesis by simp
 next
  case (Cons k rest)
  have data: "cursor_valid t c" "slot_valid t k" "\<forall>r\<in>set rest. slot_valid t r"
    using valid(1) by (simp_all add: machine_valid_def YieldB Cons)
  show ?thesis
  proof (cases k)
   case Spent
   with YieldB h Cons data show ?thesis by (auto simp: machine_valid_def)
  next
   case (Saved r s)
   have step: "v = InvokeB n None False (resumeB r s c) (Spent#rest)" using YieldB h Cons Saved by simp
   have saved: "slot_valid t (Saved r s)" using data(2) Saved by simp
   show ?thesis using valid_resumeB[OF saved data(1)] data(3) by (simp add: machine_valid_def step)
  qed
 qed
qed

theorem reachable_valid:
 assumes rows: "rows_valid t rows" and h: "block_run t (InvokeB n None False (Cursor emptyB [] rows) []) u"
 shows "machine_valid t u"
proof -
 have gen: "block_run t a b \<Longrightarrow> machine_valid t a \<Longrightarrow> first_ok a \<Longrightarrow> machine_valid t b" for a b
 proof (induction rule: block_run.induct)
  case idle
  then show ?case by simp
 next
  case (take_step a b z)
  have next_valid: "machine_valid t b" by (rule step_valid_B[OF take_step.hyps(1) take_step.prems])
  have next_first: "first_ok b" by (rule step_first[OF take_step.hyps(1) take_step.prems(2)])
  show ?case by (rule take_step.IH[OF next_valid next_first])
 qed
 show ?thesis by (rule gen[OF h]) (simp_all add: first_ok_def machine_valid_def rows)
qed

theorem sequence_valid:
 assumes rows: "rows_valid t rows"
 shows "cursor_valid t (sequenceB n t [] None False (Cursor emptyB [] rows))"
proof -
 let ?c = "Cursor emptyB [] rows"
 have h: "block_run t (InvokeB n None False ?c []) (YieldB n (sequenceB n t [] None False ?c) [])"
   using sequence_simulation[of t n None False ?c "[]"] by simp
 show ?thesis using reachable_valid[OF rows h] by (simp add: machine_valid_def)
qed

end
