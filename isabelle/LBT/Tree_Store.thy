theory Tree_Store
imports Tree_Lists CommonMark.Word_Machine
begin

section \<open>A fixed tree code for each finite alphabet\<close>

lemma finite_injectionL:
 assumes "finite A"
 shows "\<exists>e. inj_on (e :: 'a \<Rightarrow> datumL) (A :: 'a set)"
 using assms
proof (induction A rule: finite_induct)
 case empty then show ?case by simp
next
 case (insert a A)
 obtain e :: "'a \<Rightarrow> datumL" where e: "inj_on e A" using insert.IH by blast
 show ?case
   by (rule exI[of _ "\<lambda>x. if x=a then NilL else PairL NilL (e x)"])
      (use e in \<open>auto simp: inj_on_def split: if_splits\<close>)
qed

definition symbolL :: "'a set \<Rightarrow> 'a \<Rightarrow> datumL" where
 "symbolL A x = (if x \<in> A then (SOME e. inj_on e A) x else NilL)"

lemma inj_symbolL:
 fixes A :: "'a set"
 assumes "finite A"
 shows "inj_on (symbolL A) A"
proof -
 have code: "inj_on (SOME e::'a \<Rightarrow> datumL. inj_on e A) A"
   by (rule someI_ex[where P="\<lambda>e. inj_on e A"]) (rule finite_injectionL[OF assms])
 show ?thesis by (rule inj_onI) (auto simp: symbolL_def intro: inj_onD[OF code])
qed

lemma listL_inj:
 assumes "inj_on e S" "set xs \<subseteq> S" "set ys \<subseteq> S" "listL e xs = listL e ys"
 shows "xs=ys"
 using assms(2-4)
proof (induction xs arbitrary: ys)
 case Nil then show ?case by (cases ys) simp_all
next
 case (Cons a xs)
 then show ?case by (cases ys) (auto intro: inj_onD[OF assms(1)])
qed

lemma symbol_list_inj:
 assumes "finite A" "set xs \<subseteq> A" "set ys \<subseteq> A"
   "listL (symbolL A) xs = listL (symbolL A) ys"
 shows "xs = ys"
 by (rule listL_inj[OF inj_symbolL[OF assms(1)] assms(2-4)])

definition symbol_widthL where
 "symbol_widthL A = Max ((\<lambda>x. costL (symbolL A x)) ` A)"

lemma symbol_widthL_le:
 "finite A \<Longrightarrow> x \<in> A \<Longrightarrow> costL (symbolL A x) \<le> symbol_widthL A"
 unfolding symbol_widthL_def by (rule Max_ge) auto

lemma symbol_widthL_total:
 "finite A \<Longrightarrow> costL (symbolL A x) \<le> Suc (symbol_widthL A)"
proof (cases "x \<in> A")
 case True
 assume fin: "finite A"
 show ?thesis using symbol_widthL_le[OF fin True] by simp
next
 case False then show ?thesis by (simp add: symbolL_def)
qed

lemma symbol_list_bound:
 assumes "finite A" "symbol_widthL A \<le> C" "set xs \<subseteq> A"
 shows "costL (listL (symbolL A) xs) \<le> Suc (Suc C * length xs)"
 by (rule listL_upper, rule order_trans[OF symbol_widthL_le[OF assms(1)] assms(2)])
    (use assms(3) in auto)

section \<open>Coding the three store configurations\<close>

fun storeL :: "tables \<Rightarrow> storeCM \<Rightarrow> datumL" where
 "storeL t (BlockStore b) =
    PairL NilL (listL (symbolL (machine_alphabet t)) b)"
| "storeL t (EventStore d e) =
    PairL (doneL NilL)
      (PairL (listL (symbolL (ref_alphabet t)) d)
             (listL (symbolL (block_cells t)) e))"
| "storeL t (ScannerStore d e x j z) =
    PairL (moreL NilL)
      (PairL (listL (symbolL (ref_alphabet t)) d)
       (PairL (listL (symbolL (block_cells t)) e)
        (PairL (listL (symbolL (ref_chars t)) x)
         (PairL (listL (symbolL UNIV) j) (listL (symbolL (scanner_cells t)) z)))))"

lemma storeL_inj:
 assumes "validCM t u" "validCM t v" "storeL t u = storeL t v"
 shows "u = v"
 using assms
 by (cases u; cases v; auto dest!: symbol_list_inj[rotated 3] intro!:
     machine_alphabet_finite pack_finite scanner_cells_finite)

text \<open>Each of the six tracks has a fixed maximum symbol cost.
  Fifteen bits cover the largest tag, the pairing nodes, and all
  five list terminators in the scanner configuration.\<close>

theorem storeL_bound:
 "\<exists>c. \<forall>u. validCM t u \<longrightarrow> costL (storeL t u) \<le> c * Suc (cellsCM u)"
proof -
 define C where "C = symbol_widthL (machine_alphabet t) + symbol_widthL (ref_alphabet t)
      + symbol_widthL (block_cells t) + symbol_widthL (ref_chars t)
      + symbol_widthL (UNIV::unit set) + symbol_widthL (scanner_cells t)"
 have widths: "symbol_widthL (machine_alphabet t) \<le> C"
    "symbol_widthL (ref_alphabet t) \<le> C"
    "symbol_widthL (block_cells t) \<le> C"
    "symbol_widthL (ref_chars t) \<le> C"
    "symbol_widthL (UNIV::unit set) \<le> C"
    "symbol_widthL (scanner_cells t) \<le> C"
   unfolding C_def by arith+
 note b = symbol_list_bound[OF machine_alphabet_finite widths(1)]
 note d = symbol_list_bound[OF finite_ref_alphabet widths(2)]
 note e = symbol_list_bound[OF pack_finite widths(3)]
 note x = symbol_list_bound[OF finite_ref_chars widths(4)]
 note j = symbol_list_bound[OF _ widths(5) subset_UNIV, simplified]
 note z = symbol_list_bound[OF scanner_cells_finite widths(6)]
 show ?thesis
 proof (intro exI[of _ "C+15"] allI impI)
  fix u assume valid: "validCM t u"
  show "costL (storeL t u) \<le> (C+15) * Suc (cellsCM u)"
  proof (cases u)
   case (BlockStore bs)
   have v: "set bs \<subseteq> machine_alphabet t" using valid BlockStore by simp
   show ?thesis unfolding BlockStore using b[OF v] by (simp add: distrib_right; arith)
  next
   case (EventStore ds es)
   have v: "set ds \<subseteq> ref_alphabet t" "set es \<subseteq> block_cells t"
     using valid EventStore by simp_all
   show ?thesis unfolding EventStore using d[OF v(1)] e[OF v(2)]
     by (simp add: distrib_left distrib_right; arith)
  next
   case (ScannerStore ds es xs js zs)
   have v: "set ds \<subseteq> ref_alphabet t" "set es \<subseteq> block_cells t"
     "set xs \<subseteq> ref_chars t" "set zs \<subseteq> scanner_cells t"
     using valid ScannerStore by simp_all
   show ?thesis unfolding ScannerStore
     using d[OF v(1)] e[OF v(2)] x[OF v(3)] j[of js] z[OF v(4)]
     by (simp add: distrib_left distrib_right; arith)
  qed
 qed
qed
end
