theory Document_Program
imports Tree_Programs CommonMark.Word_Machine Stack_Machine CommonMark.Scalars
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
 shows "xs = ys" by (rule listL_inj[OF inj_symbolL[OF assms(1)] assms(2-4)])

definition symbol_widthL where
 "symbol_widthL A = Max ((\<lambda>x. \<parallel>symbolL A x\<parallel>) ` A)"

lemma symbol_widthL_le:
 "finite A \<Longrightarrow> x \<in> A \<Longrightarrow> \<parallel>symbolL A x\<parallel> \<le> symbol_widthL A"
 unfolding symbol_widthL_def by (rule Max_ge) auto

lemma symbol_widthL_total:
 "finite A \<Longrightarrow> \<parallel>symbolL A x\<parallel> \<le> Suc (symbol_widthL A)"
proof (cases "x \<in> A")
 case True
 assume fin: "finite A"
 show ?thesis using symbol_widthL_le[OF fin True] by simp
next
 case False then show ?thesis by (simp add: symbolL_def)
qed

lemma symbol_list_bound:
 assumes "finite A" "symbol_widthL A \<le> C" "set xs \<subseteq> A"
 shows "\<parallel>listL (symbolL A) xs\<parallel> \<le> Suc (Suc C * length xs)"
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

text \<open>Each of the six tracks has a fixed maximum symbol cost.
  Fifteen bits cover the largest tag, the pairing nodes, and all
  five list terminators in the scanner configuration.\<close>

theorem storeL_bound:
 "\<exists>c. \<forall>u. validCM t u \<longrightarrow> \<parallel>storeL t u\<parallel> \<le> c * Suc (cellsCM u)"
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
  show "\<parallel>storeL t u\<parallel> \<le> (C+15) * Suc (cellsCM u)"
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

section \<open>Representing a transition without its output history\<close>

abbreviation outL where "outL t \<equiv> listL (symbolL (output_cells t))"
definition decisionL where
 "decisionL t u = (case word_step t u of None \<Rightarrow> NilL | Some (w,v) \<Rightarrow> PairL (outL t w) (storeL t v))"

definition eventDomain where
 "eventDomain t u \<equiv> (\<exists>ds es. u=EventStore (encode_refs ds) (pack_events es) \<and> validCM t u)"

definition reachableL where
 "reachableL t u \<equiv> (\<exists>xs w. word_at t (word_start xs) w u)"

lemma reachableL_valid: "reachableL t u \<Longrightarrow> validCM t u"
 unfolding reachableL_def by (blast intro: word_live(1))

lemma reachableL_task:
 "reachableL t u \<Longrightarrow> \<exists>q. canonicalCM t q \<and> u = saveCM q"
proof -
 assume "reachableL t u"
 then obtain xs w where p: "word_at t (word_start xs) w u" unfolding reachableL_def by blast
 obtain q where q: "prefixCM t (startCM xs) w q" "u=saveCM q"
   using word_simulates_prefix[OF p document_linear_run[of t xs] word_start_def] by blast
 show ?thesis using q(2) document_prefix(1)[OF q(1)] by blast
qed

lemma reachableL_event:
 "reachableL t (EventStore d e) \<Longrightarrow> eventDomain t (EventStore d e)"
proof -
 assume r: "reachableL t (EventStore d e)"
 obtain q where q: "EventStore d e = saveCM q" using reachableL_task[OF r] by blast
 show ?thesis using q reachableL_valid[OF r] by (cases q) (auto simp: eventDomain_def)
qed

section \<open>A space-bounded driver for the grammar transitions\<close>

type_synonym driver_state = "storeCM \<times> syntax_cell list"

definition frameL :: "tables \<Rightarrow> driver_state \<Rightarrow> datumL" where
 "frameL t s = PairL (storeL t (fst s)) (outL t (snd s))"

definition driverL where
 "driverL t s = (case word_step t (fst s) of
    None \<Rightarrow> doneL (outL t (snd s))
  | Some (w,v) \<Rightarrow> moreL (frameL t (v,snd s @ w)))"

lemma builds_replace:
 assumes "P \<turnstile>\<^sub>L A \<longmapsto> B" "\<And>x. P x \<Longrightarrow> B x = C x"
 shows "P \<turnstile>\<^sub>L A \<longmapsto> C" by (rule builds_cong[OF assms(1), where f=id]) (simp_all add: assms(2))

lemma builds_driver:
 assumes step: "(reachableL t) \<turnstile>\<^sub>L (storeL t) \<longmapsto> (decisionL t)"
 shows "(\<lambda>s. reachableL t (fst s)) \<turnstile>\<^sub>L (frameL t) \<longmapsto> (driverL t)"
proof -
 let ?R = "\<lambda>s::driver_state. reachableL t (fst s)"
 let ?G = "\<lambda>s::driver_state. decisionL t (fst s)"
 have src: "P \<turnstile>\<^sub>L (frameL t) \<longmapsto> (\<lambda>s. storeL t (fst s))" for P
   unfolding frameL_def by (rule builds_left[OF builds_id])
 have acc: "P \<turnstile>\<^sub>L (frameL t) \<longmapsto> (\<lambda>s. outL t (snd s))" for P
   unfolding frameL_def by (rule builds_right[OF builds_id])
 have guard: "?R \<turnstile>\<^sub>L (frameL t) \<longmapsto> ?G" by (rule builds_seq[OF src step]) simp
 show ?thesis
 proof (rule builds_test[OF guard])
  let ?Q = "\<lambda>s. ?R s \<and> ?G s \<noteq> NilL"
  let ?wv = "\<lambda>s::driver_state. the (word_step t (fst s))"
  have get: "?Q \<turnstile>\<^sub>L (frameL t) \<longmapsto>
      (\<lambda>s. PairL (outL t (fst (?wv s))) (storeL t (snd (?wv s))))"
   by (rule builds_replace[OF builds_weaken[OF guard]]) (auto simp: decisionL_def split: option.splits)
  have save: "?Q \<turnstile>\<^sub>L (frameL t) \<longmapsto> (\<lambda>s. moreL
     (PairL (storeL t (snd (?wv s))) (outL t (snd s @ fst (?wv s)))))"
   by (rule builds_fork[OF builds_const builds_fork[OF builds_right[OF get]
           builds_append[OF acc builds_left[OF get]]]])
  show "?Q \<turnstile>\<^sub>L (frameL t) \<longmapsto> (driverL t)"
   by (rule builds_replace[OF save]) (auto simp: driverL_def frameL_def decisionL_def split: option.splits)
 next
  show "(\<lambda>s. ?R s \<and> ?G s = NilL) \<turnstile>\<^sub>L (frameL t) \<longmapsto> (driverL t)"
   by (rule builds_replace[OF builds_fork[OF builds_nil acc]])
      (auto simp: driverL_def decisionL_def split: option.splits)
 qed
qed

lemma word_extendL:
 "word_at t a r b \<Longrightarrow> word_step t b = Some (w,c) \<Longrightarrow> word_at t a (r@w) c"
proof (induction rule: word_at.induct)
 case (start u)
 show ?case using word_at.advance[OF start.prems word_at.start] by simp
next
 case (advance u part v rest z)
 show ?case using word_at.advance[OF advance.hyps(1) advance.IH[OF advance.prems]] by simp
qed

lemma frame_bound:
 "\<exists>C. \<forall>xs w u. word_at t (word_start xs) w u \<longrightarrow>
      \<parallel>frameL t (u,w)\<parallel> \<le> C * Suc (length xs)"
proof -
 obtain c where h: "\<And>u. validCM t u \<Longrightarrow> \<parallel>storeL t u\<parallel> \<le> c * Suc (cellsCM u)"
   using storeL_bound[of t] by blast
 let ?d = "Suc (symbol_widthL (output_cells t))"
 let ?C = "2 + c * Suc (parseK t) + ?d * parseK t"
 show ?thesis
 proof (intro exI[where x="?C"] allI impI)
  fix xs w u assume a: "word_at t (word_start xs) w u"
  note live = word_live[OF a]
  have l: "\<parallel>storeL t u\<parallel> \<le> c * (Suc (parseK t) * Suc (length xs))"
   by (rule order_trans[OF h[OF live(1)]], rule mult_le_mono2)
      (use live(3) in \<open>simp; arith\<close>)
  have r: "\<parallel>outL t w\<parallel> \<le> Suc (?d * (parseK t * Suc (length xs)))"
   by (rule order_trans[OF symbol_list_bound[OF output_finite order_refl live(2)]])
      (rule Suc_le_mono[THEN iffD2], rule mult_le_mono2[OF live(4)])
  show "\<parallel>frameL t (u,w)\<parallel> \<le> ?C * Suc (length xs)"
   unfolding frameL_def fst_conv snd_conv bitsL.simps length_Cons length_append
     add_mult_distrib mult.assoc
   using l r by arith
 qed
qed

lemma driver_execute:
 assumes run: "t \<turnstile>\<^sub>W k : u \<Down> w"
     and start: "word_at t (word_start xs) acc u"
     and step: "\<And>v r. word_at t (word_start xs) r v \<Longrightarrow>
    l \<turnstile>\<^sub>E p : (frameL t (v,r)) \<Down> (driverL t (v,r))"
 shows "l \<turnstile>\<^sub>E (LoopL p) : (frameL t (u,acc)) \<Down> (outL t (acc @ w))"
 using run start
proof (induction arbitrary: acc rule: word_run.induct)
 case (halt u)
 have h: "l \<turnstile>\<^sub>E p : (frameL t (u,acc)) \<Down> (doneL (outL t acc))"
   using step[OF halt.prems] by (simp add: driverL_def halt.hyps)
 show ?case using evalL.stop[OF h] by simp
next
 case (more u part v rest)
 have h: "l \<turnstile>\<^sub>E p : (frameL t (u,acc)) \<Down> (moreL (frameL t (v,acc@part)))"
   using step[OF more.prems] by (simp add: driverL_def more.hyps)
 have a: "word_at t (word_start xs) (acc@part) v" by (rule word_extendL[OF more.prems more.hyps(3)])
 show ?case using evalL.again[OF h more.IH[OF a]] by simp
qed

theorem builds_document:
 assumes init: "P \<turnstile>\<^sub>L (listL e) \<longmapsto> (\<lambda>xs. storeL t (word_start xs))"
     and step: "(reachableL t) \<turnstile>\<^sub>L (storeL t) \<longmapsto> (decisionL t)"
 shows "P \<turnstile>\<^sub>L (listL e) \<longmapsto> (\<lambda>xs. outL t (encodeDoc (parse t xs)))"
proof -
 obtain c where size: "\<And>xs w u. word_at t (word_start xs) w u \<Longrightarrow>
      \<parallel>frameL t (u,w)\<parallel> \<le> c * Suc (length xs)"
   using frame_bound[of t] by blast
 obtain p a where start: "\<And>xs. P xs \<Longrightarrow>
     (a * \<parallel>listL e xs\<parallel>) \<turnstile>\<^sub>E p : (listL e xs) \<Down> (frameL t (word_start xs,[]))"
 proof -
  have b: "P \<turnstile>\<^sub>L (listL e) \<longmapsto> (\<lambda>xs. frameL t (word_start xs,[]))"
    unfolding frameL_def fst_conv snd_conv by (rule builds_fork[OF init builds_const])
  show ?thesis using b by (elim buildsE) (blast intro: that)
 qed
 obtain q b where tick: "\<And>s. reachableL t (fst s) \<Longrightarrow>
     (b * \<parallel>frameL t s\<parallel>) \<turnstile>\<^sub>E q : (frameL t s) \<Down> (driverL t s)"
   using builds_driver[OF step] by (elim buildsE) blast
 show ?thesis
 proof (rule buildsI[where c="a+b*c" and p="ThenL p (LoopL q)"])
  fix xs assume x: "P xs"
  let ?l = "(a+b*c)*\<parallel>listL e xs\<parallel>"
  have st: "?l \<turnstile>\<^sub>E p : (listL e xs) \<Down> (frameL t (word_start xs,[]))"
   by (rule evalL_mono[OF start[OF x]]) (simp add: add_mult_distrib)
  have one: "?l \<turnstile>\<^sub>E q : (frameL t (u,w)) \<Down> (driverL t (u,w))"
   if h: "word_at t (word_start xs) w u" for u w
  proof -
   have r: "reachableL t (fst (u,w))" unfolding reachableL_def using h by auto
   have l: "\<parallel>frameL t (u,w)\<parallel> \<le> c * \<parallel>listL e xs\<parallel>"
     by (rule order_trans[OF size[OF h] mult_le_mono2[OF listL_length_bound]])
   show ?thesis by (rule evalL_mono[OF tick[OF r]], rule order_trans[OF mult_le_mono2[OF l]])
      (simp add: add_mult_distrib mult.assoc)
  qed
  have loop: "?l \<turnstile>\<^sub>E (LoopL q) : (frameL t (word_start xs,[])) \<Down> (outL t (encodeDoc (parse t xs)))"
   using driver_execute[OF word_machine_correct[of t xs] word_at.start one] by simp
  show "?l \<turnstile>\<^sub>E (ThenL p (LoopL q)) : (listL e xs) \<Down> (outL t (encodeDoc (parse t xs)))"
    by (rule evalL.seq[OF st loop])
 qed
qed

section \<open>CommonMark normalization as a two-state transducer\<close>

text \<open>The state records whether the previous input was a carriage
return. That return already produced a line feed, so a following line
feed emits nothing. No pending output remains at end of input.\<close>

definition normStepL :: "bool \<Rightarrow> nat \<Rightarrow> bool \<times> glyphs" where
 "normStepL cr c = (c = 13,
   if c = lf \<and> cr then [] else [if c = 13 then lf else scalar c])"

lemma normalizeAcc_mealy:
 "normalizeAcc xs cr acc = rev acc @ mealyL normStepL (\<lambda>_. []) cr xs"
 by (induction xs arbitrary: cr acc) (simp_all add: normStepL_def split: if_splits)

theorem normalize_mealy:
 "normalize xs = mealyL normStepL (\<lambda>_. []) False xs" by (simp add: normalize_def normalizeAcc_mealy)

theorem builds_normalize:
 assumes syms: "finite S" and dec: "inj_on e S"
 shows "(\<lambda>xs. set xs \<subseteq> S) \<turnstile>\<^sub>L (listL e) \<longmapsto> (\<lambda>xs. listL g (normalize xs))"
 unfolding normalize_mealy by (rule builds_mealy[OF syms dec]) simp

text \<open>The output alphabet bound holds even for raw inputs outside
the Unicode range. Only the compiler needs a finite input alphabet.\<close>

lemma normStepL_alphabet:
 "set (snd (normStepL cr c)) \<subseteq> {..1114111}"
 by (auto simp: normStepL_def scalar_range split: if_splits)

lemma normalized_subset: "set (normalize xs) \<subseteq> {..1114111}"
proof -
 have "set (mealyL normStepL (\<lambda>_. []) cr xs) \<subseteq> {..1114111}" for cr
   by (induction xs arbitrary: cr) (simp_all add: normStepL_alphabet)
 then show ?thesis by (simp add: normalize_mealy)
qed

theorem normalized_alphabet: "\<exists>T. finite T \<and> (\<forall>xs. set (normalize xs) \<subseteq> T)"
 by (rule exI[of _ "{..1114111}"]) (simp add: normalized_subset)

section \<open>Preparing the initial block store\<close>

subsection \<open>Segmentation and row encoding\<close>

text \<open>The Boolean state records whether a new row has yet to start.
A line feed can start and end an empty row. The end marker closes a
pending row, if any, then closes the entire list of rows.\<close>

definition rowStepL :: "bool \<Rightarrow> nat \<Rightarrow> bool \<times> bword" where
 "rowStepL fresh c = (c = lf,
   (if fresh then [Some DotC] else []) @ [if c = lf then None else Some (GlyphC c)])"

definition rowEndL :: "bool \<Rightarrow> bword" where
 "rowEndL fresh = (if fresh then [None] else [None,None])"

fun closedRowsL :: "linesCM \<Rightarrow> bword" where
 "closedRowsL [] = []"
| "closedRowsL (r#rs) = closedRowsL rs @ (Some DotC # fieldB GlyphC r)"

lemma rows_code_rev:
 "rows_code (rev acc @ rs) = closedRowsL acc @ rows_code rs"
 by (induction acc arbitrary: rs) simp_all

definition pendingRowsL where
 "pendingRowsL xs cur acc =
   (let src = splitGlyphs xs lf cur acc in
     if (if xs = [] then cur = [] else last xs = lf) then butlast src else src)"

lemma pendingRowsL_Nil:
 "pendingRowsL [] cur acc = rev acc @ (if cur=[] then [] else [rev cur])"
 by (simp add: pendingRowsL_def Let_def)

lemma pendingRowsL_Cons:
 "pendingRowsL (c#cs) cur acc =
   (if c=lf then pendingRowsL cs [] (rev cur # acc)
    else pendingRowsL cs (c#cur) acc)"
 by (cases cs; simp add: pendingRowsL_def Let_def split: if_splits)

lemma rows_scanL:
 "rows_code (pendingRowsL xs cur acc) =
    closedRowsL acc @ (if cur = [] then [] else Some DotC # map (Some \<circ> GlyphC) (rev cur))
    @ mealyL rowStepL rowEndL (cur = []) xs"
proof (induction xs arbitrary: cur acc)
 case Nil
 show ?case by (simp add: pendingRowsL_Nil rows_code_rev rowEndL_def fieldB_def split: if_splits)
next
 case (Cons c cs)
 show ?case
   by (cases "c=lf"; cases "cur=[]";
       simp add: pendingRowsL_Cons Cons.IH rowStepL_def fieldB_def)
qed

theorem rows_mealyL:
 "rows_code (rowsOf xs) = mealyL rowStepL rowEndL True xs"
proof -
 have "rowsOf xs = pendingRowsL xs [] []" by (simp add: rowsOf_def pendingRowsL_def)
 then show ?thesis by (simp add: rows_scanL)
qed

subsection \<open>Initial cursor and fuel\<close>

text \<open>The unary fuel consists of a constant leading dot followed by
two copies of the input with each normalized glyph replaced by a dot.\<close>

lemma start_codeL:
 "machine_code (startBlock xs) =
    [Some (ModeC (Some False)), Some DotC] @
    map (\<lambda>_. Some DotC) xs @ map (\<lambda>_. Some DotC) xs @
    ([None, None] @ siblings_code emptyB @ fieldB DataC (encode_refs [])) @
    rows_code (rowsOf xs) @ [None, None]"
proof -
 have dots: "map (\<lambda>_. Some DotC) xs = replicate (length xs) (Some DotC)" by (induction xs) simp_all
 show ?thesis
   by (simp add: machine_code_def startBlock_def initialB_def unaryB_def dots
                 mult_2 replicate_add)
qed

lemma builds_dotsL:
 "(\<lambda>xs. set xs \<subseteq> S) \<turnstile>\<^sub>L (listL e) \<longmapsto> (\<lambda>xs. listL g (map (\<lambda>_. Some DotC) xs))"
 by (rule builds_map[where Q="\<lambda>_. True" and e=e]) (auto intro: builds_id builds_const)

lemma builds_initL:
 assumes "(\<lambda>xs. set xs \<subseteq> S) \<turnstile>\<^sub>L (listL e) \<longmapsto> (\<lambda>xs. listL g (rows_code (rowsOf xs)))"
 shows "(\<lambda>xs. set xs \<subseteq> S) \<turnstile>\<^sub>L (listL e) \<longmapsto> (\<lambda>xs. listL g (machine_code (startBlock xs)))"
 unfolding start_codeL
 by (intro builds_append builds_const builds_dotsL assms)

text \<open>The choice of an intermediate representation for normalized glyphs
does not constrain the caller's input and output alphabets. The compiler
needs its injectivity only on the finite range of normalization.\<close>

theorem builds_word_start:
 assumes syms: "finite S" and dec: "inj_on e S"
 shows "(\<lambda>xs. set xs \<subseteq> S) \<turnstile>\<^sub>L (listL e) \<longmapsto>
         (\<lambda>xs. listL g (machine_code (startBlock (normalize xs))))"
proof -
 obtain T where fin: "finite T" and closed: "\<forall>xs. set (normalize xs) \<subseteq> T"
   using normalized_alphabet by blast
 obtain u where inj: "inj_on (u :: nat \<Rightarrow> datumL) T"
   using mealy_code[OF fin] by blast
 have norm: "(\<lambda>xs. set xs \<subseteq> S) \<turnstile>\<^sub>L (listL e) \<longmapsto> (\<lambda>xs. listL u (normalize xs))"
   by (rule builds_normalize[OF syms dec])
 have rows: "(\<lambda>xs. set xs \<subseteq> T) \<turnstile>\<^sub>L (listL u) \<longmapsto>
              (\<lambda>xs. listL g (rows_code (rowsOf xs)))"
   unfolding rows_mealyL by (rule builds_mealy[OF fin inj]) simp
 show ?thesis
   by (rule builds_seq[where f=normalize, OF norm builds_initL[OF rows]]) (simp add: closed)
qed

section \<open>Input and output of the document machine\<close>

text \<open>Each source character is represented independently. The prefix word
of a list is a homomorphic image with a single terminating zero. No
auxiliary track is initialized with the result of parsing.\<close>

abbreviation sourceL where "sourceL S \<equiv> listL (symbolL S)"
abbreviation sourceBitsL where "sourceBitsL S xs \<equiv> bitsL (sourceL S xs)"
abbreviation syntaxBitsL where "syntaxBitsL t d \<equiv> bitsL (outL t (encodeDoc d))"

lemma word_bitsL:
 "bitsL (listL e xs) = concat (map (\<lambda>x. True # bitsL (e x)) xs) @ [False]"
 by (induction xs) simp_all

lemma source_injectiveL:
 "finite S \<Longrightarrow> set xs \<subseteq> S \<Longrightarrow> set ys \<subseteq> S \<Longrightarrow> sourceBitsL S xs = sourceBitsL S ys \<Longrightarrow> xs=ys"
 by (rule symbol_list_inj, assumption+, rule bitsL_inj, assumption)

lemma syntax_injectiveL:
 assumes "syntaxBitsL t (parse t xs) = syntaxBitsL t (parse t ys)"
 shows "parse t xs = parse t ys"
proof -
 have w: "encodeDoc (parse t xs) = encodeDoc (parse t ys)"
  by (rule symbol_list_inj[OF output_finite conjunct1[OF output_linear] conjunct1[OF output_linear]
       bitsL_inj[OF assms]])
 show ?thesis using arg_cong[OF w, of decodeDoc] by simp
qed

lemma source_lengthL:
 assumes "finite S" "set xs \<subseteq> S"
 shows "length (sourceBitsL S xs) \<le> Suc (symbol_widthL S) * Suc (length xs)"
 using symbol_list_bound[OF assms(1) order_refl assms(2)] by (simp; arith)

theorem builds_initial:
 assumes "finite S"
 shows "(\<lambda>xs. set xs \<subseteq> S) \<turnstile>\<^sub>L (sourceL S) \<longmapsto> (\<lambda>xs. storeL t (word_start xs))"
 unfolding word_start_def startCM_def saveCM.simps storeL.simps
 by (rule builds_fork[OF builds_nil builds_word_start[OF assms inj_symbolL[OF assms]]])

section \<open>Routing the scanner fields and consuming one fuel cell\<close>

text \<open>An active scan uses exactly the reference tape, source and
scanner word. At exhaustion only the scanner word is inspected. The
event queue and reference tape then resume their original roles.\<close>

definition scannerDomain where
 "scannerDomain t u \<equiv> reachableL t u \<and> (\<exists>d e x j z. u = ScannerStore d e x j z)"

definition nextDomainL where
 "nextDomainL t v = (case v of (d,x,z) \<Rightarrow>
    (\<exists>e j. reachableL t (ScannerStore d e x (()#j) z)))"

definition finishDomainL where
 "finishDomainL t z \<equiv> (\<exists>d e x. reachableL t (ScannerStore d e x [] z))"

definition scannerArgsL where
 "scannerArgsL t v = (case v of (d,x,z) \<Rightarrow>
   PairL (listL (symbolL (ref_alphabet t)) d)
    (PairL (listL (symbolL (ref_chars t)) x) (listL (symbolL (scanner_cells t)) z)))"

definition scannerTickL where
 "scannerTickL t v = (case v of (d,x,z) \<Rightarrow>
    listL (symbolL (scanner_cells t))
     (scan_word (compact_next t (map fst (unpack_refs d)) x (unpack_scan z))))"

type_synonym scanFieldsL =
 "nat option list \<times> (tagB + nat option) list \<times> glyphs \<times> unit list \<times> scanner_cell list"

abbreviation scannerStoreL :: "scanFieldsL \<Rightarrow> storeCM" where
 "scannerStoreL s \<equiv> ScannerStore (fst s) (fst (snd s)) (fst (snd (snd s)))
     (fst (snd (snd (snd s)))) (snd (snd (snd (snd s))))"

lemma scanner_resultL:
 assumes "P \<turnstile>\<^sub>L A \<longmapsto> B" "\<And>s. P s \<Longrightarrow> C s = B s"
 shows "P \<turnstile>\<^sub>L A \<longmapsto> C" by (rule builds_cong[OF assms(1), where f=id]) (simp_all add: assms(2))

theorem builds_scanner:
 assumes tick: "(nextDomainL t) \<turnstile>\<^sub>L (scannerArgsL t) \<longmapsto> (scannerTickL t)"
     and finish: "(finishDomainL t) \<turnstile>\<^sub>L (listL (symbolL (scanner_cells t))) \<longmapsto>
       (\<lambda>z. outL t (writeSpans (resolveRuns (fst (snd (unpack_scan z))))))"
 shows "(scannerDomain t) \<turnstile>\<^sub>L (storeL t) \<longmapsto> (decisionL t)"
proof -
 let ?R = "\<lambda>s. reachableL t (scannerStoreL s)"
 let ?A = "\<lambda>s. storeL t (scannerStoreL s)"
 let ?B = "\<lambda>s. decisionL t (scannerStoreL s)"
 let ?d = "\<lambda>s::scanFieldsL. fst s"
 let ?x = "\<lambda>s::scanFieldsL. fst (snd (snd s))"
 let ?j = "\<lambda>s::scanFieldsL. fst (snd (snd (snd s)))"
 let ?z = "\<lambda>s::scanFieldsL. snd (snd (snd (snd s)))"
 let ?F = "\<lambda>s. listL (symbolL UNIV) (?j s)"
 let ?V = "\<lambda>s. (?d s, ?x s, ?z s)"

 have raw: "P \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>s.
    PairL (moreL NilL)
      (PairL (listL (symbolL (ref_alphabet t)) (?d s))
       (PairL (listL (symbolL (block_cells t)) (fst (snd s)))
        (PairL (listL (symbolL (ref_chars t)) (?x s))
         (PairL (?F s) (listL (symbolL (scanner_cells t)) (?z s)))))))" for P
   unfolding storeL.simps by (rule builds_id)
 note fields = builds_right[OF raw]
 note refs = builds_left[OF fields]
 note rest = builds_right[OF fields]
 note queue = builds_left[OF rest]
 note body = builds_right[OF rest]
 note source = builds_left[OF body]
 note inner = builds_right[OF body]
 note fuel = builds_left[OF inner]
 note scan = builds_right[OF inner]

 have step: "?R \<turnstile>\<^sub>L ?A \<longmapsto> ?B"
 proof (rule builds_test[OF fuel])
   let ?P = "\<lambda>s. ?R s \<and> ?F s \<noteq> NilL"
   have args: "?P \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>s. scannerArgsL t (?V s))"
     unfolding scannerArgsL_def by (simp only: case_prod_conv, rule builds_fork[OF refs builds_fork[OF source scan]])
   have call: "?P \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>s. scannerTickL t (?V s))"
   proof (rule builds_seq[OF args tick])
     fix s assume h: "?P s"
     show "nextDomainL t (?V s)"
       using h by (cases "?j s") (auto simp: nextDomainL_def)
   qed
   have cell: "?P \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>s. PairL (symbolL UNIV ()) (listL (symbolL UNIV) (tl (?j s))))"
     by (rule scanner_resultL[OF fuel], rename_tac s, case_tac "?j s") simp_all
   note updated = builds_fork[OF refs builds_fork[OF queue
     builds_fork[OF source builds_fork[OF builds_right[OF cell] call]]]]
   show "?P \<turnstile>\<^sub>L ?A \<longmapsto> ?B" by (rule scanner_resultL[OF builds_fork[OF builds_nil
         builds_fork[OF builds_const[where a="moreL NilL"] updated]]],
         rename_tac s, case_tac "?j s") (simp_all add: decisionL_def scannerTickL_def)
 next
   let ?P = "\<lambda>s. ?R s \<and> ?F s = NilL"
   have emit: "?P \<turnstile>\<^sub>L ?A \<longmapsto>
       (\<lambda>s. outL t (writeSpans (resolveRuns (fst (snd (unpack_scan (?z s)))))))"
   proof (rule builds_seq[OF scan finish])
     fix s assume h: "?P s"
     show "finishDomainL t (?z s)"
       using h by (cases "?j s") (auto simp: finishDomainL_def)
   qed
   note resume = builds_fork[OF builds_const[where a="doneL NilL"] builds_fork[OF refs queue]]
   show "?P \<turnstile>\<^sub>L ?A \<longmapsto> ?B" by (rule scanner_resultL[OF builds_fork[OF emit resume]],
         rename_tac s, case_tac "?j s") (simp_all add: decisionL_def)
 qed

 let ?view = "\<lambda>u. case u of ScannerStore d e x j z \<Rightarrow> (d,e,x,j,z) | _ \<Rightarrow> ([],[],[],[],[])"
 show ?thesis by (rule builds_cong[OF step, where f="?view"]) (auto simp: scannerDomain_def)
qed

section \<open>Traversing a packed block stream\<close>

text \<open>A tag occupies one cell. A text field occupies a sequence of
scalar cells followed by an end marker, including for the empty field.
Two Boolean-state scans copy the initial field and the remaining stream
respectively. Neither scan reconstructs a list of decoded events.\<close>

type_synonym eventCellL = "tagB + nat option"

fun fieldStepL :: "bool \<Rightarrow> eventCellL \<Rightarrow> bool \<times> glyphs" where
 "fieldStepL False c = (False,[])"
| "fieldStepL True (Inr (Some x)) = (True,[x])"
| "fieldStepL True _ = (False,[])"

fun restStepL :: "bool \<Rightarrow> eventCellL \<Rightarrow> bool \<times> eventCellL list" where
 "restStepL False c = (False,[c])"
| "restStepL True (Inr None) = (False,[])"
| "restStepL True _ = (True,[])"

abbreviation eventFieldL where "eventFieldL \<equiv> mealyL fieldStepL (\<lambda>_. []) True"
abbreviation afterFieldL where "afterFieldL \<equiv> mealyL restStepL (\<lambda>_. []) True"

lemma fieldStepL_end [simp]: "mealyL fieldStepL (\<lambda>_. []) False w = []" by (induction w) simp_all
lemma restStepL_end [simp]: "mealyL restStepL (\<lambda>_. []) False w = w" by (induction w) simp_all

lemma eventFieldL_correct: "eventFieldL (pack_events (Inr x#es)) = x"
 unfolding pack_events.simps by (induction x) simp_all
lemma afterFieldL_correct: "afterFieldL (pack_events (Inr x#es)) = pack_events es"
 unfolding pack_events.simps by (induction x) simp_all

lemma events_empty_iff [simp]: "pack_events es = [] \<longleftrightarrow> es = []"
 by (cases es rule: pack_events.cases) auto

lemma events_tag:
 assumes "pack_events es \<noteq> []" "hd (pack_events es) = Inl tag"
 shows "\<exists>rs. es = Inl tag#rs"
 using assms by (cases es rule: pack_events.cases) (auto simp: hd_append hd_map split: if_splits)

lemma events_field:
 assumes "pack_events es \<noteq> []" "hd (pack_events es) = Inr c"
 shows "\<exists>x rs. es = Inr x#rs"
 using assms by (cases es rule: pack_events.cases) auto

section \<open>Initial scanner and countdown\<close>

text \<open>The bracket tape includes an implicit cursor entry. Initially
its three unary fields all have the same length as the scalar word.
A constant map constructs each such field and the countdown.\<close>

lemma builds_repeated:
 assumes xs: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. listL e (x s))"
 shows "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. listL g (replicate (length (x s)) b))"
proof -
 have rep: "map (\<lambda>_. b) ys = replicate (length ys) b" for ys by (induction ys) simp_all
 have "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. listL g (map (\<lambda>_. b) (x s)))"
    by (rule builds_map[OF xs, where Q="\<lambda>_. True"]) (auto intro: builds_const)
 then show ?thesis by (simp only: rep)
qed

lemma initial_scanner_word:
 "enc_scanner x (Scan x lf [] 0 [] 0) =
    [Inl lf] @ replicate (length x) (Inr (Inl AdvanceRaw)) @
    replicate (length x) (Inr (Inl LowerHeight)) @
    replicate (length x) (Inr (Inl LowerEpoch)) @
    [Inr (Inl (BracketFlag False)), Inr (Inr BeginStack)]"
 by (simp add: enc_scanner_def bracket_code_def)

lemma builds_initial_scanner:
 assumes xs: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. listL e (x s))"
 shows "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. listL g (enc_scanner (x s) (Scan (x s) lf [] 0 [] 0)))"
 unfolding initial_scanner_word
 by (rule builds_append, rule builds_const,
     rule builds_append, rule builds_repeated[OF xs],
     rule builds_append, rule builds_repeated[OF xs],
     rule builds_append, rule builds_repeated[OF xs], rule builds_const)

section \<open>Projections of the stored event stream\<close>

type_synonym eventPairL = "tape \<times> glyphs event list"

abbreviation eventBankL :: "eventPairL \<Rightarrow> storeCM" where
 "eventBankL s \<equiv> EventStore (encode_refs (fst s)) (pack_events (snd s))"

abbreviation eventCodeL where "eventCodeL t s \<equiv> storeL t (eventBankL s)"
abbreviation eventNextL where "eventNextL t s \<equiv> decisionL t (eventBankL s)"

lemma eventPartsL:
 "P \<turnstile>\<^sub>L (eventCodeL t) \<longmapsto> (\<lambda>s. listL (symbolL (ref_alphabet t)) (encode_refs (fst s)))"
 "P \<turnstile>\<^sub>L (eventCodeL t) \<longmapsto> (\<lambda>s. listL (symbolL (block_cells t)) (pack_events (snd s)))"
 unfolding storeL.simps
 by (rule builds_left[OF builds_right[OF builds_id]],
     rule builds_right[OF builds_right[OF builds_id]])

lemma eventConsL:
 assumes nz: "\<And>s. P s \<Longrightarrow> pack_events (snd s) \<noteq> []"
 shows "P \<turnstile>\<^sub>L (eventCodeL t) \<longmapsto> (\<lambda>s.
    PairL (symbolL (block_cells t) (hd (pack_events (snd s))))
      (listL (symbolL (block_cells t)) (tl (pack_events (snd s)))))"
proof (rule builds_cong[OF eventPartsL(2), where f=id and P=P])
 fix s assume "P s"
 then show "P (id s)" by simp
next
 fix s assume "P s"
 show "eventCodeL t s = eventCodeL t (id s)" by simp
next
 fix s assume p: "P s"
 show "PairL (symbolL (block_cells t) (hd (pack_events (snd s))))
      (listL (symbolL (block_cells t)) (tl (pack_events (snd s)))) =
    listL (symbolL (block_cells t)) (pack_events (snd (id s)))"
   using nz[OF p] by (cases "pack_events (snd s)") auto
qed

section \<open>Three event decisions\<close>

lemma eventPassL:
 fixes d :: "bool \<Rightarrow> eventCellL \<Rightarrow> bool \<times> 'b list"
 assumes valid: "\<And>s. P s \<Longrightarrow> set (pack_events (snd s)) \<subseteq> block_cells t"
 shows "P \<turnstile>\<^sub>L (eventCodeL t) \<longmapsto>
    (\<lambda>s. listL g (mealyL d (\<lambda>_. []) True (pack_events (snd s))))"
proof -
 have scan: "(\<lambda>w. set w \<subseteq> block_cells t) \<turnstile>\<^sub>L (listL (symbolL (block_cells t))) \<longmapsto>
                  (\<lambda>w. listL g (mealyL d (\<lambda>_. []) True w))"
   by (rule builds_mealy[OF pack_finite inj_symbolL[OF pack_finite]]) simp
 show ?thesis
   by (rule builds_seq[where f="\<lambda>s. pack_events (snd s)", OF eventPartsL(2) scan valid])
qed

lemma builds_event_tag:
 assumes nz: "\<And>s. P s \<Longrightarrow> pack_events (snd s) \<noteq> []"
     and tag: "\<And>s. P s \<Longrightarrow> hd (pack_events (snd s)) = Inl a"
 shows "P \<turnstile>\<^sub>L (eventCodeL t) \<longmapsto> (eventNextL t)"
proof -
 have raw: "P \<turnstile>\<^sub>L (eventCodeL t) \<longmapsto> (\<lambda>s. PairL (outL t [outTag a])
      (storeL t (EventStore (encode_refs (fst s)) (tl (pack_events (snd s))))))"
   unfolding storeL.simps
   by (rule builds_fork, rule builds_const, rule builds_fork, rule builds_const,
       rule builds_fork, rule eventPartsL(1)[unfolded storeL.simps],
       rule builds_right[OF eventConsL[OF nz, unfolded storeL.simps]])
 have eq: "eventNextL t s = PairL (outL t [outTag a])
      (storeL t (EventStore (encode_refs (fst s)) (tl (pack_events (snd s)))))"
   if p: "P s" for s
 proof -
  obtain es where es: "snd s = Inl a#es" using events_tag[OF nz[OF p] tag[OF p]] by blast
  have tail: "tl (pack_events (snd s)) = pack_events es" by (simp add: es)
  show ?thesis by (simp only: tail) (simp add: decisionL_def es del: pack_events.simps)
 qed
 show ?thesis by (rule builds_cong[OF raw, where f=id]) (simp_all add: eq)
qed

lemma builds_event_field:
 assumes valid: "\<And>s. P s \<Longrightarrow> set (pack_events (snd s)) \<subseteq> block_cells t"
     and nz: "\<And>s. P s \<Longrightarrow> pack_events (snd s) \<noteq> []"
     and code: "\<And>s. P s \<Longrightarrow> hd (pack_events (snd s)) = Inr c"
 shows "P \<turnstile>\<^sub>L (eventCodeL t) \<longmapsto> (eventNextL t)"
proof -
 let ?x = "\<lambda>s. eventFieldL (pack_events (snd s))"
 let ?rs = "\<lambda>s. afterFieldL (pack_events (snd s))"
 let ?start = "\<lambda>s. ScannerStore (encode_refs (fst s)) (?rs s) (?x s)
        (replicate (length (?x s)) ()) (enc_scanner (?x s) (Scan (?x s) lf [] 0 [] 0))"
 have field: "P \<turnstile>\<^sub>L (eventCodeL t) \<longmapsto> (\<lambda>s. listL (symbolL (ref_chars t)) (?x s))"
   by (rule eventPassL[OF valid])
 have rest: "P \<turnstile>\<^sub>L (eventCodeL t) \<longmapsto> (\<lambda>s. listL (symbolL (block_cells t)) (?rs s))"
   by (rule eventPassL[OF valid])
 have raw: "P \<turnstile>\<^sub>L (eventCodeL t) \<longmapsto> (\<lambda>s. PairL (outL t []) (storeL t (?start s)))"
   unfolding storeL.simps(3)
   by (rule builds_fork, rule builds_const, rule builds_fork, rule builds_const,
       rule builds_fork, rule eventPartsL(1), rule builds_fork, rule rest,
       rule builds_fork, rule field, rule builds_fork,
       rule builds_repeated[OF field], rule builds_initial_scanner[OF field])
 have eq: "eventNextL t s = PairL (outL t []) (storeL t (?start s))" if p: "P s" for s
 proof -
  obtain x es where es: "snd s = Inr x#es" using events_field[OF nz[OF p] code[OF p]] by blast
  show ?thesis by (simp add: decisionL_def es eventFieldL_correct afterFieldL_correct
    del: pack_events.simps)
 qed
 show ?thesis by (rule builds_cong[OF raw, where f=id]) (simp_all add: eq)
qed

lemma builds_event_word:
 "(\<lambda>s. set (pack_events (snd s)) \<subseteq> block_cells t) \<turnstile>\<^sub>L (eventCodeL t) \<longmapsto> (eventNextL t)"
proof (rule builds_test[OF eventPartsL(2)])
 let ?w = "\<lambda>s::eventPairL. pack_events (snd s)"
 let ?e = "symbolL (block_cells t)"
 let ?C = "\<lambda>s. set (?w s) \<subseteq> block_cells t \<and> listL ?e (?w s) \<noteq> NilL"
 have nz: "\<And>s. ?C s \<Longrightarrow> ?w s \<noteq> []" by auto
 show "?C \<turnstile>\<^sub>L (eventCodeL t) \<longmapsto> (eventNextL t)"
 proof (rule builds_cases[OF builds_left[OF eventConsL[OF nz, where t=t]]
             pack_finite inj_symbolL[OF pack_finite]])
  fix s assume p: "?C s"
  show "hd (?w s) \<in> block_cells t" using hd_in_set[OF nz[OF p]] p by blast
 next
  fix i assume "i \<in> block_cells t"
  show "(\<lambda>s. ?C s \<and> hd (?w s) = i) \<turnstile>\<^sub>L (eventCodeL t) \<longmapsto> (eventNextL t)"
  proof (cases i)
   case (Inl a)
   show ?thesis by (rule builds_event_tag[where a=a]) (auto intro: nz simp: Inl)
  next
   case (Inr c)
   show ?thesis by (rule builds_event_field[where c=c]) (auto intro: nz simp: Inr)
  qed
 qed
next
 let ?w = "\<lambda>s::eventPairL. pack_events (snd s)"
 let ?E = "\<lambda>s. set (?w s) \<subseteq> block_cells t \<and> listL (symbolL (block_cells t)) (?w s) = NilL"
 have empty: "snd s = []" if "?E s" for s
 proof -
  have "?w s = []" using that by (cases "?w s") auto
  then show ?thesis by simp
 qed
 have eq: "eventNextL t s = NilL" if p: "?E s" for s
   by (simp add: decisionL_def empty[OF p] del: pack_events.simps)
 show "?E \<turnstile>\<^sub>L (eventCodeL t) \<longmapsto> (eventNextL t)"
   by (rule builds_cong[OF builds_nil[where P="?E" and A="eventCodeL t"], where f=id])
      (simp_all only: id_apply eq)
qed

text \<open>The inverse below only reindexes the correctness statement.
The program obtained above operates directly on the packed words.\<close>

fun eventDecodeL :: "storeCM \<Rightarrow> eventPairL" where
 "eventDecodeL (EventStore d w) = (unpack_refs d, unpack_events w)"
| "eventDecodeL _ = ([],[])"

theorem builds_events: "(eventDomain t) \<turnstile>\<^sub>L (storeL t) \<longmapsto> (decisionL t)"
 by (rule builds_cong[OF builds_event_word[where t=t], where f=eventDecodeL])
    (auto simp: eventDomain_def)

section \<open>Selecting the pieces and framing the output of inline resolution\<close>

abbreviation spansL where
 "spansL t \<equiv> listL (symbolL (span_alphabet (ref_chars t)))"

definition resolveDomainL where
 "resolveDomainL t ps \<equiv> set (enc_stack ps) \<subseteq> span_alphabet (ref_chars t) \<and>
    (\<forall>p\<in>set ps. run_canonical p)"

text \<open>A projection on the disjoint scanner alphabet discards the previous
character and bracket cells. It reads neither the shape of pieces nor
the depth of the bracket stack.\<close>

fun selectSpanL :: "unit \<Rightarrow> scanner_cell \<Rightarrow> unit \<times> span_cell list" where
 "selectSpanL q (Inr (Inr c)) = ((),[c])"
| "selectSpanL q _ = ((),[])"

abbreviation spanStreamL where
 "spanStreamL \<equiv> mealyL selectSpanL (\<lambda>_. []) ()"

lemma spanStreamL_scanner:
 "spanStreamL (enc_scanner xs s) = enc_stack (pieces s)"
proof -
 have keep: "spanStreamL (map Inr (map Inr vs)) = vs" for vs by (induction vs) simp_all
 have drop: "spanStreamL (map Inr (map Inl bs) @ vs) = spanStreamL vs" for bs vs
   by (induction bs) simp_all
 show ?thesis
   by (simp only: enc_scanner_def map_append mealyL.simps selectSpanL.simps
                  snd_conv fst_conv append_Nil drop keep)
qed

abbreviation finalPiecesL where "finalPiecesL z \<equiv> fst (snd (unpack_scan z))"

lemma finish_fieldsL:
 assumes state: "finishDomainL t z"
 shows "set z \<subseteq> scanner_cells t"
       "spanStreamL z = enc_stack (finalPiecesL z)"
       "resolveDomainL t (finalPiecesL z)"
       "set (enc_nodes (resolveRuns (finalPiecesL z))) \<subseteq> span_alphabet (ref_chars t)"
proof -
 obtain d e xs where r: "reachableL t (ScannerStore d e xs [] z)"
   using state unfolding finishDomainL_def by blast
 have valid: "valid_ref_word t xs" and mem: "set z \<subseteq> scanner_cells t"
   using reachableL_valid[OF r] by simp_all
 show "set z \<subseteq> scanner_cells t" by (rule mem)
 obtain q where c: "canonicalCM t q" and eq: "ScannerStore d e xs [] z = saveCM q"
   using reachableL_task[OF r] by blast
 obtain ds es n s where q: "q = Scanning ds es xs n s" and z: "z = enc_scanner xs s"
   using eq by (cases q) auto
 obtain i where i: "i \<le> length xs" and s: "s = scanned t (map fst ds) xs i"
   using c unfolding q canonicalCM.simps by (metis add_leD2 order_refl)
 have canonical: "\<forall>p\<in>set (pieces s). run_canonical p"
   by (rule scanner_bracket_bound(4)[OF nextInline_suffix i s])
 have alphabet: "valid_stack (ref_chars t) (pieces s)"
   unfolding s by (rule scan_letters[OF valid])
 have pieces: "finalPiecesL z = pieces s"
   unfolding z unpack_scan_inverse[OF canonical] squash_def by simp
 show "spanStreamL z = enc_stack (finalPiecesL z)"
   unfolding pieces by (simp only: z spanStreamL_scanner)
 show "resolveDomainL t (finalPiecesL z)"
   unfolding pieces resolveDomainL_def by (rule conjI[OF enc_stack_alphabet[OF alphabet] canonical])
 show "set (enc_nodes (resolveRuns (finalPiecesL z))) \<subseteq> span_alphabet (ref_chars t)"
   unfolding pieces by (rule enc_nodes_alphabet[OF reduce_letters[OF alphabet]])
qed

theorem builds_finish:
 assumes resolve: "(resolveDomainL t) \<turnstile>\<^sub>L
     (\<lambda>ps. spansL t (enc_stack ps)) \<longmapsto> (\<lambda>ps. spansL t (enc_nodes (resolveRuns ps)))"
 shows "(finishDomainL t) \<turnstile>\<^sub>L (listL (symbolL (scanner_cells t))) \<longmapsto>
   (\<lambda>z. outL t (writeSpans (resolveRuns (finalPiecesL z))))"
proof -
 let ?P = "finishDomainL t"
 let ?A = "listL (symbolL (scanner_cells t))"
 let ?nodes = "\<lambda>z. enc_nodes (resolveRuns (finalPiecesL z))"
 have stream: "?P \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>z. spansL t (spanStreamL z))"
   by (rule builds_weaken[OF builds_mealy[OF scanner_cells_finite
      inj_symbolL[OF scanner_cells_finite]]]) (simp_all add: finish_fieldsL(1))
 have stack: "?P \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>z. spansL t (enc_stack (finalPiecesL z)))"
   by (rule scanner_resultL[OF stream]) (simp add: finish_fieldsL(2))
 have nodes: "?P \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>z. spansL t (?nodes z))"
   by (rule builds_seq[where f=finalPiecesL, OF stack resolve]) (rule finish_fieldsL(3))
 note finite = finite_span_alphabet[OF finite_ref_chars]
 have translate: "(\<lambda>c. c \<in> span_alphabet (ref_chars t)) \<turnstile>\<^sub>L
       (symbolL (span_alphabet (ref_chars t))) \<longmapsto> (\<lambda>c. symbolL (output_cells t) (outSpan (Some c)))"
   by (rule builds_finite[OF finite inj_symbolL[OF finite]])
 have body: "?P \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>z. outL t (map (\<lambda>c. outSpan (Some c)) (?nodes z)))"
   by (rule builds_map[where h="\<lambda>c. outSpan (Some c)" and f="symbolL (output_cells t)",
       OF nodes translate]) (auto dest: finish_fieldsL(4))
 have last: "?P \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>_. outL t [outSpan None])" by (rule builds_const)
 show ?thesis unfolding writeSpans_def by (rule builds_append[OF body last])
qed

section \<open>Routing by the outer constructor\<close>

definition blockDomainL where
 "blockDomainL t b \<equiv> reachableL t (BlockStore (machine_code b))"

abbreviation blockInputL where
 "blockInputL t b \<equiv> sourceL (machine_alphabet t) (machine_code b)"

definition blockTickL where
 "blockTickL t b =
   (case block_step t b of
      Some u \<Rightarrow> PairL (outL t []) (storeL t (BlockStore (machine_code u)))
    | None \<Rightarrow> PairL (outL t (fst (handover b))) (storeL t (saveCM (snd (handover b)))))"

lemma blockTickL_correct:
 "decisionL t (BlockStore (machine_code b)) = blockTickL t b"
 unfolding decisionL_def blockTickL_def
 by (cases "handover b") (simp split: option.splits)

lemma builds_blocks:
 assumes block: "(blockDomainL t) \<turnstile>\<^sub>L (blockInputL t) \<longmapsto> (blockTickL t)"
 shows "(\<lambda>u. reachableL t u \<and> (\<exists>w. u=BlockStore w)) \<turnstile>\<^sub>L (storeL t) \<longmapsto> (decisionL t)"
proof -
 let ?P = "\<lambda>u. reachableL t u \<and> (\<exists>w. u=BlockStore w)"
 let ?f = "\<lambda>u. case u of BlockStore w \<Rightarrow> unpack_machine w | _ \<Rightarrow> startBlock []"
 have code: "u = BlockStore (machine_code (?f u))" if cond: "?P u" for u
 proof -
  obtain q where q: "u = saveCM q" using reachableL_task[OF conjunct1[OF cond]] by blast
  show ?thesis using q cond by (cases q) auto
 qed
 have sub: "blockDomainL t (?f u)" if "?P u" for u
    unfolding blockDomainL_def using code[OF that] that by metis
 have get: "?P \<turnstile>\<^sub>L (storeL t) \<longmapsto> (\<lambda>u. blockInputL t (?f u))"
 proof -
  have b: "?P \<turnstile>\<^sub>L (storeL t) \<longmapsto> (\<lambda>u. PairL NilL (blockInputL t (?f u)))"
  proof (rule builds_replace[OF builds_id])
   fix u assume a: "?P u"
   show "storeL t u = PairL NilL (blockInputL t (?f u))"
    using arg_cong[OF code[OF a], of "storeL t"] by (simp only: storeL.simps)
  qed
  show ?thesis by (rule builds_right[OF b])
 qed
 show ?thesis
 proof (rule builds_replace[OF builds_seq[OF get block sub]])
  fix u assume a: "?P u"
  show "blockTickL t (?f u) = decisionL t u"
   using arg_cong[OF code[OF a], of "decisionL t"] by (simp only: blockTickL_correct)
 qed
qed

theorem builds_phases:
 assumes block: "(blockDomainL t) \<turnstile>\<^sub>L (blockInputL t) \<longmapsto> (blockTickL t)"
     and scan: "(scannerDomain t) \<turnstile>\<^sub>L (storeL t) \<longmapsto> (decisionL t)"
 shows "(reachableL t) \<turnstile>\<^sub>L (storeL t) \<longmapsto> (decisionL t)"
proof -
 let ?tag = "\<lambda>u. case storeL t u of NilL \<Rightarrow> NilL | PairL a b \<Rightarrow> a"
 let ?rest = "\<lambda>u. case storeL t u of NilL \<Rightarrow> NilL | PairL a b \<Rightarrow> b"
 have tag: "P \<turnstile>\<^sub>L (storeL t) \<longmapsto> ?tag" for P
   by (rule builds_left[where C="?rest"], rule builds_replace[OF builds_id],
       rename_tac u, case_tac u) simp_all
 show ?thesis
   apply (rule builds_equal[OF tag, where a=NilL])
   subgoal by (rule builds_weaken[OF builds_blocks[OF block]], rename_tac u, case_tac u) auto
   apply (rule builds_equal[OF tag, where a="doneL NilL"])
   subgoal by (rule builds_weaken[OF builds_events], rename_tac u, case_tac u)
     (auto intro: reachableL_event)
   by (rule builds_weaken[OF scan], rename_tac u, case_tac u)
     (auto simp: scannerDomain_def)
qed

end
