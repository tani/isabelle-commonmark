theory Initial_G
 imports Normalization_G LBATG_Productions.Composition_G
begin

section \<open>Line boundaries and the final open row\<close>

abbreviation scalarCodeG where "scalarCodeG \<equiv> symbolL {..1114111::nat}"
definition rowKeyG where
 "rowKeyG a = (case a of None \<Rightarrow> NilL | Some c \<Rightarrow> doneL (scalarCodeG c))"

definition rowRuleG where
 "rowRuleG q a = (case a of None \<Rightarrow> (True,Some (rowEndL q))
    | Some c \<Rightarrow> (fst (rowStepL q c),Some (snd (rowStepL q c))))"

definition rowKeysG where
 "rowKeysG letters = List.product [True,False] (None # map Some letters)"

definition rowTableG where
 "rowTableG letters = map (\<lambda>(q,a). (PairL (wire q) (rowKeyG a),
     (wire (fst (rowRuleG q a)),map_option (listL treeCode) (snd (rowRuleG q a)))))
      (rowKeysG letters)"

definition rowWidthG where
 "rowWidthG letters = Max (insert 1 ((\<lambda>(q,a).
    Suc \<parallel>listL treeCode (the (snd (rowRuleG q a)))\<parallel>) ` set (rowKeysG letters)))"

definition rowScanG where
 "rowScanG letters = (scanG (rowTableG letters) (wire True), scanWidthG 3 (rowWidthG letters))"

lemma rowWordG:
 "concat (scanWordG rowRuleG q (map Some xs @ [None])) = mealyL rowStepL rowEndL q xs"
 by (induction xs arbitrary: q) (simp_all add: rowRuleG_def)

lemma rowScan_atG:
 assumes dom: "set xs \<subseteq> set letters" and valid: "set letters \<subseteq> {..1114111}"
 shows "atG (rowScanG letters) (listL rowKeyG (map Some xs @ [None]))
        (listL (listL treeCode) (scanWordG rowRuleG True (map Some xs @ [None])))"
proof -
 let ?key = "\<lambda>(q,a). PairL (wire (q::bool)) (rowKeyG a)"
 have inj: "inj_on ?key (set (rowKeysG letters))"
   using valid unfolding inj_on_def rowKeysG_def
   by (auto simp: rowKeyG_def wire_bool_def symbolL_def treeCode_eq split: option.splits if_splits)
 have member: "(q,a) \<in> set (rowKeysG letters)" if "a \<in> set (map Some xs @ [None])" for q a
   using that dom by (cases q) (auto simp: rowKeysG_def)
 show ?thesis unfolding atG_def rowScanG_def fst_conv snd_conv
 proof (rule scanG_correct)
   fix q a assume h: "a \<in> set (map Some xs @ [None])"
   show "map_of (rowTableG letters) (PairL (wire q) (rowKeyG a)) =
      Some (wire (fst (rowRuleG q a)),map_option (listL treeCode) (snd (rowRuleG q a)))"
     using map_keyG[OF inj member[OF h, of q], where F="\<lambda>(q,a).
       (wire (fst (rowRuleG q a)),map_option (listL treeCode) (snd (rowRuleG q a)))"]
     by (simp only: rowTableG_def split_beta fst_conv snd_conv case_prod_unfold)
 next
   show "\<And>q. \<parallel>wire (q::bool)\<parallel> \<le> 3" by (simp add: wire_bool_def split: if_splits)
 next
   fix q a b assume a: "a \<in> set (map Some xs @ [None])" and b: "snd (rowRuleG q a) = Some b"
   show "Suc \<parallel>listL treeCode b\<parallel> \<le> rowWidthG letters"
     unfolding rowWidthG_def by (rule Max_ge, simp, rule insertI2,
       rule image_eqI[OF _ member[OF a, of q]]) (simp add: b)
 qed
qed

definition markRowsG where
 "markRowsG = appendProgramG
    (mapProgramG (pairProgramG (constProgramG NilL) (IdL,1)))
    (constProgramG (listL rowKeyG [None]))"

definition rowsProgramG where
 "rowsProgramG letters = seqProgramG markRowsG (seqProgramG (rowScanG letters) (flattenG,81))"

lemma rowsProgram_atG:
 assumes dom: "set xs \<subseteq> set letters" and valid: "set letters \<subseteq> {..1114111}"
 shows "atG (rowsProgramG letters) (listL scalarCodeG xs) (listL treeCode (rows_code (rowsOf xs)))"
proof -
 have mark: "atG markRowsG (listL scalarCodeG xs) (listL rowKeyG (map Some xs @ [None]))"
   unfolding markRowsG_def
   apply (rule append_atG[OF _ const_atG])
   apply (subst listL_map)
   apply (rule map_atG)
   by (simp only: comp_apply rowKeyG_def option.case, rule pair_atG[OF const_atG])
      (simp add: atG_def evalL.id)
 show ?thesis unfolding rowsProgramG_def rows_mealyL rowWordG[symmetric]
   by (rule seq_atG[OF mark seq_atG[OF rowScan_atG[OF dom valid]]])
      (simp only: atG_def fst_conv snd_conv flattenG_eval)
qed

definition dotsProgramG where
 "dotsProgramG = mapProgramG (constProgramG (treeCode (Some DotC)))"

definition openProgramG where
 "openProgramG letters =
   pairProgramG (pairProgramG (constProgramG NilL)
    (appendProgramG (constProgramG (listL treeCode [Some (ModeC (Some False)), Some DotC]))
     (appendProgramG dotsProgramG (appendProgramG dotsProgramG
      (appendProgramG (constProgramG (listL treeCode
        ([None,None] @ siblings_code emptyB @ fieldB DataC (encode_refs []))))
       (appendProgramG (rowsProgramG letters) (constProgramG (listL treeCode [None,None::bcell option]))))))))
    (constProgramG NilL)"

lemma openProgram_atG:
 assumes dom: "set xs \<subseteq> set letters" and valid: "set letters \<subseteq> {..1114111}"
 shows "atG (openProgramG letters) (listL scalarCodeG xs)
    (PairL (PairL NilL (listL treeCode (machine_code (startBlock xs)))) NilL)"
proof -
 have dots: "atG dotsProgramG (listL scalarCodeG xs) (listL treeCode (map (\<lambda>_. Some DotC) xs))"
   unfolding dotsProgramG_def listL_map by (rule map_atG) (rule const_atG)
 show ?thesis unfolding openProgramG_def start_codeL
   by (rule pair_atG[OF pair_atG[OF const_atG
       append_atG[OF const_atG append_atG[OF dots append_atG[OF dots append_atG[OF const_atG
        append_atG[OF rowsProgram_atG[OF dom valid] const_atG]]]]]] const_atG])
qed

theorem openProgram_correct:
 assumes dom: "set xs \<subseteq> set letters" and valid: "set letters \<subseteq> {..1114111}" and norm: "normalize xs = xs"
 shows "atG (openProgramG letters) (listL scalarCodeG xs) (frameL t (word_start xs,[]))"
proof -
 have admissible: "validCM t (word_start xs)" by (rule word_live(1)[OF word_at.start])
 have codes: "listL (symbolL A) ys = listL treeCode ys" if "set ys \<subseteq> A" for ys A
   using that by (induction ys) (auto simp: symbolL_def)
 have ok: "set (machine_code (startBlock xs)) \<subseteq> machine_alphabet t"
   using admissible by (simp add: word_start_def startCM_def norm)
 show ?thesis unfolding frameL_def fst_conv snd_conv word_start_def startCM_def norm saveCM.simps
   storeL.simps listL.simps codes[OF ok] by (rule openProgram_atG[OF dom valid])
qed

definition checkRowsG where
 "checkRowsG input = (let xs = map (\<lambda>b. if b then 65 else 10) input; p = openProgramG [10,65] in
    evaluateG (applyG p DrainG) 1024 (listL scalarCodeG xs) =
      Some (bitsL (PairL (PairL NilL (listL treeCode (machine_code (startBlock xs)))) NilL)))"

ML \<open>
 val _ = if List.all @{code checkRowsG} [[],[false],[true],[true,false],[false,false],[true,false,true]]
   then () else error "Initial document frame differs from the block machine"
\<close>

end
