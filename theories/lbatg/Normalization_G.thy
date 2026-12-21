theory Normalization_G
  imports LBATG_Productions.Execute_G CommonMark_Local.CommonMark_Classical
begin

section \<open>CommonMark scalar and line ending rules\<close>

text \<open>The inherited bit records a preceding carriage return. A following
  line feed is consumed without emitting a second newline.\<close>
definition normalizeRuleG :: "bool \<Rightarrow> nat \<Rightarrow> bool \<times> nat option" where
 "normalizeRuleG cr c = (c=13,
    if cr \<and> c=lf then None else Some (if c=13 then lf else scalar c))"

theorem normalizeRuleG_correct:
 "scanWordG normalizeRuleG False xs = normalize xs"
proof -
 have "scanWordG normalizeRuleG cr xs = mealyL normStepL (\<lambda>_. []) cr xs" for cr
   by (induction xs arbitrary: cr) (simp_all add: normalizeRuleG_def normStepL_def split: if_splits)
 then show ?thesis by (simp add: normalize_mealy)
qed

definition normRowsG where
 "normRowsG e f letters =
     map (\<lambda>(cr,c). (PairL (wire cr) (e c),
        (wire (fst (normalizeRuleG cr c)),map_option f (snd (normalizeRuleG cr c)))))
       (List.product [False,True] letters)"

lemma map_keyG:
 assumes "inj_on key (set xs)" "y \<in> set xs"
 shows "map_of (map (\<lambda>x. (key x, F x)) xs) (key y) = Some (F y)"
 using assms by (induction xs) (auto simp: inj_on_def split: if_splits)

lemma normLookupG:
 assumes inj: "inj_on e (set letters)" and a: "c \<in> set letters"
 shows "map_of (normRowsG e f letters) (PairL (wire cr) (e c)) =
     Some (wire (fst (normalizeRuleG cr c)),map_option f (snd (normalizeRuleG cr c)))"
proof -
 let ?key = "\<lambda>(q,x). PairL (wire (q::bool)) (e x)"
 let ?rows = "List.product [False,True] letters"
 have member: "(cr,c) \<in> set ?rows" using a by (cases cr) auto
 have keys: "inj_on ?key (set ?rows)"
 proof (rule inj_onI)
   fix x y assume x: "x \<in> set ?rows" and y: "y \<in> set ?rows" and eq: "?key x = ?key y"
   have "snd x \<in> set letters" "snd y \<in> set letters" using x y by auto
   then have "snd x = snd y" using eq by (intro inj_onD[OF inj]) (simp_all add: split_beta)
   moreover have "fst x = fst y" using eq
     by (cases "fst x"; cases "fst y"; simp add: split_beta)
   ultimately show "x=y" by (simp add: prod_eq_iff)
 qed
 show ?thesis using map_keyG[OF keys member, where F="\<lambda>(q,x).
     (wire (fst (normalizeRuleG q x)),map_option f (snd (normalizeRuleG q x)))"]
   by (simp only: normRowsG_def split_beta fst_conv snd_conv case_prod_unfold)
qed

definition normalizeExprG where
 "normalizeExprG e f letters = scanG (normRowsG e f letters) (wire False)"

theorem normalizeExprG_correct:
 assumes inj: "inj_on e (set letters)" and xs: "set xs \<subseteq> set letters"
 and width: "\<And>c. c \<le> 1114111 \<Longrightarrow> \<parallel>f c\<parallel> \<le> B"
 shows "(scanWidthG 3 (Suc B) * \<parallel>listL e xs\<parallel>) \<turnstile>\<^sub>E
    (normalizeExprG e f letters) : (listL e xs) \<Down> (listL f (normalize xs))"
 unfolding normalizeExprG_def normalizeRuleG_correct[symmetric]
proof (rule scanG_correct)
 show "\<And>q a. a \<in> set xs \<Longrightarrow> map_of (normRowsG e f letters) (PairL (wire q) (e a)) =
       Some (wire (fst (normalizeRuleG q a)),map_option f (snd (normalizeRuleG q a)))"
   using xs normLookupG[OF inj] by blast
 show "\<And>q. \<parallel>wire (q::bool)\<parallel> \<le> 3" by (simp add: wire_bool_def split: if_splits)
 fix q a b assume "a \<in> set xs" "snd (normalizeRuleG q a) = Some b"
 then have "b \<le> 1114111" by (auto simp: normalizeRuleG_def scalar_range split: if_splits)
 then show "Suc \<parallel>f b\<parallel> \<le> Suc B" by (simp add: width)
qed

export_code normalizeExprG checking SML

text \<open>Exercise the generated one-head machine on the two-symbol
  line-ending alphabet. Each surviving newline is encoded by True.\<close>
definition checkNewlinesG where
 "checkNewlinesG input =
   (let xs = map (\<lambda>b. if b then lf else 13) input; e = \<lambda>c. wire (c=lf);
        p = normalizeExprG e e [13,lf];
        g = PassG p (scanWidthG 3 4) (StreamG IdL 1)
    in runLocalG 2000000 g (listL e xs) = evaluateG g 500 (listL e xs) \<and>
       evaluateG g 500 (listL e xs) = Some (map (\<lambda>c. c=lf) (normalize xs)))"

ML \<open>
  val _ = if List.all @{code checkNewlinesG}
      [[],[false],[true],[false,true],[false,false,true],[true,false]]
    then () else error "Generated normalization machine failed"
\<close>

end
