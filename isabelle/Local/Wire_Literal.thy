theory Wire_Literal
imports Wire_Openings Wire_Cursor
begin

section \<open>Literal block lines\<close>

fun actionFieldsW :: "action \<Rightarrow> nat \<times> glyphs" where
 "actionFieldsW (Keep xs) = (0,xs)"
| "actionFieldsW (FinalLine xs) = (1,xs)"
| "actionFieldsW CloseFence = (2,[])"
| "actionFieldsW Leave = (3,[])"

instantiation action :: coded
begin
definition wire_action where "wire a = wire (actionFieldsW a)"
instance ..
end

lemma C_actionFieldsW [wired]: "C A a \<Longrightarrow> C A (\<lambda>s. actionFieldsW (a s))"
 unfolding wire_action_def by assumption

lemma C_Keep [wired]: "C A xs \<Longrightarrow> C A (\<lambda>s. Keep (xs s))"
 unfolding wire_action_def actionFieldsW.simps by wire

lemma C_FinalLine [wired]: "C A xs \<Longrightarrow> C A (\<lambda>s. FinalLine (xs s))"
 unfolding wire_action_def actionFieldsW.simps by wire

lemma C_case_action [wired]:
 assumes a: "C A a" and k: "C A (\<lambda>s. k s (snd (actionFieldsW (a s))))"
  and f: "C A (\<lambda>s. f s (snd (actionFieldsW (a s))))" and c: "C A c" and l: "C A l"
 shows "C A (\<lambda>s. case a s of
           Keep xs \<Rightarrow> k s xs | FinalLine xs \<Rightarrow> f s xs | CloseFence \<Rightarrow> c s | Leave \<Rightarrow> l s)"
proof -
 have sel: "C A (\<lambda>s. if fst (actionFieldsW (a s))=0 then k s (snd (actionFieldsW (a s)))
       else if fst (actionFieldsW (a s))=1 then f s (snd (actionFieldsW (a s)))
       else if fst (actionFieldsW (a s))=2 then c s else l s)"
   by (wire a k f c l)
 show ?thesis by (rule builds_change[OF sel], rename_tac s, case_tac "a s") simp_all
qed

lemma C_untilBlank [wired]: "C A f \<Longrightarrow> C A (\<lambda>s. f s = UntilBlank)"
 by (rule builds_change[OF C_eq_nat[OF C_fst[OF C_endFieldsW] C_const[where a=2]]],
     assumption, rename_tac s, case_tac "f s") simp_all

lemma C_literalAction [wired]:
 assumes "C A k" "C A l"
 shows "C A (\<lambda>s. literalAction (k s) (l s))"
proof -
 have eq: "literalAction a x = (case a of
     Indented \<Rightarrow> (let p = strip 4 x in
       if column p < column x + 4 \<and> \<not> blank p then Leave else Keep (content p))
   | Fenced c n i info \<Rightarrow>
       (let xs=content (strip 3 x); w=length (runOf c xs) in
        if w\<ge>n \<and> list_all horizontal (drop w xs) then CloseFence else Keep (content (strip i x)))
   | HtmlBlock e \<Rightarrow>
       (if e=UntilBlank \<and> blank x then Leave
        else if htmlCloses e (content x) then FinalLine (content x) else Keep (content x)))"
   for a x by (cases a) simp_all
 show ?thesis unfolding eq by (wire assms C_takeWhile[where p="(=)"])
qed

definition literalLineW where
 "literalLineW x path kind fl =
   (let (l,present) = (case fl of Some p \<Rightarrow> (p,True) | None \<Rightarrow> view path (Line 0 x))
    in if present then literalAction kind l else Leave)"

lemma C_literalLineW [wired]:
 "C A x \<Longrightarrow> C A p \<Longrightarrow> C A k \<Longrightarrow> C A f \<Longrightarrow> C A (\<lambda>s. literalLineW (x s) (p s) (k s) (f s))"
 unfolding literalLineW_def by wire

type_synonym literalStateW = "linesCM \<times> pathCM \<times> literal \<times> line option \<times> linesCM"

definition literalStepW :: "literalStateW \<Rightarrow> (linesCM \<times> linesCM) + literalStateW" where
 "literalStepW s = (case s of (src,path,kind,fl,acc) \<Rightarrow> case src of
    [] \<Rightarrow> Inl (acc,[])
  | x#xs \<Rightarrow> (case literalLineW x path kind fl of
     Keep y \<Rightarrow> Inr (xs,path,kind,None,y#acc)
   | FinalLine y \<Rightarrow> Inl (y#acc,xs)
   | CloseFence \<Rightarrow> Inl (acc,xs)
   | Leave \<Rightarrow> Inl (acc,x#xs)))"

lemma C_literalStepW: "C wire literalStepW" unfolding literalStepW_def by wire

section \<open>Storage for the live lines and the accumulated prefix\<close>

lemma view_payW:
 assumes "view path l = (q,present)"
 shows "linePay q \<le> linePay l"
 using assms
proof (induction path arbitrary: l)
 case Nil then show ?case by simp
next
 case (Cons f fs)
 show ?case
 proof (cases "peel f l")
  case None then show ?thesis using Cons.prems by simp
 next
  case (Some p)
  have h: "view fs p=(q,present)" using Cons.prems Some by simp
  show ?thesis by (rule order_trans[OF Cons.IH[OF h] linePay_peel[OF Some]])
 qed
qed

lemma kept_payW:
 assumes "literalAction k l = Keep xs"
 shows "costL (wire xs) \<le> linePay l"
proof -
 have raw: "costL (wire (content p)) \<le> linePay p" for p
    using glyphPay_bound[of "content p"] by (simp add: linePay_def)
 have strip: "costL (wire (content (strip i l))) \<le> linePay l" for i
   by (rule order_trans[OF raw linePay_strip])
 show ?thesis using assms by (cases k)
   (auto simp: Let_def split: if_splits intro: strip raw)
qed

primrec rowPayW :: "linesCM \<Rightarrow> nat" where
 "rowPayW [] = 1"
| "rowPayW (x#xs) = 3 + glyphPay x + rowPayW xs"

fun initialPayW :: "line option \<Rightarrow> nat" where
 "initialPayW None = 1"
| "initialPayW (Some p) = 2 + linePay p"

lemma rowPayW_bound:
 "costL (wire xs) \<le> rowPayW xs \<and> rowPayW xs \<le> 14 * costL (wire xs)"
proof (induction xs)
 case Nil then show ?case by simp
next
 case (Cons x xs) show ?case using Cons.IH glyphPay_bound[of x] by (simp; arith)
qed

lemma initialPayW_bound:
 "costL (wire f) \<le> initialPayW f \<and> initialPayW f \<le> 14 * costL (wire f)"
proof (cases f)
 case None then show ?thesis by simp
next
 case (Some p) show ?thesis using linePay_bound[of p] by (simp add: Some; arith)
qed

definition literalPayW where
 "literalPayW s = (case s of (src,path::pathCM,k::literal,fl,acc::linesCM) \<Rightarrow>
     4 + rowPayW src + costL (wire path) + costL (wire k) + initialPayW fl + costL (wire acc))"

lemma literalPayW_bound:
 "costL (wire s) \<le> literalPayW s \<and> literalPayW s \<le> 14 * costL (wire s)"
proof -
 obtain src path k fl acc where h: "s=(src,path,k,fl,acc)" by (cases s) auto
 show ?thesis using rowPayW_bound[of src] initialPayW_bound[of fl]
   by (simp add: literalPayW_def h; arith)
qed

lemma literalLine_payW:
 assumes kept: "literalLineW x path k fl = Keep y"
 shows "costL (wire y) \<le> 1 + glyphPay x + initialPayW fl"
proof (cases fl)
 case None
 obtain q b where h: "view path (Line 0 x) = (q,b)" by (cases "view path (Line 0 x)") simp
 have keep: "literalAction k q = Keep y"
   using kept None h by (cases b) (simp_all add: literalLineW_def)
 show ?thesis by (rule order_trans[OF kept_payW[OF keep] order_trans[OF view_payW[OF h]]])
    (simp add: linePay_def None)
next
 case (Some q)
 have keep: "literalAction k q = Keep y" using kept Some by (simp add: literalLineW_def)
 show ?thesis by (rule order_trans[OF kept_payW[OF keep]]) (simp add: Some)
qed

lemma literal_transferW:
 assumes "literalStepW u=Inr z"
 shows "length (fst z) < length (fst u) \<and> literalPayW z \<le> literalPayW u"
proof -
 obtain src path k fl acc where h: "u=(src,path,k,fl,acc)" by (cases u) auto
 show ?thesis
 proof (cases src)
  case Nil then show ?thesis using assms by (simp add: h literalStepW_def)
 next
  case (Cons x xs)
  obtain y where kept: "literalLineW x path k fl=Keep y"
   and z: "z=(xs,path,k,None,y#acc)" using assms
   by (cases "literalLineW x path k fl") (auto simp: h Cons literalStepW_def)
  show ?thesis using literalLine_payW[OF kept] by (simp add: z h Cons literalPayW_def; arith)
 qed
qed

lemma C_literalBody [wired]:
 assumes src: "C A src" and path: "C A path" and kind: "C A k" and first: "C A fl" and acc: "C A acc"
 shows "C A (\<lambda>s. literalBody (src s) (path s) (k s) (fl s) (acc s))"
proof -
 let ?f = "\<lambda>s::literalStateW. case s of (xs,p,a,f,ys) \<Rightarrow> literalBody xs p a f ys"
 have run: "C wire ?f"
 proof (rule C_tail_id[OF C_literalStepW, where m="\<lambda>s. length (fst s)" and V=literalPayW and K=14])
  fix u :: literalStateW
  obtain xs p a f ys where h: "u=(xs,p,a,f,ys)" by (cases u) auto
  show "(case literalStepW u of Inl y \<Rightarrow> y | Inr z \<Rightarrow> ?f z) = ?f u"
    by (cases xs) (simp_all add: h literalStepW_def literalLineW_def Let_def
       split: prod.splits action.splits)
 next
  fix u z show "literalStepW u = Inr z \<Longrightarrow> length (fst z) < length (fst u)"
    by (rule conjunct1[OF literal_transferW])
 next
  fix u show "costL (wire u) \<le> literalPayW u" by (rule conjunct1[OF literalPayW_bound])
 next
  fix u z show "literalStepW u=Inr z \<Longrightarrow> literalPayW z \<le> literalPayW u"
    by (rule conjunct2[OF literal_transferW])
 next
  fix u show "literalPayW u \<le> 14 * costL (wire u)" by (rule conjunct2[OF literalPayW_bound])
 qed
 have init: "C A (\<lambda>s. (src s,path s,k s,fl s,acc s))" by (wire assms)
 show ?thesis using C_comp[OF init run] by simp
qed

lemma C_lineText [wired]: "C A xs \<Longrightarrow> C A (\<lambda>s. lineText (xs s))"
 unfolding lineText_def by wire

theorem C_literalLeaf [wired]:
 "C A p \<Longrightarrow> C A k \<Longrightarrow> C A l \<Longrightarrow> C A xs \<Longrightarrow>
   C A (\<lambda>s. literalLeaf (p s) (k s) (l s) (xs s))"
 unfolding literalLeaf_def by wire

end
