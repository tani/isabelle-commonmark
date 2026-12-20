theory Wire_Paragraph
imports Wire_Definitions Wire_Openings Wire_Cursor
begin

section \<open>Paragraph continuations and setext headings\<close>

text \<open>The previous definition tape is a suffix of the updated one.
Only the newly read entries must be charged to the current paragraph.
This avoids multiplying the bound for old entries at every setext line.\<close>

lemma definitions_suffixW:
 "definitions n t (ds @ tail) xs =
   (fst (definitions n t ds xs) @ tail, snd (definitions n t ds xs))"
 by (induction n arbitrary: ds xs) (simp_all del: append_Cons add: append_Cons[symmetric] split: option.splits prod.splits)

lemma collect_suffixW:
 "fst (collectDefs t ds acc) = fst (collectDefs t [] acc) @ ds"
 using definitions_suffixW[of "length acc" t "[]" ds "joinLines (rev acc)"]
 by (simp add: collectDefs_def)

lemma collect_chargeW:
 obtains K where "\<And>ds acc. costL (wire (fst (collectDefs t ds acc))) \<le>
                           costL (wire ds) + K * costL (wire acc)"
proof -
 have fresh: "C wire (\<lambda>acc. fst (collectDefs t [] acc))" by wire
 obtain K where bound: "\<And>acc. costL (wire (fst (collectDefs t [] acc))) \<le> K * costL (wire acc)"
   using wire_result_boundW[OF fresh] by blast
 show thesis
 proof (rule that[of K])
  fix ds acc
  let ?env = "fst (collectDefs t [] acc)"
  show "costL (wire (fst (collectDefs t ds acc))) \<le> costL (wire ds) + K * costL (wire acc)"
    apply (subst collect_suffixW)
    using listL_append_cost[of wire ?env ds] bound[of acc] by (simp only: wire_list_def; arith)
 qed
qed

lemma view_chargeW:
 "linePay (fst (view path l)) \<le> linePay l"
proof (induction path arbitrary: l)
 case Nil show ?case by simp
next
 case (Cons f fs)
 show ?case
 proof (cases "peel f l")
   case None then show ?thesis by simp
 next
   case (Some q)
   then show ?thesis using Cons.IH[of q] linePay_peel[OF Some] by simp
 qed
qed

lemma prose_chargeW:
 assumes h: "view path (Line 0 x) = (l,present)"
 shows "refSizeW (dropWhile white (content l)) + 2 \<le> 20 * Suc (refSizeW x)"
proof -
 have p: "linePay l \<le> linePay (Line 0 x)"
   using view_chargeW[of path "Line 0 x"] by (simp add: h)
 have d: "refSizeW (dropWhile white (content l)) \<le> refSizeW (content l)"
   by (rule refTailW[OF ref_tail_dwhile])
 show ?thesis using p d glyphPay_bound[of "content l"] glyphPay_bound[of x]
   by (simp add: linePay_def; arith)
qed

lemma C_endParagraph [wired]:
 "C A ds \<Longrightarrow> C A acc \<Longrightarrow> C A rest \<Longrightarrow> C A (\<lambda>s. endParagraph t (ds s) (acc s) (rest s))"
 unfolding endParagraph_def by wire

type_synonym paragraphStateW = "linesCM \<times> pathCM \<times> tape \<times> linesCM"

definition paragraphStepW :: "tables \<Rightarrow> paragraphStateW \<Rightarrow> leafResult + paragraphStateW" where
 "paragraphStepW t = (\<lambda>(rows,path,ds,acc).
   case rows of [] \<Rightarrow> Inl (endParagraph t ds acc [])
   | x#xs \<Rightarrow>
     (let (l,present) = view path (Line 0 x); body = dropWhile white (content l)
      in case openLine t True present l of
       Prose \<Rightarrow> Inr (xs,path,ds,body#acc)
     | Underline k \<Rightarrow> (let (env,txt) = collectDefs t ds acc in
         if txt=[] then Inr (xs,path,env,[body]) else Inl (Some (Header k txt),env,xs))
     | _ \<Rightarrow> Inl (endParagraph t ds acc (x#xs))))"

lemma C_paragraphStepW: "C wire (paragraphStepW t)"
 unfolding paragraphStepW_def by wire

definition paragraphResultW where
 "paragraphResultW t = (\<lambda>(rows,path,ds,acc). parseParagraph rows t path ds acc)"

lemma paragraph_step_resultW:
 "(case paragraphStepW t u of Inl y \<Rightarrow> y | Inr z \<Rightarrow> paragraphResultW t z)
     = paragraphResultW t u"
 by (cases u, rename_tac rows path ds acc, case_tac rows)
    (simp_all add: paragraphStepW_def paragraphResultW_def Let_def
                split: prod.splits opener.splits if_splits)

lemma paragraph_moreW:
 assumes h: "paragraphStepW t u = Inr z"
 obtains x xs path ds acc body where
    "u=(x#xs,path,ds,acc)"
    "refSizeW body + 2 \<le> 20 * Suc (refSizeW x)"
    "z=(xs,path,ds,body#acc) \<or> z=(xs,path,fst (collectDefs t ds acc),[body])"
proof -
 obtain rows path ds acc where eq: "u=(rows,path,ds,acc)" by (cases u)
 obtain x xs where r: "rows=x#xs"
   using h unfolding eq paragraphStepW_def by (cases rows) auto
 obtain l present where v: "view path (Line 0 x) = (l,present)" by (cases "view path (Line 0 x)")
 obtain env rest where c: "collectDefs t ds acc = (env,rest)" by (cases "collectDefs t ds acc")
 show thesis
   apply (rule that[OF eq[unfolded r] prose_chargeW[OF v]])
   using h unfolding eq r paragraphStepW_def
   by (cases "openLine t True present l") (auto simp: v c Let_def split: if_splits)
qed

text \<open>One unit of work on a row reserves its expanded text and the
cost of adding the resulting definitions to the tape. When a setext
line follows definitions alone, that line starts a new accumulator.
The credit for the preceding accumulator then pays for the new entries.\<close>

definition paragraphSpaceW :: "nat \<Rightarrow> paragraphStateW \<Rightarrow> nat" where
 "paragraphSpaceW K = (\<lambda>(rows,path,ds,acc).
   (20 * Suc K) * costL (wire rows) + costL (wire path)
    + costL (wire ds) + Suc K * costL (wire acc) + 3)"

lemma paragraph_spaceW:
 assumes h: "paragraphStepW t u = Inr z"
   and env: "\<And>ds acc. costL (wire (fst (collectDefs t ds acc))) \<le> costL (wire ds) + K * costL (wire acc)"
 shows "paragraphSpaceW K z \<le> paragraphSpaceW K u"
proof -
 obtain x xs path ds acc body where u: "u=(x#xs,path,ds,acc)"
    and b: "refSizeW body + 2 \<le> 20 * Suc (refSizeW x)"
    and branches: "z=(xs,path,ds,body#acc) \<or> z=(xs,path,fst (collectDefs t ds acc),[body])"
   using paragraph_moreW[OF h] by blast
 have bound: "Suc K * (refSizeW body + 2) \<le> Suc K * (20 * Suc (refSizeW x))"
   by (rule mult_le_mono2[OF b])
 show ?thesis
   using branches bound env[of ds acc]
   by (elim disjE; simp add: u paragraphSpaceW_def distrib_left distrib_right
          mult.assoc mult.left_commute; arith)
qed

lemma paragraph_sizeW:
 "costL (wire u) \<le> paragraphSpaceW K u"
 "paragraphSpaceW K u \<le> (20 * Suc K) * costL (wire u)"
 by (cases u; simp add: paragraphSpaceW_def distrib_left distrib_right mult.assoc; arith)+

lemma C_paragraphResultW: "C wire (paragraphResultW t)"
proof -
 obtain K where env: "\<And>ds acc. costL (wire (fst (collectDefs t ds acc))) \<le>
                           costL (wire ds) + K * costL (wire acc)"
   using collect_chargeW[of t] by blast
 show ?thesis
   apply (rule C_tail_id[where m="\<lambda>u. length (fst u)" and V="paragraphSpaceW K"
            and K="20 * Suc K", OF C_paragraphStepW paragraph_step_resultW])
   subgoal by (elim paragraph_moreW) auto
   subgoal by (rule paragraph_sizeW(1))
   subgoal by (rule paragraph_spaceW[OF _ env]) assumption
   by (rule paragraph_sizeW(2))
qed

theorem C_parseParagraph [wired]:
 assumes "C A rows" "C A path" "C A ds" "C A acc"
 shows "C A (\<lambda>s. parseParagraph (rows s) t (path s) (ds s) (acc s))"
 using C_comp[OF C_pair[OF assms(1) C_pair[OF assms(2) C_pair[OF assms(3,4)]]]
       C_paragraphResultW[of t]] by (simp add: paragraphResultW_def)

end
