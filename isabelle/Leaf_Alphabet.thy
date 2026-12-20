theory Leaf_Alphabet
imports Opening_Alphabet Leaf_Space
begin
abbreviation rows_valid where "rows_valid t xs \<equiv> (\<forall>x\<in>set xs. valid_ref_word t x)"
primrec leaf_valid :: "tables \<Rightarrow> block \<Rightarrow> bool" where
 "leaf_valid t (Paragraph xs) = valid_ref_word t xs"
| "leaf_valid t (Header k xs) = (k \<le> 6 \<and> valid_ref_word t xs)"
| "leaf_valid t Thematic = True"
| "leaf_valid t (CodeBlock info xs) = (valid_ref_word t info \<and> valid_ref_word t xs)"
| "leaf_valid t (RawBlock xs) = valid_ref_word t xs"
| "leaf_valid t (Quote bs) = list_all id (map (leaf_valid t) bs)"
| "leaf_valid t (Listing st b bss) =
   ((\<forall>n. st=Some n \<longrightarrow> n < 10^9) \<and> list_all (list_all id) (map (map (leaf_valid t)) bss))"

lemma valid_quote [simp]: "leaf_valid t (Quote bs) \<longleftrightarrow> (\<forall>b\<in>set bs. leaf_valid t b)"
 by (simp add: list_all_iff)
lemma valid_listing [simp]: "leaf_valid t (Listing st b bss) \<longleftrightarrow>
 ((\<forall>n. st=Some n \<longrightarrow> n < 10^9) \<and> (\<forall>bs\<in>set bss. \<forall>x\<in>set bs. leaf_valid t x))"
 by (simp add: list_all_iff)


section \<open>Character invariants for line fields and reference extraction\<close>

lemma leaf_lf_char: "lf \<in> ref_chars t"
 using ref_chars_unicode[of t] by auto

lemma leaf_drop_chars:
 "valid_ref_word t xs \<Longrightarrow> valid_ref_word t (dropWhile p xs)"
 by (meson set_dropWhileD subsetD subsetI)

lemma lineText_valid:
 "rows_valid t acc \<Longrightarrow> valid_ref_word t (lineText acc)"
 by (auto simp: lineText_def leaf_lf_char)

lemma join_valid:
 "rows_valid t acc \<Longrightarrow> valid_ref_word t (joinLines acc)"
 by (cases acc; auto simp: joinLines_def leaf_lf_char)

lemma collect_valid:
 assumes "rows_valid t acc" "tape_valid t ds" "collectDefs t ds acc=(env,tx)"
 shows "valid_ref_word t tx \<and> tape_valid t env"
proof -
 have r: "rows_valid t (rev acc)" using assms(1) by simp
 show ?thesis using definitions_valid[OF join_valid[OF r] assms(2)] assms(3)
   unfolding collectDefs_def by blast
qed

lemma end_valid:
 assumes "rows_valid t acc" "tape_valid t ds" "endParagraph t ds acc xs=(v,env,rest)"
 shows "(\<forall>b. v=Some b \<longrightarrow> leaf_valid t b) \<and> tape_valid t env"
proof -
 obtain e tx where dc: "collectDefs t ds acc=(e,tx)" by (cases "collectDefs t ds acc") simp
 show ?thesis using collect_valid[OF assms(1,2) dc] assms(3)
   by (cases "tx=[]"; auto simp: endParagraph_def dc Let_def)
qed

lemma paragraph_valid:
 assumes "rows_valid t xs" "rows_valid t acc" "tape_valid t ds"
   "parseParagraph xs t path ds acc = (v,env,rest)"
 shows "(\<forall>b. v=Some b \<longrightarrow> leaf_valid t b) \<and> tape_valid t env"
 using assms
proof (induction xs arbitrary: ds acc)
 case Nil
 then have h: "endParagraph t ds acc [] = (v,env,rest)" by simp
 show ?case by (rule end_valid[OF Nil.prems(2,3) h])
next
 case (Cons x xs)
 obtain l pres where vl: "view path (Line 0 x) = (l,pres)" by (cases "view path (Line 0 x)") simp
 have xs: "rows_valid t xs" and x: "valid_ref_word t x" using Cons.prems(1) by simp_all
 let ?body = "dropWhile white (content l)"
 have bs: "valid_ref_word t ?body" by (rule leaf_drop_chars[OF view_chars[OF vl x]])
 have opstep: "openLine t True pres l \<noteq> Prose \<Longrightarrow> (\<And>k. openLine t True pres l \<noteq> Underline k) \<Longrightarrow>
   endParagraph t ds acc (x#xs) = (v,env,rest)"
   using Cons.prems(4) by (cases "openLine t True pres l"; simp_all add: vl Let_def; blast)
 show ?case
 proof (cases "openLine t True pres l = Prose")
  case True
  with Cons.prems(4) have nx: "parseParagraph xs t path ds (?body#acc) = (v,env,rest)"
    by (simp add: vl Let_def)
  have ac: "rows_valid t (?body#acc)" using bs Cons.prems(2) by simp
  show ?thesis by (rule Cons.IH[OF xs ac Cons.prems(3) nx])
 next
  case notProse: False
  show ?thesis
  proof (cases "\<exists>k. openLine t True pres l = Underline k")
   case False
   then have h: "\<And>k. openLine t True pres l \<noteq> Underline k" by blast
   show ?thesis by (rule end_valid[OF Cons.prems(2,3) opstep[OF notProse h]])
  next
   case True
   then obtain k where u: "openLine t True pres l = Underline k" by blast
   obtain e tx where dc: "collectDefs t ds acc=(e,tx)" by (cases "collectDefs t ds acc") simp
   have chars: "valid_ref_word t tx" "tape_valid t e"
     using collect_valid[OF Cons.prems(2,3) dc] by simp_all
   show ?thesis
   proof (cases "tx=[]")
    case True
    with Cons.prems(4) have nx: "parseParagraph xs t path e [?body] = (v,env,rest)"
      by (simp add: vl Let_def u dc)
    have ac: "rows_valid t [?body]" using bs by simp
    show ?thesis by (rule Cons.IH[OF xs ac chars(2) nx])
   next
    case False
    with Cons.prems(4) have id: "v=Some (Header k tx)" "env=e"
      by (simp_all add: vl Let_def u dc)
    have k: "k \<le> 6" using open_underline[OF u] by arith
    show ?thesis by (simp add: id chars k)
   qed
  qed
 qed
qed

lemma action_valid:
 assumes "valid_ref_word t (content l)" "literalAction kind l=Keep s \<or> literalAction kind l=FinalLine s"
 shows "valid_ref_word t s"
 using assms by (cases kind; auto simp: Let_def split: if_splits; meson strip_chars subsetD)

lemma body_valid:
 assumes "rows_valid t xs" "rows_valid t acc"
   "\<And>p. fl = Some p \<Longrightarrow> valid_ref_word t (content p)"
   "literalBody xs path kind fl acc = (out,ys)"
 shows "rows_valid t out"
 using assms
proof (induction xs arbitrary: acc fl)
 case Nil
 then show ?case by simp
next
 case (Cons x xs)
 obtain l pres where vl: "(case fl of None \<Rightarrow> view path (Line 0 x) | Some p \<Rightarrow> (p,True))=(l,pres)"
   by (cases "(case fl of None \<Rightarrow> view path (Line 0 x) | Some p \<Rightarrow> (p,True))") simp
 have xs: "rows_valid t xs" and x: "valid_ref_word t x" using Cons.prems(1) by simp_all
 have h: "valid_ref_word t (content l)"
 proof (cases fl)
  case None
  with vl have i: "view path (Line 0 x)=(l,pres)" by simp
  show ?thesis by (rule view_chars[OF i x])
 next
  case (Some p)
  with vl have "fl=Some l" by simp
  then show ?thesis by (rule Cons.prems(3))
 qed
 show ?case
 proof (cases "if pres then literalAction kind l else Leave")
  case (Keep s)
  have bs: "valid_ref_word t s"
    by (rule action_valid[OF h]) (use Keep in \<open>auto split: if_splits\<close>)
  from Cons.prems(4) Keep have rec: "literalBody xs path kind None (s#acc)=(out,ys)"
    by (simp add: Let_def vl)
  have ac: "rows_valid t (s#acc)" using bs Cons.prems(2) by simp
  show ?thesis by (rule Cons.IH[OF xs ac _ rec]) simp
 next
  case (FinalLine s)
  have bs: "valid_ref_word t s"
    by (rule action_valid[OF h]) (use FinalLine in \<open>auto split: if_splits\<close>)
  from Cons.prems(4) FinalLine have "out=s#acc" by (simp add: Let_def vl)
  with bs Cons.prems(2) show ?thesis by simp
 next
  case CloseFence
  from Cons.prems(4) CloseFence have "out=acc" by (simp add: Let_def vl)
  with Cons.prems(2) show ?thesis by simp
 next
  case Leave
  from Cons.prems(4) Leave have "out=acc" by (simp add: Let_def vl)
  with Cons.prems(2) show ?thesis by simp
 qed
qed

lemma literal_valid:
 assumes rows: "rows_valid t (x#xs)" and l: "valid_ref_word t (content l)"
   and prod: "openLine t False True l=Literal kind"
   and h: "literalLeaf path kind l (x#xs)=(b,ys)"
 shows "leaf_valid t b"
proof -
 have ok: "rows_valid t out" if "literalBody (x#xs) path kind (Some l) []=(out,rest)"
   for out rest by (rule body_valid[OF rows _ _ that]) (use l in auto)
 show ?thesis
 proof (cases kind)
  case (Fenced c k i info)
  obtain out rest where bd: "literalBody xs path kind None []=(out,rest)"
    by (cases "literalBody xs path kind None []") simp
  have out: "rows_valid t out" by (rule body_valid[OF _ _ _ bd]) (use rows in auto)
  have prod': "openLine t False True l=Literal (Fenced c k i info)" using prod Fenced by simp
  have field: "valid_ref_word t info" by (rule open_fenced_chars[OF prod' l])
  have id: "b=CodeBlock info (lineText out)"
    using h bd unfolding Fenced by (simp add: literalLeaf_def Let_def)
  show ?thesis by (simp add: id lineText_valid[OF out] field)
 next
  case (HtmlBlock e)
  obtain out rest where bd: "literalBody (x#xs) path kind (Some l) []=(out,rest)"
    by (cases "literalBody (x#xs) path kind (Some l) []") simp
  have id: "b=RawBlock (lineText out)"
    using h bd unfolding HtmlBlock by (simp add: literalLeaf_def Let_def del: literalBody.simps)
  show ?thesis by (simp add: id lineText_valid[OF ok[OF bd]])
 next
  case Indented
  obtain out rest where bd: "literalBody (x#xs) path kind (Some l) []=(out,rest)"
    by (cases "literalBody (x#xs) path kind (Some l) []") simp
  have id: "b=CodeBlock [] (lineText (dropWhile (list_all horizontal) out))"
    using h bd unfolding Indented by (simp add: literalLeaf_def Let_def del: literalBody.simps)
  have body: "rows_valid t (dropWhile (list_all horizontal) out)"
    using ok[OF bd] by (meson set_dropWhileD)
  show ?thesis by (simp add: id lineText_valid[OF body])
 qed
qed

theorem leaf_chars:
 assumes "rows_valid t (x#xs)" "valid_ref_word t (content l)" "tape_valid t ds"
   "opn = openLine t False True l" "colmass (content l) \<le> colmass x"
   "leaf t path opn l ds (x#xs) = (v,env,rest)"
 shows "(\<forall>b. v=Some b \<longrightarrow> leaf_valid t b) \<and> tape_valid t env \<and> rows_valid t rest"
proof -
 from leaf_space_core[OF assms(5,4,6)] obtain pre where p: "xs=pre@rest" by blast
 have r: "rows_valid t rest" using assms(1) p by simp
 have para_step: "parseParagraph xs t path ds [dropWhile white (content l)]=(v,env,rest) \<Longrightarrow> ?thesis"
 proof -
  assume h: "parseParagraph xs t path ds [dropWhile white (content l)]=(v,env,rest)"
  have ac: "rows_valid t [dropWhile white (content l)]"
    using leaf_drop_chars[OF assms(2), of white] by simp
  have xs: "rows_valid t xs" using assms(1) by simp
  show ?thesis using paragraph_valid[OF xs ac assms(3) h] r by blast
 qed
 show ?thesis
 proof (cases opn)
  case RuleLine
  then show ?thesis using assms(3,6) r by (auto simp: leaf_def)
 next
  case (Heading k tx)
  have prod: "openLine t False True l=Heading k tx" using assms(4) Heading by simp
  have id: "v=Some (Header k tx)" "env=ds" using assms(6) by (simp_all add: Heading leaf_def)
  show ?thesis using open_heading[OF prod] open_heading_chars[OF prod assms(2)] assms(3) r by (simp add: id)
 next
  case (Literal kind)
  obtain b ys where bd: "literalLeaf path kind l (x#xs)=(b,ys)" by (cases "literalLeaf path kind l (x#xs)") simp
  have id: "v=Some b" "env=ds" using assms(6) by (simp_all add: Literal leaf_def bd Let_def)
  have prod: "openLine t False True l=Literal kind" using assms(4) Literal by simp
  show ?thesis using literal_valid[OF assms(1,2) prod bd] assms(3) r by (simp add: id)
 next
  case BlankLine then show ?thesis using assms(6) by (intro para_step) (simp add: leaf_def)
 next
  case (Quoted q) then show ?thesis using assms(6) by (intro para_step) (simp add: leaf_def)
 next
  case (Item d st w q) then show ?thesis using assms(6) by (intro para_step) (simp add: leaf_def)
 next
  case (Underline k) then show ?thesis using assms(6) by (intro para_step) (simp add: leaf_def)
 next
  case Prose then show ?thesis using assms(6) by (intro para_step) (simp add: leaf_def)
 qed
qed
end
