theory Leaf_Space
imports Reference_Space Opening_Space
begin

definition rows_mass :: "linesCM \<Rightarrow> nat" where
 "rows_mass rows = sum_list (map (\<lambda>x. Suc (colmass x)) rows)"

lemma rows_mass_Nil [simp]: "rows_mass [] = 0"
 by (simp add: rows_mass_def)
lemma rows_mass_Cons [simp]: "rows_mass (x#xs) = Suc (colmass x + rows_mass xs)"
 by (simp add: rows_mass_def)
lemma rows_mass_append [simp]: "rows_mass (xs@ys) = rows_mass xs + rows_mass ys"
 by (simp add: rows_mass_def sum_list_append)

primrec leaf_mass :: "block \<Rightarrow> nat" where
 "leaf_mass (Paragraph xs) = Suc (length xs)"
| "leaf_mass (Header k xs) = Suc (length xs)"
| "leaf_mass Thematic = 1"
| "leaf_mass (CodeBlock info xs) = Suc (length info + length xs)"
| "leaf_mass (RawBlock xs) = Suc (length xs)"
| "leaf_mass (Quote bs) = Suc (sum_list (map leaf_mass bs))"
| "leaf_mass (Listing st b bss) = Suc (sum_list (map (\<lambda>ns. Suc (sum_list ns)) (map (map leaf_mass) bss)))"

definition leafK :: "tables \<Rightarrow> nat" where
 "leafK t = Suc (refK t)"


section \<open>Accounting for source and extracted content\<close>

definition text_mass :: "linesCM \<Rightarrow> nat" where
 "text_mass xs = sum_list (map (\<lambda>x. Suc (length x)) xs)"

lemma text_mass_empty [simp]: "text_mass [] = 0" by (simp add: text_mass_def)
lemma text_mass_cons [simp]: "text_mass (x#xs) = Suc (length x + text_mass xs)"
 by (simp add: text_mass_def)
lemma text_mass_append [simp]: "text_mass (xs@ys) = text_mass xs + text_mass ys"
 by (simp add: text_mass_def sum_list_append)
lemma text_mass_rev [simp]: "text_mass (rev xs) = text_mass xs"
 by (induction xs) (simp_all add: add_ac)
lemma with_lf: "length (concat (map (Cons lf) xs)) = text_mass xs"
 by (induction xs) simp_all
lemma with_lf_end: "length (concat (map (\<lambda>s. s@[lf]) xs)) = text_mass xs"
 by (induction xs) simp_all
lemma lineText_mass [simp]: "length (lineText acc) = text_mass acc"
 by (simp add: lineText_def with_lf_end)
lemma join_mass: "length (joinLines xs) \<le> text_mass xs"
 by (cases xs) (simp_all add: joinLines_def with_lf)
lemma strip_short: "length (content (strip n l)) \<le> colmass (content l)"
 by (rule order_trans[OF length_colmass strip_mass])

abbreviation opt_leaf_mass where
 "opt_leaf_mass v \<equiv> (case v of None \<Rightarrow> 0 | Some b \<Rightarrow> leaf_mass b)"

lemma refK_lower: "n \<le> refK t * n"
 using mult_le_mono1[OF refK_pos[of t], of n] by simp

lemma collect_space:
 assumes "collectDefs t ds acc = (env,txt)"
 shows "tape_mass env + length txt \<le> tape_mass ds + refK t * text_mass acc"
proof -
 have d: "tape_mass env + refK t * length txt \<le> tape_mass ds + refK t * length (joinLines (rev acc))"
   using assms unfolding collectDefs_def by (rule definitions_mass)
 have b: "refK t * length (joinLines (rev acc)) \<le> refK t * text_mass acc"
   using mult_le_mono2[OF join_mass[of "rev acc"], of "refK t"] by simp
 show ?thesis using d b refK_lower[of "length txt" t] by arith
qed

lemma end_space:
 assumes "endParagraph t ds acc xs = (v,env,rest)"
 shows "rest = xs \<and> opt_leaf_mass v + tape_mass env \<le> Suc (tape_mass ds + refK t * text_mass acc)"
proof -
 obtain e tx where h: "collectDefs t ds acc = (e,tx)" by (cases "collectDefs t ds acc") simp
 show ?thesis using assms collect_space[OF h] by (cases "tx=[]"; auto simp: endParagraph_def h Let_def; arith)
qed

lemma paragraph_space:
 assumes "parseParagraph xs t path ds acc = (v,env,rest)"
 shows "(\<exists>pre. xs = pre @ rest) \<and> opt_leaf_mass v + tape_mass env + refK t * rows_mass rest
   \<le> Suc (tape_mass ds + refK t * (text_mass acc + rows_mass xs))"
 using assms
proof (induction xs arbitrary: ds acc)
 case Nil
 then have end_nil: "endParagraph t ds acc [] = (v,env,rest)" by simp
 show ?case using end_space[OF end_nil] by auto
next
 case (Cons x xs)
 obtain l pres where vl: "view path (Line 0 x) = (l,pres)" by (cases "view path (Line 0 x)") simp
 let ?body = "dropWhile white (content l)"
 have bs: "length ?body \<le> colmass x"
   using length_dropWhile_le[of white "content l"] length_colmass[of "content l"] view_mass[OF vl] by arith
 have bb: "refK t * length ?body \<le> refK t * colmass x"
   by (rule mult_le_mono2[OF bs])
 have opstep: "openLine t True pres l \<noteq> Prose \<Longrightarrow> (\<And>k. openLine t True pres l \<noteq> Underline k) \<Longrightarrow>
   endParagraph t ds acc (x#xs) = (v,env,rest)"
   using Cons.prems by (cases "openLine t True pres l"; simp_all add: vl Let_def; blast)
 show ?case
 proof (cases "openLine t True pres l = Prose")
  case True
  with Cons.prems have nx: "parseParagraph xs t path ds (?body#acc) = (v,env,rest)"
    by (simp add: vl Let_def)
  from Cons.IH[OF nx] obtain pre where pr: "xs=pre@rest" by blast
  have "(\<exists>pre. x#xs=pre@rest)" by (rule exI[of _ "x#pre"]) (simp add: pr)
  with Cons.IH[OF nx] bb show ?thesis by (auto simp: distrib_left; arith)
 next
  case notProse: False
  show ?thesis
  proof (cases "\<exists>k. openLine t True pres l = Underline k")
   case False
   then have h: "\<And>k. openLine t True pres l \<noteq> Underline k" by blast
   have ed: "endParagraph t ds acc (x#xs) = (v,env,rest)" by (rule opstep[OF notProse h])
   from end_space[OF ed] have r: "rest=x#xs" by simp
   have "(\<exists>pre. x#xs=pre@rest)" by (rule exI[of _ "[]"]) (simp add: r)
   with end_space[OF ed] show ?thesis by (auto simp: distrib_left; arith)
  next
   case True
   then obtain k where u: "openLine t True pres l = Underline k" by blast
   obtain e tx where dc: "collectDefs t ds acc=(e,tx)" by (cases "collectDefs t ds acc") simp
   show ?thesis
   proof (cases "tx=[]")
    case True
    with Cons.prems have nx: "parseParagraph xs t path e [?body] = (v,env,rest)"
      by (simp add: vl Let_def u dc)
    from Cons.IH[OF nx] obtain pre where pr: "xs=pre@rest" by blast
    have p: "(\<exists>pre. x#xs=pre@rest)" by (rule exI[of _ "x#pre"]) (simp add: pr)
    have fb: "refK t * (text_mass [?body] + rows_mass xs) \<le> refK t * rows_mass (x#xs)"
      by (rule mult_le_mono2) (use bs in simp)
    show ?thesis apply (rule conjI[OF p])
      using Cons.IH[OF nx, THEN conjunct2] collect_space[OF dc] fb
      by (simp only: distrib_left; arith)
   next
    case False
    with Cons.prems have id: "v=Some (Header k tx)" "env=e" "rest=xs"
      by (simp_all add: vl Let_def u dc)
    have "(\<exists>pre. x#xs=pre@rest)" by (rule exI[of _ "[x]"]) (simp add: id)
    with collect_space[OF dc] show ?thesis by (auto simp: id distrib_left; arith)
   qed
  qed
 qed
qed

section \<open>Literal leaves and the source prefix they consume\<close>

text \<open>Each retained line is charged to the corresponding source line.
This pointwise accounting matters for indented code, where the scanner
returns trailing blank lines to its caller. A closing fence may consume
one extra line without adding a line to the literal text.\<close>

inductive paid :: "linesCM \<Rightarrow> linesCM \<Rightarrow> linesCM \<Rightarrow> bool" where
 stopPaid: "paid [] xs xs"
| closePaid: "paid [] (x#xs) xs"
| keepPaid: "length s \<le> colmass x \<Longrightarrow> paid ws xs ys \<Longrightarrow> paid (s#ws) (x#xs) ys"

lemma paid_space: "paid ws xs ys \<Longrightarrow>
  (\<exists>pre. xs=pre@ys) \<and> text_mass ws + rows_mass ys \<le> rows_mass xs"
proof (induction rule: paid.induct)
 case (stopPaid xs)
 then show ?case by (auto intro!: exI[of _ "[]"])
next
 case (closePaid x xs)
 show ?case by (auto intro!: exI[of _ "[x]"])
next
 case (keepPaid s x ws xs ys)
 from keepPaid.IH obtain pre where p: "xs=pre@ys" by blast
 have "(\<exists>pre. x#xs=pre@ys)" by (rule exI[of _ "x#pre"]) (simp add: p)
 with keepPaid show ?case by (auto; arith)
qed

lemma rows_drop: "rows_mass (drop k xs) \<le> rows_mass xs"
proof -
 have "rows_mass (take k xs) + rows_mass (drop k xs) = rows_mass xs"
   by (subst rows_mass_append[symmetric]) simp
 then show ?thesis by arith
qed

lemma paid_prefix: "paid ws xs ys \<Longrightarrow>
  text_mass (take k ws) + rows_mass (drop k xs) \<le> rows_mass xs"
proof (induction arbitrary: k rule: paid.induct)
 case (stopPaid xs)
 then show ?case by (simp add: rows_drop)
next
 case (closePaid x xs)
 then show ?case by (simp only: take_Nil text_mass_empty add_0 rows_drop)
next
 case (keepPaid s x ws xs ys)
 show ?case
 proof (cases k)
  case 0
  then show ?thesis by simp
 next
  case (Suc j)
  with keepPaid.IH[of j] keepPaid.hyps(1) show ?thesis by (simp; arith)
 qed
qed

lemma action_short:
 assumes "literalAction kind l=Keep s \<or> literalAction kind l=FinalLine s"
 shows "length s \<le> colmass (content l)"
 using assms by (cases kind; auto simp: Let_def strip_short length_colmass split: if_splits)

lemma literal_paid:
 assumes "literalBody xs path kind None acc = (out,ys)"
 shows "\<exists>ws. rev out = rev acc @ ws \<and> paid ws xs ys"
 using assms
proof (induction xs arbitrary: acc)
 case Nil
 then show ?case by (intro exI[of _ "[]"]) (auto intro: paid.stopPaid)
next
 case (Cons x xs)
 obtain l pres where vl: "view path (Line 0 x) = (l,pres)" by (cases "view path (Line 0 x)") simp
 have h: "colmass (content l) \<le> colmass x" using view_mass[OF vl] by simp
 show ?case
 proof (cases "if pres then literalAction kind l else Leave")
  case (Keep s)
  have bs: "length s \<le> colmass x"
    by (rule order_trans[OF action_short h]) (use Keep in \<open>auto split: if_splits\<close>)
  from Cons.prems Keep have rec: "literalBody xs path kind None (s#acc)=(out,ys)"
    by (simp add: Let_def vl)
  from Cons.IH[OF rec] obtain ws where p: "rev out = rev (s#acc) @ ws" "paid ws xs ys" by blast
  show ?thesis by (rule exI[of _ "s#ws"]) (simp add: p paid.keepPaid[OF bs p(2)])
 next
  case (FinalLine s)
  have bs: "length s \<le> colmass x"
    by (rule order_trans[OF action_short h]) (use FinalLine in \<open>auto split: if_splits\<close>)
  from Cons.prems FinalLine have "out=s#acc" "ys=xs" by (simp_all add: Let_def vl)
  then show ?thesis by (intro exI[of _ "[s]"]) (auto intro: paid.keepPaid[OF bs] paid.stopPaid)
 next
  case CloseFence
  from Cons.prems CloseFence have "out=acc" "ys=xs" by (simp_all add: Let_def vl)
  then show ?thesis by (intro exI[of _ "[]"]) (auto intro: paid.closePaid)
 next
  case Leave
  from Cons.prems Leave have "out=acc" "ys=x#xs" by (simp_all add: Let_def vl)
  then show ?thesis by (intro exI[of _ "[]"]) (auto intro: paid.stopPaid)
 qed
qed

lemma charged_literal:
 assumes "m + rows_mass rest \<le> rows_mass src"
 shows "m + refK t * rows_mass rest \<le> refK t * rows_mass src"
 using mult_le_mono2[OF assms, of "refK t"] refK_lower[of m t]
 by (auto simp: distrib_left; arith)

lemma literal_space:
 assumes cap: "colmass (content l) \<le> colmass x"
   and prod: "openLine t False True l=Literal kind"
   and leaf: "literalLeaf path kind l (x#xs) = (b,rest)"
 shows "(\<exists>pre. xs=pre@rest) \<and> leaf_mass b + refK t * rows_mass rest
    \<le> Suc (refK t * rows_mass (x#xs))"
proof (cases kind)
 case (Fenced c k i info)
 obtain out ys where bd: "literalBody xs path kind None [] = (out,ys)" by (cases "literalBody xs path kind None []") simp
 have id: "b=CodeBlock info (lineText out)" "rest=ys"
   using leaf bd unfolding Fenced by (simp_all add: literalLeaf_def Let_def)
 have orig: "openLine t False True l=Literal (Fenced c k i info)" using prod Fenced by simp
 from open_fenced[OF orig] obtain raw where info: "info = unescape t raw" "length raw \<le> length (content (strip 4 l))" by blast
 have len: "length raw \<le> colmass x" using info strip_short[of 4 l] cap by arith
 have cost: "length info \<le> refK t * colmass x"
   unfolding info(1) by (rule order_trans[OF unescape_space mult_le_mono2[OF len]])
 from literal_paid[OF bd] obtain ws where w: "rev out = rev [] @ ws" "paid ws xs ys" by blast
 have h: "text_mass out + rows_mass ys \<le> rows_mass xs"
   using paid_space[OF w(2)] arg_cong[OF w(1),of text_mass] by simp
 show ?thesis using paid_space[OF w(2)] charged_literal[OF h, of t] cost
   by (auto simp: id distrib_left; arith)
next
 case (HtmlBlock e)
 have bl: "\<not>blank l" using open_html[of t True l e] prod HtmlBlock by simp
 let ?s = "content l"
 have cap': "length ?s \<le> colmass x" by (rule order_trans[OF length_colmass cap])
 show ?thesis
 proof (cases "htmlCloses e ?s")
  case True
  have id: "b=RawBlock (lineText [?s])" "rest=xs"
    using leaf bl True by (simp_all add: HtmlBlock literalLeaf_def Let_def)
  have pre: "\<exists>pre. xs=pre@rest" by (rule exI[of _ "[]"]) (simp add: id)
  have h: "text_mass [?s] + rows_mass xs \<le> rows_mass (x#xs)" by (simp add: cap')
  show ?thesis using pre charged_literal[OF h, of t] by (simp add: id)
 next
  case False
  obtain out ys where bd: "literalBody xs path kind None [?s] = (out,ys)" by (cases "literalBody xs path kind None [?s]") simp
  have id: "b=RawBlock (lineText out)" "rest=ys"
    using leaf bd bl False unfolding HtmlBlock by (simp_all add: literalLeaf_def Let_def)
  from literal_paid[OF bd] obtain ws where w: "rev out = rev [?s] @ ws" "paid ws xs ys" by blast
  have eq: "text_mass out = Suc (length ?s + text_mass ws)"
    using arg_cong[OF w(1), of text_mass] by simp
  have h: "text_mass out + rows_mass ys \<le> rows_mass (x#xs)"
    using paid_space[OF w(2)] eq cap' by (simp; arith)
  show ?thesis using paid_space[OF w(2)] charged_literal[OF h, of t] by (simp add: id)
 qed
next
 case Indented
 let ?s = "content (strip 4 l)"
 let ?P = "list_all horizontal"
 have orig: "openLine t False True l=Literal Indented" using prod Indented by simp
 have bl: "\<not>?P ?s" and col: "column l + 4 \<le> column (strip 4 l)"
   using open_indented[OF orig] by simp_all
 obtain out ys where bd: "literalBody xs path kind None [?s] = (out,ys)" by (cases "literalBody xs path kind None [?s]") simp
 let ?body = "dropWhile ?P out"
 have id: "b=CodeBlock [] (lineText ?body)" "rest=drop (length ?body) (x#xs)"
   using leaf bd col unfolding Indented by (simp_all add: literalLeaf_def Let_def)
 from literal_paid[OF bd] obtain ws where w: "rev out = rev [?s] @ ws" "paid ws xs ys" by blast
 have p: "paid (?s#ws) (x#xs) ys" by (rule paid.keepPaid[OF order_trans[OF strip_short cap] w(2)])
 have out: "out = rev ws @ [?s]" using arg_cong[OF w(1),of rev] by simp
 have len: "0 < length ?body" by (simp add: out dropWhile_append bl)
 obtain n where n: "length ?body=Suc n" using len by (cases "length ?body") auto
 have pre: "\<exists>pre. xs=pre@rest" by (rule exI[of _ "take n xs"]) (simp add: id n)
 have r: "rev ?body = take (length ?body) (?s#ws)"
   by (simp only: dropWhile_eq_drop rev_drop length_drop w(1) rev.simps append.simps)
 have h: "text_mass ?body + rows_mass rest \<le> rows_mass (x#xs)"
   using paid_prefix[OF p, of "length ?body"] by (simp add: id r[symmetric])
 show ?thesis using pre charged_literal[OF h, of t] by (simp add: id(1))
qed

section \<open>The complete leaf transition\<close>

lemma leaf_space_core:
 assumes cap: "colmass (content l) \<le> colmass x" and opn: "opn=openLine t False True l"
   and step: "leaf t path opn l ds (x#xs) = (v,env,rest)"
 shows "(\<exists>pre. xs=pre@rest) \<and>
   opt_leaf_mass v + tape_mass env + refK t * rows_mass rest
   \<le> Suc (tape_mass ds + refK t * rows_mass (x#xs))"
proof -
 let ?body = "dropWhile white (content l)"
 have para_step: "parseParagraph xs t path ds [?body] = (v,env,rest) \<Longrightarrow> ?thesis"
 proof -
  assume h: "parseParagraph xs t path ds [?body] = (v,env,rest)"
  have len: "length ?body \<le> colmass x"
    by (rule order_trans[OF length_dropWhile_le order_trans[OF length_colmass cap]])
  have m: "refK t * (text_mass [?body] + rows_mass xs) \<le> refK t * rows_mass (x#xs)"
    by (rule mult_le_mono2) (use len in simp)
  show ?thesis using paragraph_space[OF h] m by (intro conjI; (blast | arith))
 qed
 show ?thesis
 proof (cases opn)
  case RuleLine
  have id: "v=Some Thematic" "env=ds" "rest=xs" using step by (simp_all add: RuleLine leaf_def)
  have pre: "\<exists>pre. xs=pre@rest" by (rule exI[of _ "[]"]) (simp add: id)
  show ?thesis using pre by (auto simp: id distrib_left)
 next
  case (Heading k tx)
  have id: "v=Some (Header k tx)" "env=ds" "rest=xs" using step by (simp_all add: Heading leaf_def)
  have pre: "\<exists>pre. xs=pre@rest" by (rule exI[of _ "[]"]) (simp add: id)
  have prod: "openLine t False True l=Heading k tx" using opn Heading by simp
  have len: "length tx \<le> colmass x" using open_heading[OF prod] strip_short[of 4 l] cap by arith
  show ?thesis using pre len refK_lower[of "colmass x" t] by (auto simp: id distrib_left; arith)
 next
  case (Literal kind)
  obtain b ys where bd: "literalLeaf path kind l (x#xs)=(b,ys)" by (cases "literalLeaf path kind l (x#xs)") simp
  have id: "v=Some b" "env=ds" "rest=ys" using step by (simp_all add: Literal leaf_def bd Let_def)
  have prod: "openLine t False True l=Literal kind" using opn Literal by simp
  show ?thesis using literal_space[OF cap prod bd] by (auto simp: id; arith)
 next
  case BlankLine then show ?thesis using step by (intro para_step) (simp add: leaf_def)
 next
  case (Quoted q) then show ?thesis using step by (intro para_step) (simp add: leaf_def)
 next
  case (Item d st w q) then show ?thesis using step by (intro para_step) (simp add: leaf_def)
 next
  case (Underline k) then show ?thesis using step by (intro para_step) (simp add: leaf_def)
 next
  case Prose then show ?thesis using step by (intro para_step) (simp add: leaf_def)
 qed
qed

theorem leaf_space:
 assumes "src=x#xs" "colmass (content l) \<le> colmass x" "opn=openLine t False True l"
  "\<And>q. opn \<noteq> Quoted q" "\<And>d st w q. opn \<noteq> Item d st w q" "opn \<noteq> BlankLine"
  "leaf t path opn l ds src = (v,env,rest)"
 shows "(\<exists>pre. xs = pre @ rest) \<and>
   (case v of None \<Rightarrow> 0 | Some b \<Rightarrow> leaf_mass b) + tape_mass env + leafK t * rows_mass rest
   \<le> tape_mass ds + leafK t * rows_mass src"
proof -
 have step: "leaf t path opn l ds (x#xs)=(v,env,rest)" using assms(1,7) by simp
 have h: "(\<exists>pre. xs=pre@rest) \<and> opt_leaf_mass v + tape_mass env + refK t * rows_mass rest
   \<le> Suc (tape_mass ds + refK t * rows_mass (x#xs))"
   by (rule leaf_space_core[OF assms(2,3) step])
 then obtain pre where p: "xs=pre@rest" by blast
 have r: "rows_mass rest < rows_mass (x#xs)" by (simp add: p)
 show ?thesis unfolding assms(1) leafK_def using h r
   by (simp only: mult_Suc; intro conjI; (blast | arith))
qed
end
