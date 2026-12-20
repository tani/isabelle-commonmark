theory Wire_Columns
imports Wire_Auto
begin

section \<open>Container frames and source columns\<close>

instantiation line :: coded
begin
definition wire_line where
 "wire (l::line) = wire (column l, content l)"
instance ..
end

instantiation frame :: coded
begin
definition wire_frame where
 "wire (f::frame) = wire (case f of QuoteFrame \<Rightarrow> None | ItemFrame n \<Rightarrow> Some n)"
instance ..
end

lemma wire_columns [simp]:
 "wire (Line c xs) = wire (c,xs)"
 "wire QuoteFrame = wire (None::nat option)"
 "wire (ItemFrame n) = wire (Some n)"
 by (simp_all add: wire_line_def wire_frame_def)

lemma C_Line [wired]: "C A f \<Longrightarrow> C A g \<Longrightarrow> C A (\<lambda>s. Line (f s) (g s))"
 unfolding wire_columns by (rule C_pair)

lemma C_column [wired]: "C A f \<Longrightarrow> C A (\<lambda>s. column (f s))"
 unfolding wire_line_def wire_eqs by (rule builds_left)

lemma C_content [wired]: "C A f \<Longrightarrow> C A (\<lambda>s. content (f s))"
 unfolding wire_line_def wire_eqs by (rule builds_right)

lemma C_ItemFrame [wired]: "C A f \<Longrightarrow> C A (\<lambda>s. ItemFrame (f s))"
 unfolding wire_columns by (rule C_Some)

lemma C_case_line [wired]:
 assumes "C A f" "C A (\<lambda>s. g s (column (f s)) (content (f s)))"
 shows "C A (\<lambda>s. case f s of Line i xs \<Rightarrow> g s i xs)"
 by (rule builds_change[OF assms(2)], rename_tac s, case_tac "f s") simp

definition frameOption where
 "frameOption f = (case f of QuoteFrame \<Rightarrow> None | ItemFrame n \<Rightarrow> Some n)"

lemma C_frameOption [wired]: "C A f \<Longrightarrow> C A (\<lambda>s. frameOption (f s))"
 unfolding frameOption_def wire_frame_def by assumption

lemma C_case_frame [wired]:
 assumes input: "C A f" and quote: "C A q"
   and item: "C A (\<lambda>s. g s (the (frameOption (f s))))"
 shows "C A (\<lambda>s. case f s of QuoteFrame \<Rightarrow> q s | ItemFrame i \<Rightarrow> g s i)"
 by (rule builds_change[OF C_if[OF C_none[OF C_frameOption[OF input]] quote item]],
     rename_tac s, case_tac "f s") (simp_all add: frameOption_def)

lemma C_skipCols [wired]:
 assumes "C A n" "C A f"
 shows "C A (\<lambda>s. skipCols (n s) (f s))"
 unfolding skipCols_def by (rule C_Line[OF C_add[OF C_column[OF assms(2)] assms(1)]
       C_drop[OF assms(1) C_content[OF assms(2)]]])

subsection \<open>Accounting for partial tab stops\<close>

text \<open>A tab may be replaced by the spaces remaining to the next tab
stop. Charging four encoded spaces to a tab covers both this expansion
and the increase in the unary column. Other characters keep their
original unary cost, including characters outside the Unicode range.\<close>

lemma column_nat_size: "costL (wire (n::nat)) = 2*n+1"
 by (induction n) simp_all

primrec glyphPay :: "glyphs \<Rightarrow> nat" where
 "glyphPay [] = 1"
| "glyphPay (c#cs) = (if c=tab then 264 else 2*c+2) + glyphPay cs"

definition linePay where
 "linePay l = 2 + 2*column l + glyphPay (content l)"

lemma glyphPay_bound: "costL (wire xs) \<le> glyphPay xs \<and> glyphPay xs \<le> 14 * costL (wire xs)"
 by (induction xs; simp add: column_nat_size split: if_splits; arith)

lemma linePay_bound: "costL (wire l) \<le> linePay l \<and> linePay l \<le> 14 * costL (wire l)"
 using glyphPay_bound[of "content l"]
 by (simp add: linePay_def wire_line_def column_nat_size; arith)

lemma glyphPay_spaces: "glyphPay (replicate n sp @ xs) = 66*n + glyphPay xs"
 by (induction n) simp_all

lemma partial_pay:
 assumes "n < w" and step: "66*w \<le> (k::nat)"
 shows "2 + 2*(i+n) + (66*(w-n)+r) \<le> 2 + 2*i + (k+r)"
proof -
 have n: "2*n \<le> 66*n" by (rule mult_le_mono1) simp
 have k: "2*n + 66*(w-n) \<le> k"
 proof (rule order_trans[OF add_le_mono[OF n order_refl]])
  show "66*n + 66*(w-n) \<le> k" unfolding distrib_left[symmetric]
    using assms by simp
 qed
 show ?thesis unfolding distrib_left add.assoc
   by (rule add_le_mono[OF order_refl], rule add_le_mono[OF order_refl],
       subst add.assoc[symmetric], rule add_le_mono[OF k order_refl])
qed

lemma full_pay:
 assumes step: "66*w \<le> (k::nat)"
 shows "2 + 2*(i+w) + r \<le> 2 + 2*i + (k+r)"
proof -
 have n: "2*w \<le> 66*w" by (rule mult_le_mono1) simp
 show ?thesis unfolding distrib_left add.assoc
   by (rule add_le_mono[OF order_refl], rule add_le_mono[OF order_refl],
       rule add_le_mono[OF order_trans[OF n step] order_refl])
qed

lemma stripPay:
 "linePay (stripCols xs i n) \<le> linePay (Line i xs)"
proof (induction xs arbitrary: i n)
 case Nil then show ?case by simp
next
 case (Cons c cs)
 let ?w = "if c=tab then 4-i mod 4 else 1"
 have pay: "66*?w \<le> (if c=tab then 264 else 2*c+2)" if "horizontal c"
   using that by (auto; arith)
 show ?case
 proof (cases "n=0 \<or> \<not>horizontal c")
  case True then show ?thesis by simp
 next
  case False
  have bound: "66*?w \<le> (if c=tab then 264 else 2*c+2)"
    using False pay by blast
  show ?thesis
  proof (cases "n < ?w")
   case True
   have e: "stripCols (c#cs) i n = Line (i+n) (replicate (?w-n) sp @ cs)"
     by (simp only: stripCols.simps Let_def if_not_P[OF False] if_P[OF True])
   show ?thesis unfolding e linePay_def line.sel glyphPay.simps glyphPay_spaces
     by (rule partial_pay[OF True bound])
  next
   case le: False
   have e: "stripCols (c#cs) i n = stripCols cs (i+?w) (n-?w)"
     by (simp only: stripCols.simps Let_def if_not_P[OF False] if_not_P[OF le])
   show ?thesis unfolding e
    by (rule order_trans[OF Cons.IH], unfold linePay_def line.sel glyphPay.simps, rule full_pay[OF bound])
  qed
 qed
qed

lemma linePay_strip: "linePay (strip n l) \<le> linePay l"
 by (cases l) (simp add: strip_def stripPay)

lemma linePay_peel:
 assumes "peel f l = Some q"
 shows "linePay q \<le> linePay l"
proof (cases f)
 case QuoteFrame
 let ?p = "strip 3 l"
 have a: "at0 (content ?p) = 62" and b: "q = strip 1 (skipCols 1 ?p)"
   using assms QuoteFrame by (auto simp: Let_def split: if_splits)
 have h: "linePay (skipCols 1 ?p) \<le> linePay ?p"
   using a by (cases "content ?p") (simp_all add: linePay_def skipCols_def split: if_splits)
 show ?thesis unfolding b by (rule order_trans[OF linePay_strip order_trans[OF h linePay_strip]])
next
 case (ItemFrame w)
 have "q = strip w l" using assms ItemFrame by (auto simp: Let_def split: if_splits)
 then show ?thesis by (simp add: linePay_strip)
qed

subsection \<open>Tab arithmetic and consuming a prefix\<close>

lemma C_mod_four [wired]:
 fixes n :: "'s \<Rightarrow> nat"
 assumes h: "C A n"
 shows "C A (\<lambda>s. n s mod 4)"
proof -
 let ?step = "\<lambda>i::nat. if i < 4 then Inl i else Inr (i-4)"
 have mod: "C wire (\<lambda>i::nat. i mod 4)"
 proof (rule C_tail_decreasing[where step="?step"])
  show "C wire ?step" by wire
 next
  fix i :: nat
  show "(case ?step i of Inl y \<Rightarrow> y | Inr z \<Rightarrow> z mod 4) = i mod 4"
    by (cases "i < 4") (simp_all add: le_mod_geq)
 next
  fix i j :: nat assume "?step i = Inr j"
  then show "costL (wire j) < costL (wire i)"
    by (auto simp: column_nat_size split: if_splits)
 qed
 show ?thesis by (rule C_comp[OF h mod])
qed

definition stripStepW :: "glyphs \<times> nat \<times> nat \<Rightarrow> line + (glyphs \<times> nat \<times> nat)" where
 "stripStepW s = (case s of (xs,i,n) \<Rightarrow> case xs of [] \<Rightarrow> Inl (Line i [])
  | c#cs \<Rightarrow>
    (if n=0 \<or> \<not>horizontal c then Inl (Line i (c#cs)) else
     let w = (if c=tab then 4-i mod 4 else 1) in
     if w>n then Inl (Line (i+n) (replicate (w-n) sp @ cs))
     else Inr (cs,i+w,n-w)))"

lemma stripStep_cost:
 assumes "w \<le> n"
 shows "costL (wire (cs::glyphs,(i::nat)+(w::nat),n-w)) < costL (wire (c#cs,i,n))"
 using assms by (simp add: column_nat_size; arith)

lemma C_stripCols [wired]:
 assumes xs: "C A x" and i: "C A i" and n: "C A n"
 shows "C A (\<lambda>s. stripCols (x s) (i s) (n s))"
proof -
 let ?f = "\<lambda>s::glyphs \<times> nat \<times> nat. stripCols (fst s) (fst (snd s)) (snd (snd s))"
 have run: "C wire ?f"
 proof (rule C_tail_decreasing[where step=stripStepW])
  show "C wire stripStepW" unfolding stripStepW_def by wire
 next
  fix u
  show "(case stripStepW u of Inl y \<Rightarrow> y | Inr z \<Rightarrow> ?f z) = ?f u"
    by (cases u, rename_tac xs i n, case_tac xs)
       (simp_all add: stripStepW_def Let_def split: if_splits)
 next
  fix u z assume e: "stripStepW u = Inr z"
  show "costL (wire z) < costL (wire u)"
    using e by (cases u, rename_tac xs i n, case_tac xs)
       (auto simp only: stripStepW_def case_prod_conv list.case Let_def sum.distinct sum.inject
             split: if_splits intro!: stripStep_cost)
 qed
 show ?thesis using C_comp[OF C_pair[OF xs C_pair[OF i n]] run] by simp
qed

lemma C_strip [wired]:
 assumes "C A n" "C A l"
 shows "C A (\<lambda>s. strip (n s) (l s))"
 unfolding strip_def by (rule C_stripCols[OF C_content[OF assms(2)] C_column[OF assms(2)] assms(1)])

lemma C_peel [wired]:
 assumes f: "C A f" and l: "C A l"
 shows "C A (\<lambda>s. peel (f s) (l s))"
proof -
 have eq: "peel p x = (case p of QuoteFrame \<Rightarrow>
   (let a = strip 3 x in if at0 (content a) = 62 then Some (strip 1 (skipCols 1 a)) else None)
   | ItemFrame w \<Rightarrow>
   (let a = strip w x in if column a = column x+w \<or> blank a then Some a else None))"
   for p x by (cases p) simp_all
 show ?thesis unfolding eq by (wire f l)
qed

subsection \<open>Traversing the container path\<close>

definition viewStepW :: "pathCM \<times> line \<Rightarrow> (line \<times> bool) + (pathCM \<times> line)" where
 "viewStepW s = (case s of (fs,l) \<Rightarrow> case fs of
    [] \<Rightarrow> Inl (l,True)
  | f#rest \<Rightarrow> (case peel f l of None \<Rightarrow> Inl (l,False) | Some q \<Rightarrow> Inr (rest,q)))"

lemma C_view [wired]:
 assumes path: "C A p" and input: "C A l"
 shows "C A (\<lambda>s. view (p s) (l s))"
proof -
 let ?m = "\<lambda>s::pathCM \<times> line. length (fst s)"
 let ?V = "\<lambda>s::pathCM \<times> line. Suc (costL (wire (fst s)) + linePay (snd s))"
 let ?f = "\<lambda>s::pathCM \<times> line. view (fst s) (snd s)"
 have run: "C wire ?f"
 proof (rule C_tail_id[where step=viewStepW and m="?m" and V="?V" and K=14])
  show "C wire viewStepW" unfolding viewStepW_def by wire
 next
  fix u
  show "(case viewStepW u of Inl y \<Rightarrow> y | Inr z \<Rightarrow> ?f z) = ?f u"
    by (cases u, rename_tac fs l, case_tac fs)
       (simp_all add: viewStepW_def split: option.splits)
 next
  fix u z assume "viewStepW u = Inr z"
  then show "?m z < ?m u" by (cases u)
     (auto simp: viewStepW_def split: list.splits option.splits)
 next
  fix u show "costL (wire u) \<le> ?V u"
   by (cases u) (simp add: linePay_bound)
 next
  fix u z assume s: "viewStepW u = Inr z"
  obtain f fs l q where h: "u=(f#fs,l)" "z=(fs,q)" "peel f l=Some q"
   using s by (cases u) (auto simp: viewStepW_def split: list.splits option.splits)
  show "?V z \<le> ?V u" using linePay_peel[OF h(3)] by (simp add: h; arith)
 next
  fix u show "?V u \<le> 14 * costL (wire u)"
    using linePay_bound[of "snd u"] by (cases u) (simp; arith)
 qed
 show ?thesis using C_comp[OF C_pair[OF path input] run] by simp
qed

end
