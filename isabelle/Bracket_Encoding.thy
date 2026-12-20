theory Bracket_Encoding
imports Space_Analysis
begin

section \<open>Lossless encoding of the live bracket stack\<close>

text \<open>The newest opening bracket is first. Reading down the stack, raw
suffix lengths increase, while piece heights and epochs decrease. Three
unary differences and a flag per entry encode all fields. An extra entry
records the current position, height and epoch. The shared source is
required once, no matter how many brackets are open.\<close>

datatype bracket_cell = AdvanceRaw | LowerHeight | LowerEpoch | BracketFlag bool

lemma bracket_alphabet_finite: "finite (UNIV :: bracket_cell set)"
proof -
 have eq: "(UNIV :: bracket_cell set) =
      {AdvanceRaw, LowerHeight, LowerEpoch, BracketFlag True, BracketFlag False}"
   by (rule set_eqI, rename_tac x, case_tac x) auto
 show ?thesis by (subst eq) simp
qed

fun bracket_chain :: "glyphs \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bracket list \<Rightarrow> bool" where
 "bracket_chain src r h e [] = True"
| "bracket_chain src r h e (Bracket ys k img j # bs) =
    (r \<le> length ys \<and> length ys \<le> length src \<and>
     drop (length src - length ys) src = ys \<and> k \<le> h \<and> j \<le> e \<and>
     bracket_chain src (length ys) k j bs)"

fun store_chain :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bracket list \<Rightarrow> bracket_cell list" where
 "store_chain r h e [] = []"
| "store_chain r h e (Bracket ys k img j # bs) =
    replicate (length ys-r) AdvanceRaw @ replicate (h-k) LowerHeight @
    replicate (e-j) LowerEpoch @ BracketFlag img # store_chain (length ys) k j bs"

fun read_chain :: "glyphs \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bracket_cell list \<Rightarrow> bracket list" where
 "read_chain src r h e [] = []"
| "read_chain src r h e (AdvanceRaw # w) = read_chain src (Suc r) h e w"
| "read_chain src r h e (LowerHeight # w) = read_chain src r (h-1) e w"
| "read_chain src r h e (LowerEpoch # w) = read_chain src r h (e-1) w"
| "read_chain src r h e (BracketFlag img # w) =
    Bracket (drop (length src-r) src) h img e # read_chain src r h e w"

lemma read_raw_steps:
 "read_chain src r h e (replicate n AdvanceRaw @ w) = read_chain src (r+n) h e w"
 by (induction n arbitrary: r) simp_all
lemma read_height_steps:
 "read_chain src r h e (replicate n LowerHeight @ w) = read_chain src r (h-n) e w"
 by (induction n arbitrary: h) (simp_all add: diff_diff_left)
lemma read_epoch_steps:
 "read_chain src r h e (replicate n LowerEpoch @ w) = read_chain src r h (e-n) w"
 by (induction n arbitrary: e) (simp_all add: diff_diff_left)

theorem bracket_chain_inverse:
 assumes "bracket_chain src r h e bs"
 shows "read_chain src r h e (store_chain r h e bs) = bs"
 using assms
proof (induction bs arbitrary: r h e)
 case Nil
 then show ?case by simp
next
 case (Cons b bs)
 obtain ys k img j where b: "b = Bracket ys k img j" by (cases b) simp
 have rh: "r \<le> length ys" "k \<le> h" "j \<le> e"
    "drop (length src - length ys) src = ys" "bracket_chain src (length ys) k j bs"
    using Cons.prems by (simp_all add: b)
 have arith: "r+(length ys-r) = length ys" "h-(h-k) = k" "e-(e-j) = j"
    using rh by arith+
 show ?case using Cons.IH[OF rh(5)]
   by (simp add: b read_raw_steps read_height_steps read_epoch_steps arith rh(4))
qed

theorem bracket_chain_size:
 assumes "bracket_chain src r h e bs"
 shows "length (store_chain r h e bs) \<le> length src-r + h + e + length bs"
 using assms
proof (induction bs arbitrary: r h e)
 case Nil
 then show ?case by simp
next
 case (Cons b bs)
 obtain ys k img j where b: "b = Bracket ys k img j" by (cases b) simp
 have rh: "bracket_chain src (length ys) k j bs" using Cons.prems by (simp add: b)
 show ?case using Cons.IH[OF rh] Cons.prems by (simp add: b; arith)
qed

abbreviation bracket_view where
 "bracket_view s \<equiv> Bracket (suffixI s) (heightI s) False (epoch s) # brackets s"

definition bracket_code where
 "bracket_code xs s = store_chain 0 (length xs) (length xs) (bracket_view s)"
definition read_brackets where
 "read_brackets xs w = read_chain xs 0 (length xs) (length xs) w"

section \<open>Reachability under the actual inline scanner\<close>

fun run_canonical :: "piece \<Rightarrow> bool" where
 "run_canonical (Node v) = True"
| "run_canonical (Run d k) = ((mark d = 42 \<or> mark d = 95) \<and> initial d = k)"

definition bracket_inv :: "glyphs \<Rightarrow> nat \<Rightarrow> scanner \<Rightarrow> bool" where
 "bracket_inv src n s =
    ((\<exists>p. src = p @ suffixI s) \<and> heightI s = length (pieces s) \<and>
     heightI s \<le> n \<and> epoch s \<le> n \<and> length (brackets s) \<le> n \<and>
     bracket_chain src (length (suffixI s)) (heightI s) (epoch s) (brackets s) \<and>
     (\<forall>p\<in>set (pieces s). run_canonical p))"

lemma chain_weaken:
 assumes "bracket_chain src r h e bs" "r' \<le> r" "h \<le> h'" "e \<le> e'"
 shows "bracket_chain src r' h' e' bs"
proof (cases bs)
 case Nil
 then show ?thesis by simp
next
 case (Cons b bs')
 then show ?thesis using assms by (cases b) (auto intro: order_trans)
qed

lemma suffix_component:
 assumes "\<exists>pre. xs = pre @ ys"
 shows "length ys \<le> length xs" "drop (length xs - length ys) xs = ys"
 using assms by auto

lemma suffix_compose:
 assumes "\<exists>pre. xs = pre @ ys" "\<exists>pre. ys = pre @ zs"
 shows "\<exists>pre. xs = pre @ zs"
proof -
 obtain p q where "xs = p @ ys" "ys = q @ zs" using assms by blast
 then show ?thesis by (intro exI[of _ "p @ q"]) simp
qed

lemma push_chain:
 assumes inv: "bracket_inv src n s" and canon: "run_canonical p"
     and sub: "\<exists>q. suffixI s = q @ ys"
 shows "bracket_inv src (Suc n) (pushPiece s p c ys)"
proof -
 have sub': "\<exists>q. src = q @ ys"
   using suffix_compose[OF _ sub] inv unfolding bracket_inv_def by blast
 have ch: "bracket_chain src (length ys) (Suc (heightI s)) (epoch s) (brackets s)"
   by (rule chain_weaken[where r="length (suffixI s)" and h="heightI s" and e="epoch s"])
      (use inv suffix_component(1)[OF sub] in \<open>auto simp: bracket_inv_def\<close>)
 show ?thesis using inv canon sub' ch by (auto simp: bracket_inv_def pushPiece_def)
qed

lemma open_chain:
 assumes inv: "bracket_inv src n s" and sub: "\<exists>q. suffixI s = q @ ys"
 shows "bracket_inv src (Suc n) (openBracket s img ys)"
proof -
 have sub': "\<exists>q. src = q @ ys"
   using suffix_compose[OF _ sub] inv unfolding bracket_inv_def by blast
 have sub'': "\<exists>q. src = q @ tl ys"
   by (rule suffix_compose[OF sub']) (cases ys, auto)
 have ch: "bracket_chain src (length ys) (heightI s) (epoch s) (brackets s)"
   by (rule chain_weaken[where r="length (suffixI s)" and h="heightI s" and e="epoch s"])
      (use inv suffix_component(1)[OF sub] in \<open>auto simp: bracket_inv_def\<close>)
 show ?thesis using inv sub'' ch suffix_component[OF sub']
   by (auto simp: bracket_inv_def openBracket_def Let_def)
qed

lemma pop_chain:
 assumes inv: "bracket_inv src n s"
   and top: "brackets s = Bracket raw k img j # bs"
   and sub: "\<exists>q. suffixI s = q @ ys"
 shows "bracket_inv src (Suc n)
          (Scan ys 93 (Node v # pieces s) (Suc (heightI s)) bs (epoch s))"
       "bracket_inv src (Suc n)
          (Scan ys c (Node v # drop (heightI s-k) (pieces s)) (Suc k) bs
                (if img then epoch s else Suc (epoch s)))"
proof -
 have sub': "\<exists>q. src = q @ ys"
   using suffix_compose[OF _ sub] inv unfolding bracket_inv_def by blast
 have ch: "bracket_chain src (length raw) k j bs" "k \<le> heightI s"
     "j \<le> epoch s" "length (suffixI s) \<le> length raw"
     using inv top by (simp_all add: bracket_inv_def)
 have y: "length ys \<le> length raw" using suffix_component(1)[OF sub] ch(4) by simp
 have cc: "bracket_chain src (length ys) (Suc (heightI s)) (epoch s) bs"
     "bracket_chain src (length ys) (Suc k) (if img then epoch s else Suc (epoch s)) bs"
    by (rule chain_weaken[OF ch(1) y]; use ch(2,3) in \<open>auto split: if_splits\<close>)+
 have hh: "length (drop (heightI s-k) (pieces s)) = k"
    using inv ch(2) unfolding bracket_inv_def by (simp; arith)
 have cp: "\<forall>p\<in>set (drop (heightI s-k) (pieces s)). run_canonical p"
    using inv set_drop_subset[of "heightI s-k" "pieces s"] unfolding bracket_inv_def by blast
 show "bracket_inv src (Suc n)
          (Scan ys 93 (Node v # pieces s) (Suc (heightI s)) bs (epoch s))"
   using inv sub' cc(1) top by (simp add: bracket_inv_def)
 show "bracket_inv src (Suc n)
          (Scan ys c (Node v # drop (heightI s-k) (pieces s)) (Suc k) bs
                (if img then epoch s else Suc (epoch s)))"
   using inv sub' cc(2) top cp ch(2) by (auto simp: bracket_inv_def hh split: if_splits)
qed

lemma close_chain:
 assumes inv: "bracket_inv src n s"
   and sub: "\<exists>q. suffixI s = q @ suffixI (closeBracket t ks s cs)"
 shows "bracket_inv src (Suc n) (closeBracket t ks s cs)"
proof (cases "brackets s")
 case Nil
 have h: "\<exists>q. suffixI s = q @ cs" using sub Nil by (simp add: closeBracket_def pushPiece_def)
 show ?thesis unfolding closeBracket_def Nil by (simp add: push_chain[OF inv _ h])
next
 case (Cons b bs)
 obtain raw k img j where "b=Bracket raw k img j" by (cases b) simp
 with Cons have top: "brackets s = Bracket raw k img j # bs" by simp
 let ?try = "if img \<or> j=epoch s then linkEnd t ks raw cs else None"
 show ?thesis
 proof (cases ?try)
  case None
  have h: "\<exists>q. suffixI s = q @ cs" using sub by (simp add: closeBracket_def top Let_def None)
  show ?thesis by (simp add: closeBracket_def top Let_def None pop_chain(1)[OF inv top h])
 next
  case (Some z)
  obtain d c ys where z: "z=((d,c),ys)" by (metis prod.exhaust)
  have h: "\<exists>q. suffixI s = q @ ys" using sub by (simp add: closeBracket_def top Let_def Some z)
  show ?thesis by (simp add: closeBracket_def top Let_def Some z pop_chain(2)[OF inv top h])
 qed
qed

lemma scanner_chain_next:
 assumes inv: "bracket_inv src n s" and eq: "suffixI s = c # cs"
   and step: "\<exists>zs. cs = zs @ suffixI (nextInline t ks s c cs)"
 shows "bracket_inv src (Suc n) (nextInline t ks s c cs)"
proof -
 have arm: "(\<exists>q. suffixI s = q @ suffixI z) \<longrightarrow> bracket_inv src (Suc n) z"
   if "z = nextInline t ks s c cs" for z
 proof -
  have push: "(\<exists>q. suffixI s = q @ suffixI (pushPiece s p a ys)) \<longrightarrow>
             bracket_inv src (Suc n) (pushPiece s p a ys)"
    if "run_canonical p" for p a ys
    using push_chain[OF inv that, of ys a] by (simp add: pushPiece_def)
  have open1: "bracket_inv src (Suc n) (openBracket s True cs)"
    by (rule open_chain[OF inv]) (rule exI[of _ "[c]"], simp add: eq)
  have open2: "bracket_inv src (Suc n) (openBracket s False (c#cs))"
    by (rule open_chain[OF inv]) (rule exI[of _ "[]"], simp add: eq)
  have open91: "c=91 \<Longrightarrow> bracket_inv src (Suc n) (openBracket s False (91#cs))"
    using open2 by simp
  have close: "(\<exists>q. suffixI s = q @ suffixI (closeBracket t ks s cs)) \<longrightarrow>
             bracket_inv src (Suc n) (closeBracket t ks s cs)"
    by (intro impI, rule close_chain[OF inv], assumption)
  show ?thesis unfolding that
    by (simp add: nextInline_def plainStep_def markerStep_def angleStep_def codeStep_def
        spaceStep_def Let_def open1 open2 open91 push close classify_def
        split: if_splits option.splits prod.splits)
 qed
 have sub: "\<exists>q. suffixI s = q @ suffixI (nextInline t ks s c cs)"
   by (rule suffix_compose[OF _ step]) (rule exI[of _ "[c]"], simp add: eq)
 show ?thesis using arm[of "nextInline t ks s c cs"] sub by simp
qed

lemma scanner_chain_all:
 assumes step: "\<And>s c cs. \<exists>zs. cs = zs @ suffixI (nextInline t ks s c cs)"
     and inv: "bracket_inv src m s"
 shows "bracket_inv src (m+n) (scanState n t ks s)"
 using inv
proof (induction n arbitrary: m s)
 case 0
 then show ?case by simp
next
 case (Suc n)
 show ?case
 proof (cases "suffixI s")
  case Nil
  then show ?thesis using Suc.prems by (auto simp: bracket_inv_def)
 next
  case (Cons c cs)
  have ih: "bracket_inv src (Suc m + n) (scanState n t ks (nextInline t ks s c cs))"
    using Suc.IH[OF scanner_chain_next[OF Suc.prems Cons step]] .
  then show ?thesis by (simp add: Cons)
 qed
qed

theorem scanner_bracket_bound:
 assumes step: "\<And>s c cs. \<exists>zs. cs = zs @ suffixI (nextInline t ks s c cs)"
    and n: "n \<le> length xs"
    and state: "s = scanState n t ks (Scan xs lf [] 0 [] 0)"
 shows "read_brackets xs (bracket_code xs s) = bracket_view s"
       "length (bracket_code xs s) \<le> 4 * length xs + 1"
       "heightI s = length (pieces s)"
       "\<forall>p\<in>set (pieces s). run_canonical p"
proof -
 have start: "bracket_inv xs 0 (Scan xs lf [] 0 [] 0)" by (simp add: bracket_inv_def)
 have inv: "bracket_inv xs n s" using scanner_chain_all[OF step start, of n] by (simp add: state)
 have sub: "\<exists>q. xs = q @ suffixI s" using inv unfolding bracket_inv_def by blast
 have bc: "bracket_chain xs 0 (length xs) (length xs) (bracket_view s)"
    using inv n suffix_component[OF sub] unfolding bracket_inv_def by (simp; arith)
 show "read_brackets xs (bracket_code xs s) = bracket_view s"
    unfolding read_brackets_def bracket_code_def by (rule bracket_chain_inverse[OF bc])
 show "length (bracket_code xs s) \<le> 4 * length xs + 1"
    using bracket_chain_size[OF bc] inv n unfolding bracket_code_def bracket_inv_def by (simp; arith)
 show "heightI s = length (pieces s)" "\<forall>p\<in>set (pieces s). run_canonical p"
    using inv by (simp_all add: bracket_inv_def)
qed

section \<open>Single-entry access without decoding the whole stack\<close>

text \<open>The denotational inverse read_brackets produces all snapshots.
A scan of the same word can retrieve just one opening bracket or the
current position. Only at the selected entry is a source suffix formed.\<close>

fun read_one_chain :: "glyphs \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bracket_cell list \<Rightarrow> bracket option" where
 "read_one_chain src r h e i [] = None"
| "read_one_chain src r h e i (AdvanceRaw # w) = read_one_chain src (Suc r) h e i w"
| "read_one_chain src r h e i (LowerHeight # w) = read_one_chain src r (h-1) e i w"
| "read_one_chain src r h e i (LowerEpoch # w) = read_one_chain src r h (e-1) i w"
| "read_one_chain src r h e i (BracketFlag img # w) =
   (if i=0 then Some (Bracket (drop (length src-r) src) h img e)
    else read_one_chain src r h e (i-1) w)"

lemma read_one_chain_correct:
 "read_one_chain src r h e i w =
    (if i < length (read_chain src r h e w) then Some (read_chain src r h e w ! i) else None)"
proof (induction w arbitrary: r h e i)
 case Nil
 then show ?case by simp
next
 case (Cons a w)
 then show ?case by (cases a; cases i) simp_all
qed

definition read_one_bracket where
 "read_one_bracket xs i w = read_one_chain xs 0 (length xs) (length xs) i w"

theorem read_one_bracket_correct:
 assumes "read_brackets xs w = bracket_view s"
 shows "read_one_bracket xs 0 w = Some (Bracket (suffixI s) (heightI s) False (epoch s))"
       "read_one_bracket xs (Suc i) w =
         (if i < length (brackets s) then Some (brackets s ! i) else None)"
  using assms unfolding read_brackets_def read_one_bracket_def by (simp_all add: read_one_chain_correct)

end
