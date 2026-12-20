theory Sequence_Space
imports Leaf_Space
begin

section \<open>Amortized size of all block and definition payloads\<close>

abbreviation forestB_mass where "forestB_mass bs \<equiv> sum_list (map leaf_mass bs)"
definition sib_mass where "sib_mass s = forestB_mass (flushB s)"
lemma empty_mass [simp]: "sib_mass emptyB = 0" by (simp add: sib_mass_def flushB_def)
lemma blank_mass [simp]: "sib_mass (blankB s) = sib_mass s"
 by (simp add: sib_mass_def blankB_def flushB_def split: option.splits batch.splits)
lemma add_mass:
 "sib_mass (addB s v) = sib_mass s + (case v of None \<Rightarrow> 0 | Some b \<Rightarrow> leaf_mass b)"
 by (cases v) (simp_all add: sib_mass_def addB_def flushB_def add.commute)
lemma quote_mass:
 "sib_mass (addB s (Some (Quote (rev (flushB c))))) = sib_mass s + Suc (sib_mass c)"
 by (subst add_mass) (simp add: mass_rev sib_mass_def)
lemma batches_rev:
 "sum_list (map (\<lambda>ns. Suc (sum_list ns)) (map (map leaf_mass) (rev xss))) =
  sum_list (map (\<lambda>ns. Suc (sum_list ns)) (map (map leaf_mass) xss))"
 by (simp only: map_map mass_rev)
lemma item_growth:
 "sib_mass s + sib_mass c \<le> sib_mass (addItem s d k c) \<and>
  sib_mass (addItem s d k c) \<le> sib_mass s + sib_mass c + 2"
proof (cases "pendingB s")
 case None
 then show ?thesis
  by (simp add: sib_mass_def addItem_def flushB_def mass_rev Let_def add_ac)
next
 case (Some b)
 obtain e start old items where b: "b=Batch e start old items" by (cases b) auto
 show ?thesis
  by (cases "e=d") (simp_all add: Some b sib_mass_def addItem_def flushB_def
       mass_rev Let_def sum_list_append add_ac comp_def)
qed

text \<open>A recursive call either uses a nonhorizontal marker in the current
physical line or consumes at least one line. The measured first line has
already been stripped if it belongs to a newly entered container.\<close>
primrec ticksB :: "linesCM \<Rightarrow> nat" where
 "ticksB [] = 0"
| "ticksB (x#xs) = Suc (ink x + ticksB xs)"
lemma ticksB_append [simp]: "ticksB (xs@ys) = ticksB xs + ticksB ys"
 by (induction xs) simp_all

fun needB :: "line option \<Rightarrow> linesCM \<Rightarrow> nat" where
 "needB None src = ticksB src"
| "needB (Some l) [] = 0"
| "needB (Some l) (x#xs) = Suc (ink (content l) + ticksB xs)"

fun fitsB :: "line option \<Rightarrow> linesCM \<Rightarrow> bool" where
 "fitsB None src = True"
| "fitsB (Some l) [] = True"
| "fitsB (Some l) (x#xs) = (colmass (content l) \<le> colmass x)"

fun creditB :: "tables \<Rightarrow> cursorB \<Rightarrow> nat" where
 "creditB t (Cursor s ds src) = sib_mass s + tape_mass ds + leafK t * rows_mass src + 2 * ticksB src"
fun remainingB :: "cursorB \<Rightarrow> nat" where
 "remainingB (Cursor s ds ys) = ticksB ys"

lemma sequence_budget:
 assumes fuel: "needB fl src \<le> n" and fits: "fitsB fl src"
 shows "creditB t (sequenceB n t path fl e (Cursor s ds src)) \<le>
   sib_mass s + tape_mass ds + leafK t * rows_mass src + 2 * needB fl src \<and>
   remainingB (sequenceB n t path fl e (Cursor s ds src)) \<le>
     (case fl of None \<Rightarrow> ticksB src | Some _ \<Rightarrow> ticksB (tl src))"
 using fuel fits
proof (induction n arbitrary: path fl e s ds src)
 case 0
 then show ?case by (cases src; cases fl) simp_all
next
 case (Suc n)
 show ?case
 proof (cases src)
  case Nil
  then show ?thesis by (cases fl) simp_all
 next
  case src: (Cons x xs)
  let ?i = "case fl of None \<Rightarrow> ink x | Some q \<Rightarrow> ink (content q)"
  let ?N = "Suc (?i + ticksB xs)"
  have need: "needB fl src = ?N" by (cases fl) (simp_all add: src)
  have n: "?N \<le> Suc n" using Suc.prems(1) need by simp
  have after: "ticksB xs \<le> (case fl of None \<Rightarrow> ticksB src | Some _ \<Rightarrow> ticksB (tl src))"
    by (cases fl) (simp_all add: src)
  obtain l pr where read: "(case fl of None \<Rightarrow> view path (Line 0 x) | Some p \<Rightarrow> (p,True)) = (l,pr)"
    by (cases "case fl of None \<Rightarrow> view path (Line 0 x) | Some p \<Rightarrow> (p,True)") auto
  have good: "colmass (content l) \<le> colmass x \<and> ink (content l) \<le> ?i"
   using read Suc.prems(2) by (cases fl) (auto simp: src dest: view_mass)
  have resume: "creditB t (sequenceB n t path None z (Cursor u env ys)) \<le>
       sib_mass u + tape_mass env + leafK t * rows_mass ys + 2 * ticksB ys \<and>
       remainingB (sequenceB n t path None z (Cursor u env ys)) \<le>
       (case fl of None \<Rightarrow> ticksB src | Some _ \<Rightarrow> ticksB (tl src))"
    if y: "ticksB ys \<le> ticksB xs" for z u env ys
  proof -
   have small: "needB None ys \<le> n" using n y by simp
   note ih = Suc.IH[OF small, of path z u env]
   show ?thesis using ih y after by (simp; arith)
  qed
  let ?P = "\<lambda>z. creditB t z \<le> sib_mass s + tape_mass ds + leafK t * rows_mass src + 2 * needB fl src \<and>
     remainingB z \<le> (case fl of None \<Rightarrow> ticksB src | Some _ \<Rightarrow> ticksB (tl src))"
  have nested: "?P (sequenceB n t path None False (Cursor (join child) env ys))"
    if smaller: "colmass (content q) \<le> colmass (content l) \<and> ink (content q) < ink (content l)"
    and child: "sequenceB n t (path@[f]) (Some q) z (Cursor emptyB ds src) = Cursor child env ys"
    and inc: "sib_mass (join child) \<le> sib_mass s + sib_mass child + 2"
    for q f z child env ys join
  proof -
   have drop: "needB (Some q) src < needB fl src"
    using good smaller need by (simp only: src needB.simps; arith)
   have enough: "needB (Some q) src \<le> n" using drop Suc.prems(1) by arith
   have ok: "fitsB (Some q) src" using smaller good by (simp add: src; arith)
   note branch = Suc.IH[OF enough ok, of "path@[f]" z emptyB ds]
   have bound: "sib_mass child + tape_mass env + leafK t * rows_mass ys + 2*ticksB ys \<le>
                     tape_mass ds + leafK t * rows_mass src + 2*needB (Some q) src"
    and rest: "ticksB ys \<le> ticksB xs"
     using branch child src by (simp_all)
   show ?thesis using resume[OF rest, of False "join child" env] bound drop inc by arith
  qed
  let ?op = "openLine t False True l"
  have simple: "?P (case leaf t path ?op l ds src of (v,env,ys) \<Rightarrow>
      sequenceB n t path None False (Cursor (addB s v) env ys))"
    if nq: "\<And>q. ?op \<noteq> Quoted q" and ni: "\<And>d k w q. ?op \<noteq> Item d k w q" and nb: "?op \<noteq> BlankLine"
  proof -
   obtain v env ys where leaf: "leaf t path ?op l ds src = (v,env,ys)" by (metis prod.exhaust)
   note parts = leaf_space[OF src good[THEN conjunct1] HOL.refl nq ni nb leaf]
   obtain pre where eq: "xs = pre @ ys" using parts by blast
   have rem: "ticksB ys \<le> ticksB xs" by (simp add: eq)
   have inc: "sib_mass (addB s v) + tape_mass env + leafK t * rows_mass ys \<le>
     sib_mass s + tape_mass ds + leafK t * rows_mass src"
      using parts by (simp only: add_mass; arith)
   have budget: "ticksB ys \<le> needB fl src" using rem need by simp
   show ?thesis using resume[OF rem, of False "addB s v" env] inc budget by (simp only: leaf case_prod_conv; arith)
  qed
  show ?thesis
  proof (cases pr)
   case False
   with read have no: "fl=None" by (cases fl) auto
   with read False show ?thesis by (simp add: src)
  next
   case True
   have eq: "(case fl of None \<Rightarrow> view path (Line 0 x) | Some p \<Rightarrow> (p,True)) = (l,True)"
    using read True by simp
   show ?thesis
   proof (cases ?op)
    case BlankLine
    show ?thesis
    proof (cases "e \<and> fl=None")
     case True
     then show ?thesis using eq BlankLine by (simp add: src)
    next
     case False
     have p: "?P (sequenceB n t path None e (Cursor (blankB s) ds xs))"
       using resume[OF order_refl, of e "blankB s" ds] need
       by (simp add: src algebra_simps; arith)
     show ?thesis using p by (simp add: src eq BlankLine False)
    qed
   next
    case (Quoted q)
    obtain c env ys where sub: "sequenceB n t (path@[QuoteFrame]) (Some q) False (Cursor emptyB ds src) = Cursor c env ys"
     by (cases "sequenceB n t (path@[QuoteFrame]) (Some q) False (Cursor emptyB ds src)") auto
    have p: "?P (sequenceB n t path None False (Cursor (addB s (Some (Quote (rev (flushB c))))) env ys))"
      by (rule nested[OF quoted_mass[OF Quoted] sub, where join="\<lambda>k. addB s (Some (Quote (rev (flushB k))))"]) (simp add: quote_mass)
    show ?thesis using p sub by (simp add: src eq Quoted)
   next
    case (Item d start w q)
    obtain c env ys where sub: "sequenceB n t (path@[ItemFrame w]) (Some q) (blank q) (Cursor emptyB ds src) = Cursor c env ys"
     by (cases "sequenceB n t (path@[ItemFrame w]) (Some q) (blank q) (Cursor emptyB ds src)") auto
    have p: "?P (sequenceB n t path None False (Cursor (addItem s d start c) env ys))"
      by (rule nested[OF item_mass[OF Item] sub, where join="addItem s d start"]) (rule item_growth[THEN conjunct2])
    show ?thesis using p sub by (simp add: src eq Item)
   next
    case Literal
    have h: "?P (case leaf t path ?op l ds src of (v,env,ys) \<Rightarrow>
       sequenceB n t path None False (Cursor (addB s v) env ys))"
      by (rule simple) (simp_all add: Literal)
    show ?thesis using h by (simp add: src eq Literal)
   next
    case Heading
    have h: "?P (case leaf t path ?op l ds src of (v,env,ys) \<Rightarrow>
       sequenceB n t path None False (Cursor (addB s v) env ys))"
      by (rule simple) (simp_all add: Heading)
    show ?thesis using h by (simp add: src eq Heading)
   next
    case Underline
    have h: "?P (case leaf t path ?op l ds src of (v,env,ys) \<Rightarrow>
       sequenceB n t path None False (Cursor (addB s v) env ys))"
      by (rule simple) (simp_all add: Underline)
    show ?thesis using h by (simp add: src eq Underline)
   next
    case RuleLine
    have h: "?P (case leaf t path ?op l ds src of (v,env,ys) \<Rightarrow>
       sequenceB n t path None False (Cursor (addB s v) env ys))"
      by (rule simple) (simp_all add: RuleLine)
    show ?thesis using h by (simp add: src eq RuleLine)
   next
    case Prose
    have h: "?P (case leaf t path ?op l ds src of (v,env,ys) \<Rightarrow>
       sequenceB n t path None False (Cursor (addB s v) env ys))"
      by (rule simple) (simp_all add: Prose)
    show ?thesis using h by (simp add: src eq Prose)
   qed
  qed
 qed
qed
end
