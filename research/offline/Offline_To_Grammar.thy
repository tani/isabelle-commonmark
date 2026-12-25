theory Offline_To_Grammar
  imports Offline_Machine RTG_Tapes.Grammar_To_Tape RTG_Stacks.Lanes
begin

section \<open>From off-line transducers back to certified grammars\<close>

text \<open>An off-line machine is simulated by the local tape machine of the tape
  compiler. Lane \<open>None\<close> holds the input tape, lane \<open>Some i\<close> the work tape i.
  One off-line step costs card 'i + 3 local operations: read and emit, move the
  input head, write and move every work tape, return.

  The tape alphabet must be finite, so the input alphabet is finite here.
  An input letter is \<open>Inl x\<close>, a work symbol is \<open>Inr (Inl a)\<close>; the two
  remaining symbols are the left end marker and the blank. The blank marks the
  right end on the input lane and reads as z on a work lane.\<close>

type_synonym ('x,'a) tsym = "'x + 'a + bool"

abbreviation TL :: "('x,'a) tsym" where "TL \<equiv> Inr (Inr True)"
abbreviation TB :: "('x,'a) tsym" where "TB \<equiv> Inr (Inr False)"
abbreviation TW :: "'a \<Rightarrow> ('x,'a) tsym" where "TW a \<equiv> Inr (Inl a)"

instance motion :: finite
proof
  have "(UNIV :: motion set) = {MoveLeft, Stay, MoveRight}"
    using motion.exhaust by auto
  then show "finite (UNIV :: motion set)" by (metis finite.emptyI finite.insertI)
qed

text \<open>Control: at the start of a step, before the input head moves, and while
  the set of work tapes still to be updated is processed.\<close>

type_synonym ('q,'i,'a) bstate =
  "'q + ('q \<times> ('i \<Rightarrow> 'a \<times> motion) \<times> motion) + ('q \<times> ('i \<Rightarrow> 'a \<times> motion) \<times> 'i set)"

definition dec :: "'a \<Rightarrow> ('x,'a) tsym \<Rightarrow> 'a" where
  "dec z c = (case c of Inr (Inl a) \<Rightarrow> a | _ \<Rightarrow> z)"

definition decin :: "('x,'a) tsym \<Rightarrow> 'x scanned" where
  "decin c = (case c of Inl x \<Rightarrow> Letter x | Inr (Inl _) \<Rightarrow> RightEnd
     | Inr (Inr b) \<Rightarrow> if b then LeftEnd else RightEnd)"

lemma dec_simps [simp]: "dec z (TW a) = a" "dec z TB = z"
  by (simp_all add: dec_def)

fun back_machine ::
  "'a \<Rightarrow> ('q,'i,'a,'x,'o) offline \<Rightarrow>
     (('q,'i,'a) bstate, 'i option, ('x,'a) tsym, 'o) mt" where
  "back_machine z M (Inl q) h =
    (case M q (decin (h None)) (\<lambda>i. dec z (h (Some i))) of
       None \<Rightarrow> HaltT
     | Some (OStep q' im wm out) \<Rightarrow>
         (case out of None \<Rightarrow> GoT (Inr (Inl (q',wm,im)))
          | Some c \<Rightarrow> OutT (Inr (Inl (q',wm,im))) c))"
| "back_machine z M (Inr (Inl (q,wm,im))) h =
    (let next = Inr (Inr (q,wm,UNIV)) in
     case im of
       Stay \<Rightarrow> GoT next
     | MoveLeft \<Rightarrow> (if h None = TL then GoT next else MoveT next None False (h None))
     | MoveRight \<Rightarrow> (if h None = TB then GoT next else MoveT next None True (h None)))"
| "back_machine z M (Inr (Inr (q,wm,S))) h =
    (if S = {} then GoT (Inl q) else
     let i = (SOME i. i \<in> S); next = Inr (Inr (q,wm,S - {i})); a = TW (fst (wm i)) in
     case snd (wm i) of
       Stay \<Rightarrow> WriteT next (Some i) a
     | MoveLeft \<Rightarrow> MoveT next (Some i) False a
     | MoveRight \<Rightarrow> MoveT next (Some i) True a)"

lemma tape_mono:
  "tape_run B t z p q h s ys \<Longrightarrow> t \<le> u \<Longrightarrow> tape_run B u z p q h s ys"
proof (induction arbitrary: u rule: tape_run.induct)
  case ht
  show ?case by (rule tape_run.ht) (rule ht.hyps)
next
  case (gt p q h r t z s ys)
  then obtain v where u: "u = Suc v" and le: "t \<le> v" by (cases u) auto
  show ?case unfolding u by (rule tape_run.gt[OF gt.hyps(1) gt.IH[OF le]])
next
  case (ot p q h r c t z s ys)
  then obtain v where u: "u = Suc v" and le: "t \<le> v" by (cases u) auto
  show ?case unfolding u by (rule tape_run.ot[OF ot.hyps(1) ot.IH[OF le]])
next
  case (wt p q h r i a t z s ys)
  then obtain v where u: "u = Suc v" and le: "t \<le> v" by (cases u) auto
  show ?case unfolding u by (rule tape_run.wt[OF wt.hyps(1) wt.IH[OF le]])
next
  case (mt p q h r i d a s t z ys)
  then obtain v where u: "u = Suc v" and le: "t \<le> v" by (cases u) auto
  show ?case unfolding u by (rule tape_run.mt[OF mt.hyps(1,2) mt.IH[OF le]])
qed

subsection \<open>Representation of a work tape\<close>

definition cells :: "('x,'a) tsym list \<Rightarrow> nat \<Rightarrow> ('x,'a) tsym" where
  "cells L k = (if k < length L then L ! k else TB)"

lemma cells_Cons [simp]: "cells (c # L) 0 = c" "cells (c # L) (Suc k) = cells L k"
  by (simp_all add: cells_def)

lemma cells_Nil [simp]: "cells [] k = TB"
  by (simp add: cells_def)

lemma cells_tl [simp]: "cells (tl L) k = cells L (Suc k)"
  by (cases L) simp_all

lemma getcell_cells: "getcell TB L = cells L 0"
  by (cases L) (simp_all add: getcell_def)

text \<open>The stored cells on both sides lie inside the set V of visited
  positions, which is what bounds the room of the lane.\<close>

definition lrep ::
  "'a \<Rightarrow> int set \<Rightarrow> (int \<Rightarrow> 'a) \<Rightarrow> int \<Rightarrow> ('x,'a) tsym \<Rightarrow>
     ('x,'a) tsym list \<Rightarrow> ('x,'a) tsym list \<Rightarrow> bool" where
  "lrep z V f x c L R \<longleftrightarrow> dec z c = f x
     \<and> (\<forall>k. dec z (cells L k) = f (x - 1 - int k))
     \<and> (\<forall>k. dec z (cells R k) = f (x + 1 + int k))
     \<and> {x - int (length L) .. x + int (length R)} \<subseteq> V"

lemma lrep_blank: "0 \<in> V \<Longrightarrow> lrep z V (\<lambda>_. z) 0 TB [] []"
  by (simp add: lrep_def)

lemma lrep_stay:
  assumes "lrep z V f x c L R"
  shows "lrep z V (\<lambda>k. if k = x then a else f k) x (TW a) L R"
  using assms by (auto simp: lrep_def)

lemma lrep_right:
  assumes rep: "lrep z V f x c L R" and new: "x + 1 \<in> V"
  shows "lrep z V (\<lambda>k. if k = x then a else f k) (x + 1) (getcell TB R) (TW a # L) (tl R)"
  unfolding lrep_def
proof (intro conjI allI)
  have r: "dec z (cells R k) = f (x + 1 + int k)" for k
    using rep unfolding lrep_def by blast
  have l: "dec z (cells L k) = f (x - 1 - int k)" for k
    using rep unfolding lrep_def by blast
  show "dec z (getcell TB R) = (if x + 1 = x then a else f (x + 1))"
    using r[of 0] by (simp add: getcell_cells)
  show "dec z (cells (TW a # L) k) =
      (if x + 1 - 1 - int k = x then a else f (x + 1 - 1 - int k))" for k
  proof (cases k)
    case (Suc j)
    have "x + 1 - 1 - int k = x - 1 - int j" using Suc by simp
    then show ?thesis using l[of j] Suc by (simp add: algebra_simps)
  qed simp
  show "dec z (cells (tl R) k) =
      (if x + 1 + 1 + int k = x then a else f (x + 1 + 1 + int k))" for k
  proof -
    have "x + 1 + 1 + int k = x + 1 + int (Suc k)" by simp
    then show ?thesis using r[of "Suc k"] by (simp add: algebra_simps)
  qed
  have old: "{x - int (length L) .. x + int (length R)} \<subseteq> V"
    using rep unfolding lrep_def by blast
  show "{x + 1 - int (length (TW a # L)) .. x + 1 + int (length (tl R))} \<subseteq> V"
  proof
    fix y assume y: "y \<in> {x + 1 - int (length (TW a # L)) .. x + 1 + int (length (tl R))}"
    show "y \<in> V"
    proof (cases "y = x + 1")
      case True then show ?thesis using new by simp
    next
      case False
      then have "y \<in> {x - int (length L) .. x + int (length R)}"
        using y by (cases R) auto
      then show ?thesis using old by blast
    qed
  qed
qed

lemma lrep_left:
  assumes rep: "lrep z V f x c L R" and new: "x - 1 \<in> V"
  shows "lrep z V (\<lambda>k. if k = x then a else f k) (x - 1) (getcell TB L) (tl L) (TW a # R)"
  unfolding lrep_def
proof (intro conjI allI)
  have r: "dec z (cells R k) = f (x + 1 + int k)" for k
    using rep unfolding lrep_def by blast
  have l: "dec z (cells L k) = f (x - 1 - int k)" for k
    using rep unfolding lrep_def by blast
  show "dec z (getcell TB L) = (if x - 1 = x then a else f (x - 1))"
    using l[of 0] by (simp add: getcell_cells)
  show "dec z (cells (TW a # R) k) =
      (if x - 1 + 1 + int k = x then a else f (x - 1 + 1 + int k))" for k
  proof (cases k)
    case (Suc j)
    have "x - 1 + 1 + int k = x + 1 + int j" using Suc by simp
    then show ?thesis using r[of j] Suc by (simp add: algebra_simps)
  qed simp
  show "dec z (cells (tl L) k) =
      (if x - 1 - 1 - int k = x then a else f (x - 1 - 1 - int k))" for k
  proof -
    have "x - 1 - 1 - int k = x - 1 - int (Suc k)" by simp
    then show ?thesis using l[of "Suc k"] by (simp add: algebra_simps)
  qed
  have old: "{x - int (length L) .. x + int (length R)} \<subseteq> V"
    using rep unfolding lrep_def by blast
  show "{x - 1 - int (length (tl L)) .. x - 1 + int (length (TW a # R))} \<subseteq> V"
  proof
    fix y assume y: "y \<in> {x - 1 - int (length (tl L)) .. x - 1 + int (length (TW a # R))}"
    show "y \<in> V"
    proof (cases "y = x - 1")
      case True then show ?thesis using new by simp
    next
      case False
      then have "y \<in> {x - int (length L) .. x + int (length R)}"
        using y by (cases L) auto
      then show ?thesis using old by blast
    qed
  qed
qed

lemma lrep_room:
  assumes rep: "lrep z V f x c L R" and fin: "finite V" and card: "card V \<le> Suc B"
  shows "length R + length L \<le> B"
proof -
  have "{x - int (length L) .. x + int (length R)} \<subseteq> V"
    using rep unfolding lrep_def by blast
  then have "card {x - int (length L) .. x + int (length R)} \<le> card V"
    by (rule card_mono[OF fin])
  then show ?thesis using card by simp
qed

subsection \<open>Representation of the input tape\<close>

definition wsym :: "'x list \<Rightarrow> nat \<Rightarrow> ('x,'a) tsym" where
  "wsym xs p = (if p = 0 then TL else if p \<le> length xs then Inl (xs ! (p - 1)) else TB)"

definition irep ::
  "'x list \<Rightarrow> nat \<Rightarrow> ('x,'a) tsym \<Rightarrow> ('x,'a) tsym list \<Rightarrow> ('x,'a) tsym list \<Rightarrow> bool" where
  "irep xs p c L R \<longleftrightarrow> p \<le> Suc (length xs) \<and> c = wsym xs p
     \<and> L = rev (map (wsym xs) [0..<p])
     \<and> (p \<le> length xs \<longrightarrow> R = drop p (map Inl xs) \<or> R = drop p (map Inl xs) @ [TB])
     \<and> (p = Suc (length xs) \<longrightarrow> R = [])"

lemma irep_start: "irep xs 0 TL [] (map Inl xs)"
  by (simp add: irep_def wsym_def)

lemma irep_scan: "irep xs p c L R \<Longrightarrow> decin c = scan xs p"
  by (auto simp: irep_def wsym_def decin_def scan_def)

lemma irep_left_end: "irep xs p c L R \<Longrightarrow> c = TL \<longleftrightarrow> p = 0"
  by (simp add: irep_def wsym_def)

lemma irep_right_end: "irep xs p c L R \<Longrightarrow> c = TB \<longleftrightarrow> p = Suc (length xs)"
  by (auto simp: irep_def wsym_def)

lemma drop_map_Cons:
  "p < length xs \<Longrightarrow> drop p (map g xs) = g (xs ! p) # drop (Suc p) (map g xs)"
  using Cons_nth_drop_Suc[of p "map g xs"] by simp

lemma irep_right:
  assumes rep: "irep xs p c L R" and p: "p \<le> length xs"
  shows "irep xs (Suc p) (getcell TB R) (c # L) (tl R)"
proof -
  have c: "c = wsym xs p" and L: "L = rev (map (wsym xs) [0..<p])"
    and R: "R = drop p (map Inl xs) \<or> R = drop p (map Inl xs) @ [TB]"
    using rep p unfolding irep_def by blast+
  have left: "c # L = rev (map (wsym xs) [0..<Suc p])"
    by (simp add: c L)
  show ?thesis
  proof (cases "p < length xs")
    case True
    note d = drop_map_Cons[OF True, of Inl]
    have head: "getcell TB R = wsym xs (Suc p)"
      using R True by (auto simp: d getcell_def wsym_def)
    have tail: "tl R = drop (Suc p) (map Inl xs) \<or> tl R = drop (Suc p) (map Inl xs) @ [TB]"
      using R by (auto simp: d)
    show ?thesis unfolding irep_def using True left head tail by auto
  next
    case False
    then have pn: "p = length xs" using p by simp
    have head: "getcell TB R = wsym xs (Suc p)"
      using R pn by (auto simp: getcell_def wsym_def)
    have tail: "tl R = []" using R pn by auto
    show ?thesis unfolding irep_def using pn left head tail by auto
  qed
qed

lemma irep_left:
  assumes rep: "irep xs p c L R" and p: "0 < p"
  shows "irep xs (p - 1) (getcell TB L) (tl L) (c # R)"
proof -
  obtain m where m: "p = Suc m" using p by (cases p) auto
  have le: "m \<le> length xs" and c: "c = wsym xs (Suc m)"
    and L: "L = rev (map (wsym xs) [0..<Suc m])"
    using rep unfolding irep_def m by auto
  have head: "getcell TB L = wsym xs m" and tail: "tl L = rev (map (wsym xs) [0..<m])"
    by (simp_all add: L getcell_def)
  have R: "c # R = drop m (map Inl xs) \<or> c # R = drop m (map Inl xs) @ [TB]"
  proof (cases "m < length xs")
    case True
    note d = drop_map_Cons[OF True, of Inl]
    have cv: "c = Inl (xs ! m)" using c True by (simp add: wsym_def)
    have "R = drop (Suc m) (map Inl xs) \<or> R = drop (Suc m) (map Inl xs) @ [TB]"
      using rep True unfolding irep_def m by auto
    then show ?thesis using cv by (auto simp: d)
  next
    case False
    then have mn: "m = length xs" using le by simp
    have "R = []" using rep mn unfolding irep_def m by auto
    moreover have "c = TB" using c mn by (simp add: wsym_def)
    ultimately show ?thesis using mn by simp
  qed
  show ?thesis unfolding irep_def m using le head tail R by auto
qed

lemma irep_room:
  assumes rep: "irep xs p c L R"
  shows "length R + length L \<le> Suc (length xs)"
proof (cases "p \<le> length xs")
  case True
  then have "R = drop p (map Inl xs) \<or> R = drop p (map Inl xs) @ [TB]"
    and "length L = p"
    using rep unfolding irep_def by auto
  then show ?thesis using True by auto
next
  case False
  then have "p = Suc (length xs)" using rep unfolding irep_def by auto
  then show ?thesis using rep unfolding irep_def by auto
qed

subsection \<open>Updating the work tapes one at a time\<close>

lemma lanes_run:
  fixes M :: "('q,'i::finite,'a,'x,'o) offline"
  assumes "card S = n"
    and "\<And>i. i \<in> S \<Longrightarrow>
      lrep z (V i) (f i) (x i) (h (Some i)) (s (Some i, False)) (s (Some i, True))"
    and "\<And>i. i \<in> S \<Longrightarrow> x i + odelta (snd (wm i)) \<in> V i"
    and "\<And>i. finite (V i)" and "\<And>i. card (V i) \<le> Suc B"
    and "\<And>h' s'. h' None = h None \<Longrightarrow> (\<And>d. s' (None, d) = s (None, d)) \<Longrightarrow>
      (\<And>i. i \<notin> S \<Longrightarrow> h' (Some i) = h (Some i)) \<Longrightarrow>
      (\<And>i d. i \<notin> S \<Longrightarrow> s' (Some i, d) = s (Some i, d)) \<Longrightarrow>
      (\<And>i. i \<in> S \<Longrightarrow>
        lrep z (V i) (\<lambda>k. if k = x i then fst (wm i) else f i k)
          (x i + odelta (snd (wm i))) (h' (Some i)) (s' (Some i, False)) (s' (Some i, True))) \<Longrightarrow>
      tape_run B t TB (back_machine z M) (Inl q) h' s' ys"
  shows "tape_run B (t + Suc n) TB (back_machine z M) (Inr (Inr (q,wm,S))) h s ys"
  using assms
proof (induction n arbitrary: S h s)
  case 0
  have S: "S = {}" using "0.prems"(1) by (metis card_0_eq finite)
  have last: "tape_run B t TB (back_machine z M) (Inl q) h s ys"
    by (rule "0.prems"(6)) (simp_all add: S)
  have op: "back_machine z M (Inr (Inr (q,wm,S))) h = GoT (Inl q)"
    by (simp add: S)
  show ?case using tape_run.gt[where p="back_machine z M", OF op last] by simp
next
  case (Suc n)
  define i where "i = (SOME i. i \<in> S)"
  have "S \<noteq> {}" using Suc.prems(1) by auto
  then have i: "i \<in> S" unfolding i_def by (simp add: some_in_eq)
  let ?S = "S - {i}"
  let ?next = "Inr (Inr (q,wm,?S)) :: ('q,'i,'a) bstate"
  let ?a = "TW (fst (wm i)) :: ('x,'a) tsym"
  have cardS: "card ?S = n" using Suc.prems(1) i by simp
  note rep = Suc.prems(2)[OF i]
  note new = Suc.prems(3)[OF i]
  text \<open>After tape i has been updated, the rest follows by induction.\<close>
  have rest: "tape_run B (t + Suc n) TB (back_machine z M) ?next h1 s1 ys"
    if same: "h1 None = h None" "\<And>d. s1 (None, d) = s (None, d)"
      "\<And>j. j \<noteq> i \<Longrightarrow> h1 (Some j) = h (Some j)"
      "\<And>j d. j \<noteq> i \<Longrightarrow> s1 (Some j, d) = s (Some j, d)"
    and done_i: "lrep z (V i) (\<lambda>k. if k = x i then fst (wm i) else f i k)
        (x i + odelta (snd (wm i))) (h1 (Some i)) (s1 (Some i, False)) (s1 (Some i, True))"
    for h1 s1
  proof (rule Suc.IH[OF cardS _ _ Suc.prems(4,5)])
    fix j assume "j \<in> ?S"
    then show "lrep z (V j) (f j) (x j) (h1 (Some j)) (s1 (Some j, False)) (s1 (Some j, True))"
      using Suc.prems(2)[of j] same(3,4) by simp
  next
    fix j assume "j \<in> ?S"
    then show "x j + odelta (snd (wm j)) \<in> V j" using Suc.prems(3) by simp
  next
    fix h' s'
    assume a: "h' None = h1 None" "\<And>d. s' (None, d) = s1 (None, d)"
      "\<And>j. j \<notin> ?S \<Longrightarrow> h' (Some j) = h1 (Some j)"
      "\<And>j d. j \<notin> ?S \<Longrightarrow> s' (Some j, d) = s1 (Some j, d)"
      "\<And>j. j \<in> ?S \<Longrightarrow> lrep z (V j) (\<lambda>k. if k = x j then fst (wm j) else f j k)
          (x j + odelta (snd (wm j))) (h' (Some j)) (s' (Some j, False)) (s' (Some j, True))"
    show "tape_run B t TB (back_machine z M) (Inl q) h' s' ys"
    proof (rule Suc.prems(6))
      show "h' None = h None" using a(1) same(1) by simp
      show "s' (None, d) = s (None, d)" for d using a(2) same(2) by simp
      show "h' (Some j) = h (Some j)" if "j \<notin> S" for j
        using that i a(3)[of j] same(3)[of j] by auto
      show "s' (Some j, d) = s (Some j, d)" if "j \<notin> S" for j d
        using that i a(4)[of j d] same(4)[of j d] by auto
      show "lrep z (V j) (\<lambda>k. if k = x j then fst (wm j) else f j k)
          (x j + odelta (snd (wm j))) (h' (Some j)) (s' (Some j, False)) (s' (Some j, True))"
        if "j \<in> S" for j
      proof (cases "j = i")
        case True
        have hi: "h' (Some i) = h1 (Some i)"
          and sF: "s' (Some i, False) = s1 (Some i, False)"
          and sT: "s' (Some i, True) = s1 (Some i, True)"
          using a(3)[of i] a(4)[of i] by auto
        show ?thesis unfolding True hi sF sT by (rule done_i)
      next
        case False
        then show ?thesis using a(5) that by simp
      qed
    qed
  qed
  have opS: "back_machine z M (Inr (Inr (q,wm,S))) h =
      (case snd (wm i) of
         Stay \<Rightarrow> WriteT ?next (Some i) ?a
       | MoveLeft \<Rightarrow> MoveT ?next (Some i) False ?a
       | MoveRight \<Rightarrow> MoveT ?next (Some i) True ?a)"
    using \<open>S \<noteq> {}\<close> by (simp add: Let_def i_def[symmetric])
  have steps: "t + Suc (Suc n) = Suc (t + Suc n)" by simp
  show ?case
  proof (cases "snd (wm i)")
    case Stay
    have op: "back_machine z M (Inr (Inr (q,wm,S))) h = WriteT ?next (Some i) ?a"
      using opS Stay by simp
    have done_i: "lrep z (V i) (\<lambda>k. if k = x i then fst (wm i) else f i k)
        (x i + odelta (snd (wm i))) ((h(Some i := ?a)) (Some i))
        (s (Some i, False)) (s (Some i, True))"
      using lrep_stay[OF rep] Stay by (simp add: odelta_def)
    have "tape_run B (t + Suc n) TB (back_machine z M) ?next (h(Some i := ?a)) s ys"
      by (rule rest[of "h(Some i := ?a)" s, OF _ _ _ _ done_i]) simp_all
    then show ?thesis unfolding steps by (rule tape_run.wt[where p="back_machine z M", OF op])
  next
    case MoveRight
    have op: "back_machine z M (Inr (Inr (q,wm,S))) h = MoveT ?next (Some i) True ?a"
      using opS MoveRight by simp
    let ?s = "side s (Some i) True ?a"
    let ?h = "h(Some i := getcell TB (s (Some i, True)))"
    have mem: "x i + 1 \<in> V i" using new MoveRight by (simp add: odelta_def)
    have sides: "?s (Some i, False) = ?a # s (Some i, False)"
      "?s (Some i, True) = tl (s (Some i, True))"
      by (simp_all add: side_def)
    have done_i: "lrep z (V i) (\<lambda>k. if k = x i then fst (wm i) else f i k)
        (x i + odelta (snd (wm i))) (?h (Some i)) (?s (Some i, False)) (?s (Some i, True))"
      using lrep_right[OF rep mem] MoveRight sides by (simp add: odelta_def)
    have room: "room B ?s (Some i)"
      unfolding room_def by (rule lrep_room[OF done_i Suc.prems(4,5)])
    have "tape_run B (t + Suc n) TB (back_machine z M) ?next ?h ?s ys"
      by (rule rest[of ?h ?s, OF _ _ _ _ done_i]) (simp_all add: side_def)
    then show ?thesis unfolding steps by (rule tape_run.mt[where p="back_machine z M", OF op room])
  next
    case MoveLeft
    have op: "back_machine z M (Inr (Inr (q,wm,S))) h = MoveT ?next (Some i) False ?a"
      using opS MoveLeft by simp
    let ?s = "side s (Some i) False ?a"
    let ?h = "h(Some i := getcell TB (s (Some i, False)))"
    have mem: "x i - 1 \<in> V i" using new MoveLeft by (simp add: odelta_def)
    have sides: "?s (Some i, True) = ?a # s (Some i, True)"
      "?s (Some i, False) = tl (s (Some i, False))"
      by (simp_all add: side_def)
    have done_i: "lrep z (V i) (\<lambda>k. if k = x i then fst (wm i) else f i k)
        (x i + odelta (snd (wm i))) (?h (Some i)) (?s (Some i, False)) (?s (Some i, True))"
      using lrep_left[OF rep mem] MoveLeft sides by (simp add: odelta_def)
    have room: "room B ?s (Some i)"
      unfolding room_def by (rule lrep_room[OF done_i Suc.prems(4,5)])
    have "tape_run B (t + Suc n) TB (back_machine z M) ?next ?h ?s ys"
      by (rule rest[of ?h ?s, OF _ _ _ _ done_i]) (simp_all add: side_def)
    then show ?thesis unfolding steps by (rule tape_run.mt[where p="back_machine z M", OF op room])
  qed
qed

subsection \<open>Simulating whole runs\<close>

definition brep ::
  "'a \<Rightarrow> ('i \<Rightarrow> int set) \<Rightarrow> 'x list \<Rightarrow> ('q,'i,'a,'o) oconfig \<Rightarrow>
     ('i option \<Rightarrow> ('x,'a) tsym) \<Rightarrow> ('i option \<times> bool, ('x,'a) tsym) store \<Rightarrow> bool" where
  "brep z V xs C h s \<longleftrightarrow>
     irep xs (oip C) (h None) (s (None, False)) (s (None, True)) \<and>
     (\<forall>i. lrep z (V i) (ocell C i) (ohd C i) (h (Some i))
            (s (Some i, False)) (s (Some i, True)))"

lemma back_run:
  fixes M :: "('q,'i::finite,'a,'x,'o) offline"
  assumes "orun xs M m C = Some Cf" and "ostep xs M Cf = None"
    and "\<And>r D i. r \<le> m \<Longrightarrow> orun xs M r C = Some D \<Longrightarrow> ohd D i \<in> V i"
    and "\<And>i. finite (V i)" and "\<And>i. card (V i) \<le> Suc B"
    and "Suc (length xs) \<le> B" and "brep z V xs C h s"
  shows "\<exists>ys. oout Cf = oout C @ ys \<and>
    tape_run B ((card (UNIV :: 'i set) + 3) * m) TB (back_machine z M) (Inl (ost C)) h s ys"
  using assms(1,3,7)
proof (induction m arbitrary: C h s)
  case 0
  have eq: "C = Cf" using "0.prems"(1) by simp
  have inp: "irep xs (oip C) (h None) (s (None, False)) (s (None, True))"
    and work: "\<And>i. dec z (h (Some i)) = ocell C i (ohd C i)"
    using "0.prems"(3) unfolding brep_def lrep_def by blast+
  have "back_machine z M (Inl (ost C)) h = HaltT"
  proof -
    have "M (ost C) (scan xs (oip C)) (\<lambda>i. ocell C i (ohd C i)) = None"
      using assms(2) unfolding eq[symmetric] ostep_def
      by (auto split: option.splits ostep.splits)
    then show ?thesis by (simp add: irep_scan[OF inp] work)
  qed
  then have "tape_run B 0 TB (back_machine z M) (Inl (ost C)) h s []"
    by (rule tape_run.ht[where p="back_machine z M"])
  then show ?case using eq by simp
next
  case (Suc m)
  obtain C1 where st: "ostep xs M C = Some C1" and run: "orun xs M m C1 = Some Cf"
    using Suc.prems(1) by (auto split: option.splits)
  have inp: "irep xs (oip C) (h None) (s (None, False)) (s (None, True))"
    and reps: "\<And>i. lrep z (V i) (ocell C i) (ohd C i) (h (Some i))
        (s (Some i, False)) (s (Some i, True))"
    using Suc.prems(3) unfolding brep_def by blast+
  have work: "(\<lambda>i. dec z (h (Some i))) = (\<lambda>i. ocell C i (ohd C i))"
    using reps unfolding lrep_def by blast
  obtain q' im wm out where
      act: "M (ost C) (scan xs (oip C)) (\<lambda>i. ocell C i (ohd C i)) = Some (OStep q' im wm out)"
    and C1: "C1 = (| ost = q', oip = step_input (length xs) im (oip C),
        ohd = (\<lambda>i. ohd C i + odelta (snd (wm i))),
        ocell = (\<lambda>i k. if k = ohd C i then fst (wm i) else ocell C i k),
        oout = (case out of None \<Rightarrow> oout C | Some c \<Rightarrow> oout C @ [c]) |)"
    using st unfolding ostep_def by (auto split: option.splits ostep.splits)
  have inside: "\<And>r D i. r \<le> m \<Longrightarrow> orun xs M r C1 = Some D \<Longrightarrow> ohd D i \<in> V i"
    using Suc.prems(2)[of "Suc r" for r] st by simp
  have newpos: "ohd C i + odelta (snd (wm i)) \<in> V i" for i
    using inside[of 0 C1 i] C1 by simp
  let ?N = "card (UNIV :: 'i set)"
  let ?t = "(?N + 3) * m"
  let ?mid = "Inr (Inl (q',wm,im)) :: ('q,'i,'a) bstate"
  let ?lanes = "Inr (Inr (q',wm,UNIV)) :: ('q,'i,'a) bstate"
  have q1: "ost C1 = q'" using C1 by simp
  text \<open>After the input head has moved, the work tapes are updated and the
    induction hypothesis applies.\<close>
  have after: "\<exists>ys. oout Cf = oout C1 @ ys \<and>
      tape_run B (?t + Suc ?N) TB (back_machine z M) ?lanes h1 s1 ys"
    if inp1: "irep xs (oip C1) (h1 None) (s1 (None, False)) (s1 (None, True))"
      and same: "\<And>i. h1 (Some i) = h (Some i)" "\<And>i d. s1 (Some i, d) = s (Some i, d)"
    for h1 s1
  proof -
    obtain ys where out_ys: "oout Cf = oout C1 @ ys"
    proof -
      have "oout Cf = oout C1 @ drop (length (oout C1)) (oout Cf)"
      proof -
        have mono: "\<exists>w. oout E = oout D @ w" if "orun xs M k D = Some E" for k D E
          using that
        proof (induction k arbitrary: D)
          case (Suc k)
          then obtain D1 where d: "ostep xs M D = Some D1" "orun xs M k D1 = Some E"
            by (auto split: option.splits)
          have "\<exists>w. oout D1 = oout D @ w"
            using d(1) unfolding ostep_def by (auto split: option.splits ostep.splits)
          then show ?case using Suc.IH[OF d(2)] by auto
        qed simp
        then show ?thesis using run by fastforce
      qed
      then show thesis by (rule that)
    qed
    have "tape_run B (?t + Suc ?N) TB (back_machine z M) ?lanes h1 s1 ys"
    proof (rule lanes_run[where S=UNIV and n="?N" and z=z and V=V and f="ocell C" and x="ohd C"])
      show "card (UNIV :: 'i set) = ?N" by simp
      show "lrep z (V i) (ocell C i) (ohd C i) (h1 (Some i))
          (s1 (Some i, False)) (s1 (Some i, True))" for i
        using reps[of i] by (simp add: same)
      show "ohd C i + odelta (snd (wm i)) \<in> V i" for i by (rule newpos)
      show "finite (V i)" for i by (rule assms(4))
      show "card (V i) \<le> Suc B" for i by (rule assms(5))
      fix h' s'
      assume a: "h' None = h1 None" "\<And>d. s' (None, d) = s1 (None, d)"
        "\<And>i. i \<in> UNIV \<Longrightarrow> lrep z (V i)
            (\<lambda>k. if k = ohd C i then fst (wm i) else ocell C i k)
            (ohd C i + odelta (snd (wm i))) (h' (Some i)) (s' (Some i, False)) (s' (Some i, True))"
      have "brep z V xs C1 h' s'"
        unfolding brep_def using inp1 a C1 by simp
      have "\<exists>ys'. oout Cf = oout C1 @ ys' \<and>
          tape_run B ?t TB (back_machine z M) (Inl (ost C1)) h' s' ys'"
        by (rule Suc.IH[OF run _ \<open>brep z V xs C1 h' s'\<close>]) (rule inside)
      then obtain ys' where ys': "oout Cf = oout C1 @ ys'"
          "tape_run B ?t TB (back_machine z M) (Inl (ost C1)) h' s' ys'"
        by blast
      then show "tape_run B ?t TB (back_machine z M) (Inl q') h' s' ys"
        using out_ys q1 by simp
    qed
    then show ?thesis using out_ys by blast
  qed
  text \<open>The input head.\<close>
  have moved: "\<exists>ys. oout Cf = oout C1 @ ys \<and>
      tape_run B (?t + Suc (Suc ?N)) TB (back_machine z M) ?mid h s ys"
  proof -
    have steps: "?t + Suc (Suc ?N) = Suc (?t + Suc ?N)" by simp
    have stay: ?thesis
      if op: "back_machine z M ?mid h = GoT ?lanes" and pos: "oip C1 = oip C"
    proof -
      obtain ys where ys: "oout Cf = oout C1 @ ys"
          "tape_run B (?t + Suc ?N) TB (back_machine z M) ?lanes h s ys"
        using after[of h s] inp pos by auto
      show ?thesis unfolding steps using ys(1) tape_run.gt[OF op ys(2)] by blast
    qed
    have move: ?thesis
      if op: "back_machine z M ?mid h = MoveT ?lanes None d (h None)"
        and rep1: "irep xs (oip C1) (getcell TB (s (None, d)))
          (side s None d (h None) (None, False)) (side s None d (h None) (None, True))"
      for d
    proof -
      let ?s = "side s None d (h None)"
      let ?h = "h(None := getcell TB (s (None, d)))"
      obtain ys where ys: "oout Cf = oout C1 @ ys"
          "tape_run B (?t + Suc ?N) TB (back_machine z M) ?lanes ?h ?s ys"
        using after[of ?h ?s] rep1 by (auto simp: side_def)
      have room: "room B ?s None"
        unfolding room_def using irep_room[OF rep1] assms(6) by linarith
      show ?thesis unfolding steps using ys(1) tape_run.mt[OF op room ys(2)] by blast
    qed
    have pos: "oip C1 = step_input (length xs) im (oip C)" using C1 by simp
    have le: "oip C \<le> Suc (length xs)" using inp unfolding irep_def by blast
    show ?thesis
    proof (cases im)
      case Stay
      show ?thesis by (rule stay) (simp_all add: Stay pos step_input_def)
    next
      case MoveLeft
      show ?thesis
      proof (cases "oip C = 0")
        case True
        have end_: "h None = TL" using irep_left_end[OF inp] True by simp
        show ?thesis by (rule stay) (simp_all add: MoveLeft end_ pos step_input_def True)
      next
        case False
        have nend: "h None \<noteq> TL" using irep_left_end[OF inp] False by simp
        have p1: "oip C1 = oip C - 1" using pos MoveLeft False by (simp add: step_input_def)
        show ?thesis
        proof (rule move[where d=False])
          show "back_machine z M ?mid h = MoveT ?lanes None False (h None)"
            using nend MoveLeft by simp
          have "irep xs (oip C - 1) (getcell TB (s (None, False)))
              (tl (s (None, False))) (h None # s (None, True))"
            by (rule irep_left[OF inp]) (use False in simp)
          then show "irep xs (oip C1) (getcell TB (s (None, False)))
              (side s None False (h None) (None, False)) (side s None False (h None) (None, True))"
            by (simp add: p1 side_def)
        qed
      qed
    next
      case MoveRight
      show ?thesis
      proof (cases "oip C = Suc (length xs)")
        case True
        have end_: "h None = TB" using irep_right_end[OF inp] True by simp
        show ?thesis by (rule stay) (simp_all add: MoveRight end_ pos step_input_def True)
      next
        case False
        have nend: "h None \<noteq> TB" using irep_right_end[OF inp] False by simp
        have p1: "oip C1 = Suc (oip C)" using pos MoveRight False by (simp add: step_input_def)
        show ?thesis
        proof (rule move[where d=True])
          show "back_machine z M ?mid h = MoveT ?lanes None True (h None)"
            using nend MoveRight by simp
          have "irep xs (Suc (oip C)) (getcell TB (s (None, True)))
              (h None # s (None, False)) (tl (s (None, True)))"
            by (rule irep_right[OF inp]) (use False le in simp)
          then show "irep xs (oip C1) (getcell TB (s (None, True)))
              (side s None True (h None) (None, False)) (side s None True (h None) (None, True))"
            by (simp add: p1 side_def)
        qed
      qed
    qed
  qed
  then obtain ys where ys: "oout Cf = oout C1 @ ys"
      "tape_run B (?t + Suc (Suc ?N)) TB (back_machine z M) ?mid h s ys"
    by blast
  have total: "(?N + 3) * Suc m = Suc (?t + Suc (Suc ?N))" by simp
  show ?case
  proof (cases out)
    case None
    have op: "back_machine z M (Inl (ost C)) h = GoT ?mid"
      using act None by (simp add: irep_scan[OF inp] work)
    have "oout C1 = oout C" using C1 None by simp
    then show ?thesis unfolding total using ys(1) tape_run.gt[OF op ys(2)] by auto
  next
    case (Some c)
    have op: "back_machine z M (Inl (ost C)) h = OutT ?mid c"
      using act Some by (simp add: irep_scan[OF inp] work)
    have "oout C1 = oout C @ [c]" using C1 Some by simp
    then have "oout Cf = oout C @ (c # ys)" using ys(1) by simp
    then show ?thesis unfolding total using tape_run.ot[where p="back_machine z M", OF op ys(2)] by blast
  qed
qed

subsection \<open>The grammar\<close>

lemma ovisited_finite: "finite (ovisited xs M k C i)"
proof -
  have "ovisited xs M k C i \<subseteq> (\<lambda>j. ohd (the (orun xs M j C)) i) ` {..k}"
    unfolding ovisited_def by force
  then show ?thesis by (rule finite_subset) simp
qed

theorem offline_tape_run:
  fixes M :: "('q,'i::finite,'a,'x,'o) offline"
  assumes comp: "offline_computes S h c z M q0 f"
  shows "tape_run (max 3 (S + 1) * (length xs + 1) - 2)
    ((length xs + 1) ^ h * ((card (UNIV :: 'i set) + 3) * c)) TB (back_machine z M) (Inl q0)
    (case_option TL (\<lambda>_. TB)) (raw (None, True) (map Inl xs)) (f xs)"
proof -
  let ?n = "length xs"
  let ?B = "max 3 (S + 1) * (?n + 1) - 2"
  let ?C = "ostart q0 z :: ('q,'i,'a,'o) oconfig"
  obtain k Cf where run: "orun xs M k ?C = Some Cf" and halt: "ostep xs M Cf = None"
    and out: "oout Cf = f xs" and time: "k \<le> c * (?n + 1) ^ h"
    and space: "\<And>i. card (ovisited xs M k ?C i) \<le> S * (?n + 1)"
    using comp unfolding offline_computes_def by blast
  let ?V = "ovisited xs M k ?C"
  have "3 * (?n + 1) \<le> max 3 (S + 1) * (?n + 1)" by (rule mult_le_mono1) simp
  then have inroom: "Suc ?n \<le> ?B" by simp
  have "(S + 1) * (?n + 1) \<le> max 3 (S + 1) * (?n + 1)" by (rule mult_le_mono1) simp
  moreover have "(S + 1) * (?n + 1) = S * (?n + 1) + (?n + 1)" by (simp add: distrib_right)
  ultimately have card: "card (?V i) \<le> Suc ?B" for i
    using space[of i] inroom by linarith
  have inside: "ohd D i \<in> ?V i" if "r \<le> k" "orun xs M r ?C = Some D" for r D i
    using that unfolding ovisited_def by blast
  have start: "0 \<in> ?V i" for i
    using inside[of 0 ?C i] by (simp add: ostart_def)
  have rep: "brep z ?V xs ?C (case_option TL (\<lambda>_. TB)) (raw (None, True) (map Inl xs))"
    unfolding brep_def
  proof (intro conjI allI)
    show "irep xs (oip ?C) (case_option TL (\<lambda>_. TB) None)
        (raw (None, True) (map Inl xs) (None, False)) (raw (None, True) (map Inl xs) (None, True))"
      using irep_start[of xs] by (simp add: ostart_def raw_def)
    show "lrep z (?V i) (ocell ?C i) (ohd ?C i) (case_option TL (\<lambda>_. TB) (Some i))
        (raw (None, True) (map Inl xs) (Some i, False))
        (raw (None, True) (map Inl xs) (Some i, True))" for i
      using lrep_blank[OF start[of i], of z] by (simp add: ostart_def raw_def)
  qed
  have "\<exists>ys. oout Cf = oout ?C @ ys \<and>
    tape_run ?B ((card (UNIV :: 'i set) + 3) * k) TB (back_machine z M) (Inl (ost ?C))
       (case_option TL (\<lambda>_. TB)) (raw (None, True) (map Inl xs)) ys"
    by (rule back_run[where V="?V" and B="?B", OF run halt _ ovisited_finite card inroom rep])
      (rule inside)
  then obtain ys where ys: "oout Cf = oout ?C @ ys"
    "tape_run ?B ((card (UNIV :: 'i set) + 3) * k) TB (back_machine z M) (Inl (ost ?C))
       (case_option TL (\<lambda>_. TB)) (raw (None, True) (map Inl xs)) ys"
    by blast
  have result: "ys = f xs" using ys(1) out by (simp add: ostart_def)
  have "(card (UNIV :: 'i set) + 3) * k
      \<le> (card (UNIV :: 'i set) + 3) * (c * (?n + 1) ^ h)"
    using time by (rule mult_le_mono2)
  also have "\<dots> = (?n + 1) ^ h * ((card (UNIV :: 'i set) + 3) * c)"
    by (simp only: ac_simps)
  finally have le: "(card (UNIV :: 'i set) + 3) * k
      \<le> (?n + 1) ^ h * ((card (UNIV :: 'i set) + 3) * c)" .
  have "ost ?C = q0" by (simp add: ostart_def)
  then show ?thesis using tape_mono[OF ys(2) le] result by simp
qed

theorem offline_to_grammar:
  fixes M :: "('q::finite,'i::finite,'a::finite,'x::finite,'o::finite) offline"
  assumes h: "1 \<le> h" and names: "h \<le> card (UNIV :: 'k::finite set)"
    and comp: "offline_computes S h c z M q0 f"
  shows "\<exists>G :: (unit, ('i option \<times> bool) option + ('k \<times> bool),
        ('x,'a) tsym + ((('q,'i,'a) bstate \<times> ('i option \<Rightarrow> ('x,'a) tsym))
          \<times> ('i option \<times> bool) option), 'x, 'o) grammar.
     certified G \<and> grammar_nesting G = h \<and> multiplier G = max 3 (S + 1) \<and>
     (\<forall>xs ys. generates G xs ys \<longleftrightarrow> ys = f xs)"
proof -
  obtain l :: "(('k \<times> bool) \<times> ('k \<times> bool)) list" where l: "fresh_pairs l" "length l = h"
    using finite_names[OF names] by blast
  have code: "inj (Inl :: 'x \<Rightarrow> ('x,'a) tsym)" by (simp add: inj_def)
  have K: "3 \<le> max 3 (S + 1)" by simp
  have len: "1 \<le> length l" using h l(2) by simp
  have run: "tape_run (max 3 (S + 1) * (length xs + 1) - 2)
      ((length xs + 1) ^ length l * ((card (UNIV :: 'i set) + 3) * c)) TB (back_machine z M) (Inl q0)
      (case_option TL (\<lambda>_. TB)) (raw (None, True) (map Inl xs)) (f xs)" for xs
    unfolding l(2) by (rule offline_tape_run[OF comp])
  note res = tape_to_grammar[OF code K l(1) len run]
  show ?thesis
    using res l(2) by (intro exI conjI allI) (assumption | simp add: input_clock_def)+
qed

subsection \<open>Machines with a finite closed state set\<close>

text \<open>The forward direction delivers machines over an infinite state type with
  a finite closed set Q of states. Renaming Q into any large enough finite type
  preserves the computation, so the grammar construction applies to them too.\<close>

definition ren_step :: "('q \<Rightarrow> 's) \<Rightarrow> ('q,'i,'a,'o) ostep \<Rightarrow> ('s,'i,'a,'o) ostep" where
  "ren_step e x = (case x of OStep q im wm out \<Rightarrow> OStep (e q) im wm out)"

definition ren_conf :: "('q \<Rightarrow> 's) \<Rightarrow> ('q,'i,'a,'o) oconfig \<Rightarrow> ('s,'i,'a,'o) oconfig" where
  "ren_conf e C = \<lparr> ost = e (ost C), oip = oip C, ohd = ohd C, ocell = ocell C, oout = oout C \<rparr>"

lemma offline_rename:
  fixes M :: "('q,'i,'a,'x,'o) offline" and e :: "'q \<Rightarrow> 's"
  assumes inj: "inj_on e Q" and q0: "q0 \<in> Q"
    and closed: "\<forall>s\<in>Q. \<forall>sc v s' im wm out.
      M s sc v = Some (OStep s' im wm out) \<longrightarrow> s' \<in> Q"
    and comp: "offline_computes S h c z M q0 f"
  shows "offline_computes S h c z
    (\<lambda>t sc v. if t \<in> e ` Q then map_option (ren_step e) (M (the_inv_into Q e t) sc v) else None)
    (e q0) f"
    (is "offline_computes S h c z ?M (e q0) f")
  unfolding offline_computes_def
proof
  fix xs :: "'x list"
  have step: "ostep xs ?M (ren_conf e C) = map_option (ren_conf e) (ostep xs M C) \<and>
      (\<forall>D. ostep xs M C = Some D \<longrightarrow> ost D \<in> Q)" if C: "ost C \<in> Q" for C
  proof -
    have inv: "the_inv_into Q e (e (ost C)) = ost C" by (rule the_inv_into_f_f[OF inj C])
    have mem: "e (ost C) \<in> e ` Q" using C by (rule imageI)
    show ?thesis
    proof (cases "M (ost C) (scan xs (oip C)) (\<lambda>i. ocell C i (ohd C i))")
      case None
      then show ?thesis using inv mem by (simp add: ostep_def ren_conf_def)
    next
      case (Some x)
      obtain q' im wm out where x: "x = OStep q' im wm out" by (cases x)
      have "q' \<in> Q" using closed C Some x by blast
      then show ?thesis
        using Some x inv mem
        by (simp add: ostep_def ren_conf_def ren_step_def split: option.split cong: if_cong)
    qed
  qed
  have runs: "orun xs ?M k (ren_conf e C) = map_option (ren_conf e) (orun xs M k C)"
    if "ost C \<in> Q" for k C
    using that
  proof (induction k arbitrary: C)
    case (Suc k)
    show ?case
    proof (cases "ostep xs M C")
      case None
      then show ?thesis using step[OF Suc.prems] by simp
    next
      case (Some D)
      then have "ost D \<in> Q" using step[OF Suc.prems] by blast
      then show ?thesis using Some step[OF Suc.prems] Suc.IH by simp
    qed
  qed simp
  obtain k C where run: "orun xs M k (ostart q0 z) = Some C" and halt: "ostep xs M C = None"
    and out: "oout C = f xs" and time: "k \<le> c * (length xs + 1) ^ h"
    and space: "\<And>i. card (ovisited xs M k (ostart q0 z) i) \<le> S * (length xs + 1)"
    using comp unfolding offline_computes_def by blast
  have start: "ostart (e q0) z = ren_conf e (ostart q0 z :: ('q,'i,'a,'o) oconfig)"
    by (simp add: ostart_def ren_conf_def)
  have init: "ost (ostart q0 z :: ('q,'i,'a,'o) oconfig) \<in> Q" using q0 by (simp add: ostart_def)
  have last: "ost C \<in> Q"
  proof -
    have "ost E \<in> Q" if "orun xs M n D = Some E" "ost D \<in> Q" for n D E
      using that
    proof (induction n arbitrary: D)
      case (Suc n)
      then obtain D1 where d: "ostep xs M D = Some D1" "orun xs M n D1 = Some E"
        by (auto split: option.splits)
      have "ost D1 \<in> Q" using step[OF Suc.prems(2)] d(1) by blast
      then show ?case using Suc.IH[OF d(2)] by blast
    qed simp
    then show ?thesis using run init by blast
  qed
  have run': "orun xs ?M k (ostart (e q0) z) = Some (ren_conf e C)"
    unfolding start runs[OF init] run by simp
  have halt': "ostep xs ?M (ren_conf e C) = None"
    using step[OF last] halt by simp
  have visited: "ovisited xs ?M k (ostart (e q0) z) i = ovisited xs M k (ostart q0 z) i"
    (is "?L = ?R") for i
  proof (intro set_eqI iffI)
    fix y assume "y \<in> ?L"
    then obtain D j where y: "y = ohd D i" and j: "j \<le> k"
      and D: "orun xs ?M j (ostart (e q0) z) = Some D"
      unfolding ovisited_def mem_Collect_eq by (elim exE conjE)
    from D obtain E where E: "orun xs M j (ostart q0 z) = Some E" and DE: "D = ren_conf e E"
      unfolding start runs[OF init] by auto
    have "y = ohd E i" using y DE by (simp add: ren_conf_def)
    then show "y \<in> ?R"
      unfolding ovisited_def mem_Collect_eq using j E by (intro exI conjI)
  next
    fix y assume "y \<in> ?R"
    then obtain E j where y: "y = ohd E i" and j: "j \<le> k"
      and E: "orun xs M j (ostart q0 z) = Some E"
      unfolding ovisited_def mem_Collect_eq by (elim exE conjE)
    have D: "orun xs ?M j (ostart (e q0) z) = Some (ren_conf e E)"
      unfolding start runs[OF init] E by simp
    have "y = ohd (ren_conf e E) i" using y by (simp add: ren_conf_def)
    then show "y \<in> ?L"
      unfolding ovisited_def mem_Collect_eq using j D by (intro exI conjI)
  qed
  show "\<exists>k C. orun xs ?M k (ostart (e q0) z) = Some C \<and> ostep xs ?M C = None \<and>
      oout C = f xs \<and> k \<le> c * (length xs + 1) ^ h \<and>
      (\<forall>i. card (ovisited xs ?M k (ostart (e q0) z) i) \<le> S * (length xs + 1))"
  proof (intro exI conjI allI)
    show "orun xs ?M k (ostart (e q0) z) = Some (ren_conf e C)" by (rule run')
    show "ostep xs ?M (ren_conf e C) = None" by (rule halt')
    show "oout (ren_conf e C) = f xs" using out by (simp add: ren_conf_def)
    show "k \<le> c * (length xs + 1) ^ h" by (rule time)
    show "card (ovisited xs ?M k (ostart (e q0) z) i) \<le> S * (length xs + 1)" for i
      unfolding visited by (rule space)
  qed
qed

theorem closed_offline_to_grammar:
  fixes M :: "('q,'i::finite,'a::finite,'x::finite,'o::finite) offline"
  assumes h: "1 \<le> h" and names: "h \<le> card (UNIV :: 'k::finite set)"
    and Q: "finite Q" "q0 \<in> Q" "card Q \<le> card (UNIV :: 's::finite set)"
    and closed: "\<forall>s\<in>Q. \<forall>sc v s' im wm out.
      M s sc v = Some (OStep s' im wm out) \<longrightarrow> s' \<in> Q"
    and comp: "offline_computes S h c z M q0 f"
  shows "\<exists>G :: (unit, ('i option \<times> bool) option + ('k \<times> bool),
        ('x,'a) tsym + ((('s,'i,'a) bstate \<times> ('i option \<Rightarrow> ('x,'a) tsym))
          \<times> ('i option \<times> bool) option), 'x, 'o) grammar.
     certified G \<and> grammar_nesting G = h \<and> multiplier G = max 3 (S + 1) \<and>
     (\<forall>xs ys. generates G xs ys \<longleftrightarrow> ys = f xs)"
proof -
  obtain e :: "'q \<Rightarrow> 's" where e: "inj_on e Q"
    using card_le_inj[OF Q(1) finite Q(3)] by blast
  show ?thesis
    by (rule offline_to_grammar[OF h names offline_rename[OF e Q(2) closed comp]])
qed

ML \<open>
  val endpoints = @{thms offline_tape_run offline_to_grammar closed_offline_to_grammar}
  val _ = if null (Thm_Deps.all_oracles endpoints) andalso forall (null o Thm.hyps_of) endpoints
          then () else error "Unexpected proof dependency"
\<close>

end
