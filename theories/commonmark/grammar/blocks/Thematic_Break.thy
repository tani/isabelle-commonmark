theory Thematic_Break
  imports RTG.RTG_Syntax Lookahead_Window
begin

section \<open>Reversible line probes\<close>

rtg_fragment scan_probe :: "'i \<Rightarrow> 'i \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow>
    ('a option \<Rightarrow> ('i,'a,scalar) phrase) \<Rightarrow> ('i,'a,scalar) phrase" where
  "scan_probe i j p k" ::=
    \<open>scan_while i j p\<close>
    inspect "v" (\<open>drain j i\<close> \<open>k (v i)\<close>)
  rtg_end

lemma scan_probe_derives:
  assumes ij: "i \<noteq> j" and empty: "s j = []" and cap: "length (s i) \<le> n"
    and cont: "derives n (k (case dropWhile p (s i) of [] \<Rightarrow> None | x # _ \<Rightarrow> Some x)) s out t"
  shows "derives n (scan_probe i j p k) s out t"
proof -
  define u where "u = s(i := dropWhile p (s i), j := rev (takeWhile p (s i)))"
  have scan: "derives n (scan_while i j p) s [] u"
    using scan_while_derives[OF ij, of s n p] empty cap by (simp add: u_def)
  have part: "length (takeWhile p (s i)) + length (dropWhile p (s i)) = length (s i)"
    by (metis length_append takeWhile_dropWhile_id)
  have bound: "length (u j) + length (u i) \<le> n"
    using cap ij part by (simp add: u_def)
  have eq: "u(j := [], i := rev (u j) @ u i) = s"
    using ij empty by (auto simp: u_def fun_eq_iff)
  have restore: "derives n (drain j i) u [] s"
    using drain_derives[of j i u n] ij bound eq by simp
  have inspect: "derives n (Predict (\<lambda>v. drain j i ;; k (v i))) u out t"
    using derives_seq0[OF restore cont] ij by (simp add: u_def peek_def derives.inspect split: list.splits)
  show ?thesis unfolding scan_probe_def by (rule derives_seq0[OF scan inspect])
qed

rtg_fragment scan2_probe :: "'i \<Rightarrow> 'i \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow>
    ('a option \<Rightarrow> ('i,'a,scalar) phrase) \<Rightarrow> ('i,'a,scalar) phrase" where
  "scan2_probe i j p q k" ::=
    \<open>scan_while i j p\<close>
    \<open>scan_while i j q\<close>
    inspect "v" (\<open>drain j i\<close> \<open>k (v i)\<close>)
  rtg_end

lemma scan2_probe_derives:
  assumes ij: "i \<noteq> j" and empty: "s j = []" and cap: "length (s i) \<le> n"
    and cont: "derives n (k (case dropWhile q (dropWhile p (s i)) of [] \<Rightarrow> None | x # _ \<Rightarrow> Some x)) s out t"
  shows "derives n (scan2_probe i j p q k) s out t"
proof -
  define a where "a = takeWhile p (s i)"
  define b where "b = takeWhile q (dropWhile p (s i))"
  define c where "c = dropWhile q (dropWhile p (s i))"
  have decomp: "s i = a @ b @ c" by (simp add: a_def b_def c_def)
  define u where "u = s(i := b @ c, j := rev a)"
  define v where "v = s(i := c, j := rev b @ rev a)"
  have first: "derives n (scan_while i j p) s [] u"
    using scan_while_derives[OF ij, of s n p] empty cap
    by (simp add: u_def a_def b_def c_def)
  have ub: "length (u i) + length (u j) \<le> n"
    using decomp cap ij by (simp add: u_def)
  have uv: "u(i := dropWhile q (u i), j := rev (takeWhile q (u i)) @ u j) = v"
    using ij by (auto simp: u_def v_def b_def c_def fun_eq_iff)
  have second: "derives n (scan_while i j q) u [] v"
    using scan_while_derives[OF ij ub, of q] uv by simp
  have vb: "length (v j) + length (v i) \<le> n"
    using decomp cap ij by (simp add: v_def)
  have eq: "v(j := [], i := rev (v j) @ v i) = s"
    using ij empty decomp by (auto simp: v_def fun_eq_iff)
  have restore: "derives n (drain j i) v [] s"
    using drain_derives[of j i v n] ij vb eq by simp
  have inspect: "derives n (Predict (\<lambda>w. drain j i ;; k (w i))) v out t"
    using derives_seq0[OF restore cont] ij by (simp add: v_def c_def peek_def derives.inspect split: list.splits)
  show ?thesis unfolding scan2_probe_def by (rule derives_seq0[OF first derives_seq0[OF second inspect]])
qed

definition tape_horizontal :: "scalar \<Rightarrow> bool" where
  "tape_horizontal c \<longleftrightarrow> point c = 32 \<or> point c = 9"

rtg_token underline_result :: "('a \<Rightarrow> scalar) \<Rightarrow> 'a list \<Rightarrow> nat option" where
  "underline_result dec xs" ::=
    "(case xs of [] \<Rightarrow> None | x # _ \<Rightarrow>
    let c = dec x in
    if dropWhile (\<lambda>y. tape_horizontal (dec y))
        (dropWhile (\<lambda>y. dec y = c) xs) = []
    then (if point c = (ASCII ''='') then Some 1 else if point c = (ASCII ''-'') then Some 2 else None)
    else None)"
rtg_end

rtg_fragment underline_probe :: "'i \<Rightarrow> 'i \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow>
    (nat option \<Rightarrow> ('i,'a,scalar) phrase) \<Rightarrow> ('i,'a,scalar) phrase" where
  "underline_probe i j dec k" ::=
    bind_top "window i 1" "xs" (
      case_top "xs"
        on "[]" (\<open>k None\<close>)
        on "x # _" (
          let_top "c" "dec x" (
            bind_top "scan2_probe i j (\<lambda>y. dec y = c) (\<lambda>y. tape_horizontal (dec y))" "z" (
              \<open>k (if z = None then
                   (if point c = (ASCII ''='') then Some 1 else if point c = (ASCII ''-'') then Some 2 else None)
                 else None)\<close>))))
  rtg_end

lemma scan_result_empty: "((case z of [] \<Rightarrow> None | y # _ \<Rightarrow> Some y) = None) = (z = [])"
  by (cases z) simp_all

lemma underline_probe_derives:
  assumes "i \<noteq> j" "s j = []" "length (s i) \<le> n"
    "derives n (k (underline_result dec (s i))) s out t"
  shows "derives n (underline_probe i j dec k) s out t"
proof -
  have body: "derives n ((\<lambda>xs. case xs of [] \<Rightarrow> k None | x # _ \<Rightarrow>
    let c = dec x in scan2_probe i j (\<lambda>y. dec y = c) (\<lambda>y. tape_horizontal (dec y))
      (\<lambda>z. k (if z = None then
        (if point c = 61 then Some 1 else if point c = 45 then Some 2 else None)
        else None))) (take 1 (s i))) s out t"
  proof (cases "s i")
    case Nil then show ?thesis using assms by (simp add: underline_result_def)
  next
    case (Cons x xs)
    define r where "r = dropWhile (\<lambda>y. tape_horizontal (dec y))
      (dropWhile (\<lambda>y. dec y = dec x) (s i))"
    have h: "derives n (k (if (case r of [] \<Rightarrow> None | y # _ \<Rightarrow> Some y) = None then
      (if point (dec x) = 61 then Some 1 else if point (dec x) = 45 then Some 2 else None)
      else None)) s out t"
      using assms(4) by (simp only: underline_result_def Cons list.case Let_def scan_result_empty r_def)
    have h': "derives n (scan2_probe i j (\<lambda>y. dec y = dec x) (\<lambda>y. tape_horizontal (dec y))
      (\<lambda>z. k (if z = None then
        (if point (dec x) = 61 then Some 1 else if point (dec x) = 45 then Some 2 else None)
        else None))) s out t"
      by (rule scan2_probe_derives[OF assms(1-3)]) (use h in \<open>simp only: r_def\<close>)
    show ?thesis using h' Cons by (simp add: Let_def)
  qed
  show ?thesis unfolding underline_probe_def
    by (rule window_derives[where s=s and i=i and n=n and m=1]) (rule assms(3), rule body)
qed

lemma scan_probe_general_derives:
  assumes ij: "i \<noteq> j" and cap: "length (s i) + length (s j) \<le> n"
    and cont: "derives n (k (case dropWhile p (s i) of [] \<Rightarrow> None | x # _ \<Rightarrow> Some x))
      (s(j := [], i := rev (s j) @ s i)) out t"
  shows "derives n (scan_probe i j p k) s out t"
proof -
  define u where "u = s(i := dropWhile p (s i), j := rev (takeWhile p (s i)) @ s j)"
  have scan: "derives n (scan_while i j p) s [] u"
    using scan_while_derives[OF ij cap, of p] by (simp only: u_def)
  have part: "length (takeWhile p (s i)) + length (dropWhile p (s i)) = length (s i)"
    by (metis length_append takeWhile_dropWhile_id)
  have bound: "length (u j) + length (u i) \<le> n"
    using cap ij part by (simp add: u_def)
  have eq: "u(j := [], i := rev (u j) @ u i) = s(j := [], i := rev (s j) @ s i)"
    using ij by (auto simp: u_def fun_eq_iff)
  have restore: "derives n (drain j i) u [] (s(j := [], i := rev (s j) @ s i))"
    using drain_derives[of j i u n] ij bound eq by simp
  have inspect: "derives n (Predict (\<lambda>v. drain j i ;; k (v i))) u out t"
    using derives_seq0[OF restore cont] ij by (simp add: u_def peek_def derives.inspect split: list.splits)
  show ?thesis unfolding scan_probe_def by (rule derives_seq0[OF scan inspect])
qed

fun thematic_count :: "nat \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow> scalar \<Rightarrow>
    (bool \<Rightarrow> ('i,'a,scalar) phrase) \<Rightarrow> ('i,'a,scalar) phrase" where
  "thematic_count 0 i j dec c k =
    (scan_while i j (\<lambda>x. dec x = c \<or> tape_horizontal (dec x)) ;;
      Predict (\<lambda>v. drain j i ;; k (v i = None)))"
| "thematic_count (Suc m) i j dec c k =
    (scan_while i j (\<lambda>x. tape_horizontal (dec x)) ;;
      Predict (\<lambda>v. case v i of
        None \<Rightarrow> drain j i ;; k False
      | Some x \<Rightarrow> if dec x = c then move1 i j ;; thematic_count m i j dec c k
                  else drain j i ;; k False))"

fun thematic_count_result :: "nat \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow> scalar \<Rightarrow> 'a list \<Rightarrow> bool" where
  "thematic_count_result 0 dec c xs =
    (dropWhile (\<lambda>x. dec x = c \<or> tape_horizontal (dec x)) xs = [])"
| "thematic_count_result (Suc m) dec c xs =
    (case dropWhile (\<lambda>x. tape_horizontal (dec x)) xs of [] \<Rightarrow> False
      | x # rest \<Rightarrow> dec x = c \<and> thematic_count_result m dec c rest)"

lemma thematic_count_derives:
  assumes ij: "i \<noteq> j" and cap: "length (s i) + length (s j) \<le> n"
    and cont: "derives n (k (thematic_count_result m dec c (s i)))
      (s(j := [], i := rev (s j) @ s i)) out t"
  shows "derives n (thematic_count m i j dec c k) s out t"
  using cap cont
proof (induction m arbitrary: s)
  case (0 s)
  have eq: "((case dropWhile (\<lambda>x. dec x = c \<or> tape_horizontal (dec x)) (s i) of
      [] \<Rightarrow> None | x # _ \<Rightarrow> Some x) = None) =
      (dropWhile (\<lambda>x. dec x = c \<or> tape_horizontal (dec x)) (s i) = [])"
    by (cases "dropWhile (\<lambda>x. dec x = c \<or> tape_horizontal (dec x)) (s i)")
      (simp_all only: list.case option.distinct list.distinct HOL.simp_thms)
  have h: "derives n (scan_probe i j (\<lambda>x. dec x = c \<or> tape_horizontal (dec x))
      (\<lambda>z. k (z = None))) s out t"
    by (rule scan_probe_general_derives[OF ij "0.prems"(1)]) (use "0.prems"(2) in \<open>simp only: eq thematic_count_result.simps\<close>)
  show ?case using h by (simp only: thematic_count.simps scan_probe_def)
next
  case (Suc m)
  define p where "p = (\<lambda>x. tape_horizontal (dec x))"
  define a where "a = takeWhile p (s i)"
  define b where "b = dropWhile p (s i)"
  define u where "u = s(i := b, j := rev a @ s j)"
  define orig where "orig = s(j := [], i := rev (s j) @ s i)"
  have parts: "s i = a @ b" by (simp add: a_def b_def)
  have scan: "derives n (scan_while i j p) s [] u"
    using scan_while_derives[OF ij Suc.prems(1), of p] by (simp only: u_def a_def b_def)
  have ub: "length (u i) + length (u j) \<le> n"
    using ij Suc.prems(1) parts by (simp add: u_def)
  have restored: "u(j := [], i := rev (u j) @ u i) = orig"
    using ij parts by (auto simp: u_def orig_def fun_eq_iff)
  have restore: "derives n (drain j i) u [] orig"
    using drain_derives[of j i u n] ij ub restored by simp
  have inspect: "derives n (Predict (\<lambda>v. case v i of None \<Rightarrow> drain j i ;; k False
    | Some x \<Rightarrow> if dec x = c then move1 i j ;; thematic_count m i j dec c k
      else drain j i ;; k False)) u out t"
  proof (cases b)
    case Nil
    have h: "derives n (k False) orig out t"
      using Suc.prems(2) Nil by (simp only: thematic_count_result.simps b_def[symmetric] p_def[symmetric] orig_def[symmetric] list.case)
    show ?thesis using derives_seq0[OF restore h] ij Nil
      by (simp add: u_def peek_def derives.inspect)
  next
    case (Cons x xs)
    show ?thesis
    proof (cases "dec x = c")
      case False
      have h: "derives n (k False) orig out t"
        using Suc.prems(2) Cons False by (simp only: thematic_count_result.simps b_def[symmetric] p_def[symmetric] orig_def[symmetric] list.case False HOL.simp_thms)
      show ?thesis using derives_seq0[OF restore h] ij Cons False
        by (simp add: u_def peek_def derives.inspect)
    next
      case True
      define v where "v = u(i := xs, j := x # u j)"
      have room: "length (u j) < n" using ub ij Cons by (simp add: u_def)
      have move: "derives n (move1 i j) u [] v"
        unfolding v_def by (rule move1_derives[where src=i and dst=j and s=u and x=x and xs=xs and n=n]) (use ij Cons room in \<open>simp_all add: u_def\<close>)
      have vb: "length (v i) + length (v j) \<le> n"
        using ub ij Cons by (simp add: v_def u_def)
      have veq: "v(j := [], i := rev (v j) @ v i) = orig"
        using ij Cons parts by (auto simp: v_def u_def orig_def fun_eq_iff)
      have vi: "v i = xs" using ij by (simp add: v_def)
      have h: "derives n (k (thematic_count_result m dec c (v i)))
        (v(j := [], i := rev (v j) @ v i)) out t"
        using Suc.prems(2) Cons True
        by (simp only: vi veq[unfolded vi] thematic_count_result.simps p_def[symmetric] b_def[symmetric] orig_def[symmetric] list.case True HOL.simp_thms)
      have tail: "derives n (thematic_count m i j dec c k) v out t"
        by (rule Suc.IH[OF vb h])
      show ?thesis using derives_seq0[OF move tail] ij Cons True
        by (simp add: u_def peek_def derives.inspect)
    qed
  qed
  show ?case using derives_seq0[OF scan inspect]
    by (simp only: thematic_count.simps p_def)
qed

rtg_fragment thematic_probe :: "'i \<Rightarrow> 'i \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow>
    (bool \<Rightarrow> ('i,'a,scalar) phrase) \<Rightarrow> ('i,'a,scalar) phrase" where
  "thematic_probe i j dec k" ::=
    bind_top "scan_probe i j (\<lambda>x. tape_horizontal (dec x))" "z" (
      case_top "z"
        on "None" (\<open>k False\<close>)
        on "Some x" (
          let_top "c" "dec x" (
            when_top "point c = (ASCII ''-'') \<or> point c = (ASCII ''_'') \<or> point c = (ASCII ''*'')" (
              \<open>thematic_count 3 i j dec c k\<close>)
            otherwise_top (\<open>k False\<close>))))
  rtg_end

rtg_predicate thematic_result :: "('a \<Rightarrow> scalar) \<Rightarrow> 'a list \<Rightarrow> bool" where
  "thematic_result dec xs" ::=
    "(case dropWhile (\<lambda>x. tape_horizontal (dec x)) xs of
    [] \<Rightarrow> False | x # _ \<Rightarrow> let c = dec x in
      (point c = (ASCII ''-'') \<or> point c = (ASCII ''_'') \<or> point c = (ASCII ''*'')) \<and> thematic_count_result 3 dec c xs)"
rtg_end

lemma thematic_probe_derives:
  assumes ij: "i \<noteq> j" and empty: "s j = []" and cap: "length (s i) \<le> n"
    and cont: "derives n (k (thematic_result dec (s i))) s out t"
  shows "derives n (thematic_probe i j dec k) s out t"
proof -
  define r where "r = dropWhile (\<lambda>x. tape_horizontal (dec x)) (s i)"
  have body: "derives n ((\<lambda>z. case z of None \<Rightarrow> k False | Some x \<Rightarrow>
      let c = dec x in if point c = 45 \<or> point c = 95 \<or> point c = 42
      then thematic_count 3 i j dec c k else k False)
      (case r of [] \<Rightarrow> None | x # _ \<Rightarrow> Some x)) s out t"
  proof (cases r)
    case Nil
    then show ?thesis using cont by (simp only: thematic_result_def r_def[symmetric] list.case option.case)
  next
    case (Cons x xs)
    show ?thesis
    proof (cases "point (dec x) = 45 \<or> point (dec x) = 95 \<or> point (dec x) = 42")
      case False
      then show ?thesis using cont Cons
        by (simp only: thematic_result_def r_def[symmetric] list.case option.case Let_def HOL.simp_thms if_False)
    next
      case True
      have eq: "s(j := [], i := rev (s j) @ s i) = s"
        using ij empty by (auto simp: fun_eq_iff)
      have h: "derives n (k (thematic_count_result 3 dec (dec x) (s i)))
          (s(j := [], i := rev (s j) @ s i)) out t"
        using cont Cons True by (simp only: eq thematic_result_def r_def[symmetric] list.case Let_def HOL.simp_thms)
      have count: "derives n (thematic_count 3 i j dec (dec x) k) s out t"
        by (rule thematic_count_derives[where i=i and j=j and s=s and n=n]) (rule ij, use cap empty in simp, rule h)
      show ?thesis using count Cons True by (simp only: list.case option.case Let_def if_True)
    qed
  qed
  show ?thesis unfolding thematic_probe_def
    by (rule scan_probe_derives[OF ij empty cap]) (use body in \<open>simp only: r_def\<close>)
qed

end
