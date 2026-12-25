theory HTML_Stop
  imports Thematic_Break RTG.RTG_Syntax
begin

fun fixed_search :: "nat \<Rightarrow> ('a list \<Rightarrow> bool) \<Rightarrow> 'a list \<Rightarrow> bool" where
  "fixed_search m p [] = p []"
| "fixed_search m p (x # xs) = (p (take m (x # xs)) \<or> fixed_search m p xs)"

rtg_fragment fixed_loop :: "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> 'a \<Rightarrow> nat \<Rightarrow> ('a list \<Rightarrow> bool) \<Rightarrow> ('i,'a,scalar) phrase" where
  "fixed_loop i j f mark m p" ::=
    while "\<lambda>v. v i \<noteq> None \<and> v f = None" decreases "i" (
      bind_top "window i m" "xs" (
        when_top "p xs" (push "f" "mark") otherwise_top (\<open>move1 i j\<close>)))
rtg_end

rtg_fragment fixed_probe :: "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> 'a \<Rightarrow> nat \<Rightarrow> ('a list \<Rightarrow> bool) \<Rightarrow>
    (bool \<Rightarrow> ('i,'a,scalar) phrase) \<Rightarrow> ('i,'a,scalar) phrase" where
  "fixed_probe i j f mark m p k" ::=
    \<open>fixed_loop i j f mark m p\<close>
    if_top "\<lambda>v. v f = None" (
      \<open>drain j i\<close> \<open>k False\<close>
    ) else_top (
      pop "f" \<open>drain j i\<close> \<open>k True\<close>)
rtg_end

lemma fixed_probe_general_derives:
  assumes ij: "i \<noteq> j" and if_: "i \<noteq> f" and jf: "j \<noteq> f"
    and empty: "s f = []" and positive: "0 < n"
    and cap: "length (s i) + length (s j) \<le> n" and pn: "\<not> p []"
    and cont: "derives n (k (fixed_search m p (s i)))
       (s(j := [], i := rev (s j) @ s i)) out t"
  shows "derives n (fixed_probe i j f mark m p k) s out t"
  using empty cap cont
proof (induction "s i" arbitrary: s)
  case Nil
  have eq: "s(j := [], i := rev (s j) @ s i) = s(j := [], i := rev (s j))"
    using Nil.hyps by simp
  have restore: "derives n (drain j i) s [] (s(j := [], i := rev (s j) @ s i))"
    by (rule drain_derives) (use ij Nil.prems(2) in auto)
  have stop: "derives n (fixed_loop i j f mark m p) s [] s"
    unfolding fixed_loop_def by (rule derives.stop) (use Nil.hyps in \<open>simp add: peek_def\<close>)
  have post: "derives n (Predict (\<lambda>v. if v f = None then drain j i ;; k False
      else Discard f ;; drain j i ;; k True)) s out t"
    using derives_seq0[OF restore Nil.prems(3)] Nil.hyps Nil.prems(1) pn
    by (simp add: peek_def derives.inspect)
  show ?case unfolding fixed_probe_def by (rule derives_seq0[OF stop post])
next
  case (Cons x xs)
  have sx: "s i = x # xs" using Cons.hyps(2) by simp
  show ?case
  proof (cases "p (take m (s i))")
    case True
    define u where "u = s(f := [mark])"
    have put: "derives n (Store f mark) s [] u"
      using scalar_put[of s f n mark] Cons.prems(1) positive by (simp add: u_def)
    have body: "derives n (window i m (\<lambda>ys. if p ys then Store f mark else move1 i j)) s [] u"
      by (rule window_derives[where n=n]) (use Cons.prems(2) True put in auto)
    have stop: "derives n (fixed_loop i j f mark m p) u [] u"
      unfolding fixed_loop_def by (rule derives.stop) (simp add: u_def peek_def)
    have guard: "(\<lambda>v. v i \<noteq> None \<and> v f = None) (peek s)"
      using sx Cons.prems(1) by (simp add: peek_def)
    have loop: "derives n (fixed_loop i j f mark m p) s [] u"
      unfolding fixed_loop_def by (rule derives_more0[OF guard body stop[unfolded fixed_loop_def]])
        (simp add: u_def peek_def)
    have toss: "derives n (Discard f) u [] s"
      using scalar_toss[where s=u and i=f and a=mark and xs="[]" and n=n] Cons.prems(1)
      by (simp add: u_def fun_upd_idem)
    have restore: "derives n (drain j i) s [] (s(j := [], i := rev (s j) @ s i))"
      by (rule drain_derives) (use ij Cons.prems(2) in auto)
    have kt: "derives n (k True) (s(j := [], i := rev (s j) @ s i)) out t"
      using Cons.prems(3) True sx by simp
    have post: "derives n (Predict (\<lambda>v. if v f = None then drain j i ;; k False
       else Discard f ;; drain j i ;; k True)) u out t"
      using derives_seq0[OF toss derives_seq0[OF restore kt]]
      by (simp add: u_def peek_def derives.inspect)
    show ?thesis unfolding fixed_probe_def by (rule derives_seq0[OF loop post])
  next
    case False
    define u where "u = s(i := xs, j := x # s j)"
    have room: "length (s j) < n" using Cons.prems(2) sx by simp
    have move: "derives n (move1 i j) s [] u"
      unfolding u_def by (rule move1_derives[OF ij sx room])
    have body: "derives n (window i m (\<lambda>ys. if p ys then Store f mark else move1 i j)) s [] u"
      by (rule window_derives[where n=n]) (use Cons.prems(2) False move in auto)
    have ui: "u i = xs" and uf: "u f = []" using ij if_ jf Cons.prems(1) by (simp_all add: u_def)
    have cap: "length (u i) + length (u j) \<le> n" using ij Cons.prems(2) sx by (simp add: u_def)
    have eq: "u(j := [], i := rev (u j) @ u i) = s(j := [], i := rev (s j) @ s i)"
      using ij sx by (auto simp: u_def fun_eq_iff)
    have cont: "derives n (k (fixed_search m p (u i))) (u(j := [], i := rev (u j) @ u i)) out t"
      unfolding eq using Cons.prems(3) False sx by (simp only: ui fixed_search.simps HOL.simp_thms)
    have tail: "derives n (fixed_probe i j f mark m p k) u out t"
      by (rule Cons.hyps(1)[OF ui[symmetric] uf cap cont])
    have guard: "(\<lambda>v. v i \<noteq> None \<and> v f = None) (peek s)"
      using sx Cons.prems(1) by (simp add: peek_def)
    from tail obtain v a b where loop: "derives n (fixed_loop i j f mark m p) u a v"
      and post: "derives n (Predict (\<lambda>v. if v f = None then drain j i ;; k False
       else Discard f ;; drain j i ;; k True)) v b t" and out: "out = a @ b"
      unfolding fixed_probe_def by (cases rule: derives.cases) auto
    have whole: "derives n (fixed_loop i j f mark m p) s a v"
      unfolding fixed_loop_def by (rule derives_more0[OF guard body loop[unfolded fixed_loop_def]])
        (use ij sx in \<open>simp add: u_def\<close>)
    show ?thesis unfolding fixed_probe_def out by (rule derives.seq[OF whole post])
  qed
qed

rtg_token tape_html_lower :: "scalar \<Rightarrow> scalar" where
  "tape_html_lower c" ::=
    "(if 65 \<le> point c \<and> point c \<le> 90 then scalar_of (point c + 32) else c)"
rtg_end

rtg_predicate tape_html_window :: "nat \<Rightarrow> scalar list \<Rightarrow> bool" where
  "tape_html_window ty xs" ::=
    "(if ty = 1 then
      (take 2 xs = ascii ''</'' \<and>
      (\<exists>s\<in>set [''pre'', ''script'', ''style'', ''textarea''].
      take (length s) (map tape_html_lower (drop 2 xs)) = ascii s \<and>
      take 1 (drop (2 + length s) xs) = ascii ''>''))
      else if ty = 2 then take 3 xs = ascii ''-->''
      else if ty = 3 then take 2 xs = ascii ''?>''
      else if ty = 4 then take 1 xs = ascii ''>''
      else if ty = 5 then take 3 xs = ascii '']]>''
      else False)"
rtg_end

rtg_predicate tape_html_end :: "nat \<Rightarrow> scalar list \<Rightarrow> bool" where
  "tape_html_end ty xs" ::=
    "(if ty = 6 \<or> ty = 7 then list_all tape_horizontal xs
      else fixed_search 11 (tape_html_window ty) xs)"
rtg_end

rtg_fragment html_end_probe :: "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> 'a \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow> nat \<Rightarrow>
  (bool \<Rightarrow> ('i,'a,scalar) phrase) \<Rightarrow> ('i,'a,scalar) phrase" where
  "html_end_probe i j f mark dec ty k" ::=
    when_top "ty = 6 \<or> ty = 7" (
      bind_top "scan_probe i j (\<lambda>x. tape_horizontal (dec x))" "z" (\<open>k (z = None)\<close>)
    ) otherwise_top (
      \<open>fixed_probe i j f mark 11 (\<lambda>xs. tape_html_window ty (map dec xs)) k\<close>)
rtg_end

lemma fixed_search_map:
  "fixed_search m (\<lambda>ys. p (map f ys)) xs = fixed_search m p (map f xs)"
proof (induction xs)
  case Nil then show ?case by simp
next
  case (Cons a xs)
  have eq: "map f (take m (a # xs)) = take m (f a # map f xs)"
    using take_map[of m f "a # xs"] by simp
  show ?case using Cons.IH by (simp only: fixed_search.simps list.map eq)
qed

lemma tape_html_window_empty [simp]: "\<not> tape_html_window ty []"
  by (simp add: tape_html_window_def ascii_def)

lemma fixed_probe_derives:
  assumes "i \<noteq> j" "i \<noteq> f" "j \<noteq> f" "s j = []" "s f = []" "0 < n"
    "length (s i) \<le> n" "\<not> p []" "derives n (k (fixed_search m p (s i))) s out t"
  shows "derives n (fixed_probe i j f mark m p k) s out t"
proof -
  have eq: "s(j := [], i := rev (s j) @ s i) = s"
    using assms(1,4) by (auto simp: fun_eq_iff)
  show ?thesis by (rule fixed_probe_general_derives[where i=i and j=j and f=f and s=s and n=n, OF assms(1-3,5,6)])
    (use assms(4,7-9) eq in auto)
qed

lemma html_end_probe_derives:
  assumes "i \<noteq> j" "i \<noteq> f" "j \<noteq> f" "s j = []" "s f = []" "0 < n"
    "length (s i) \<le> n" "derives n (k (tape_html_end ty (map dec (s i)))) s out t"
  shows "derives n (html_end_probe i j f mark dec ty k) s out t"
proof (cases "ty = 6 \<or> ty = 7")
  case True
  have eq: "((case dropWhile (\<lambda>x. tape_horizontal (dec x)) xs of [] \<Rightarrow> None | x # _ \<Rightarrow> Some x) = None)
    = list_all tape_horizontal (map dec xs)" for xs
    by (induction xs) (auto split: list.splits)
  have h: "derives n (scan_probe i j (\<lambda>x. tape_horizontal (dec x)) (\<lambda>z. k (z = None))) s out t"
    by (rule scan_probe_derives[OF assms(1,4,7)])
       (use assms(8) True eq in \<open>simp add: tape_html_end_def\<close>)
  show ?thesis using h True by (simp add: html_end_probe_def)
next
  case False
  have h: "derives n (fixed_probe i j f mark 11 (\<lambda>xs. tape_html_window ty (map dec xs)) k) s out t"
    by (rule fixed_probe_derives[OF assms(1-7)])
      (use assms(8) False in \<open>simp_all add: tape_html_end_def fixed_search_map\<close>)
  show ?thesis using h False by (simp add: html_end_probe_def)
qed

end
