theory Fence
  imports Window
begin

section \<open>Bounded heading lookahead\<close>

definition atx_result :: "scalar list \<Rightarrow> nat option" where
  "atx_result xs = (let n = length (takeWhile (\<lambda>x. point x = 35) xs);
      r = drop n xs
    in if 1 \<le> n \<and> n \<le> 6 \<and> (r = [] \<or> horizontal (hd r))
       then Some n else None)"

definition atx_probe :: "'i \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow>
    (nat option \<Rightarrow> ('i,'a,scalar) phrase) \<Rightarrow> ('i,'a,scalar) phrase" where
  "atx_probe i dec k = window i 7 (\<lambda>xs. k (atx_result (map dec xs)))"

lemma atx_probe_derives:
  assumes "length (s i) \<le> n"
    and "derives n (k (atx_result (map dec (take 7 (s i))))) s out t"
  shows "derives n (atx_probe i dec k) s out t"
  unfolding atx_probe_def by (rule window_derives) (rule assms)+

section \<open>Reversible all-elements probe\<close>

definition all_probe :: "'i \<Rightarrow> 'i \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow>
    (bool \<Rightarrow> ('i,'a,scalar) phrase) \<Rightarrow> ('i,'a,scalar) phrase" where
  "all_probe i j p k = (scan_while i j p ;;
    Predict (\<lambda>v. let b = (v i = None) in drain j i ;; k b))"

lemma all_probe_derives:
  assumes ij: "i \<noteq> j" and empty: "s j = []" and room: "length (s i) \<le> n"
    and cont: "derives n (k (list_all p (s i))) s out t"
  shows "derives n (all_probe i j p k) s out t"
proof -
  define u where "u = s(i := dropWhile p (s i), j := rev (takeWhile p (s i)))"
  have scan: "derives n (scan_while i j p) s [] u"
    using scan_while_derives[of i j s n p] ij empty room by (simp add: u_def)
  have len: "length (takeWhile p xs) + length (dropWhile p xs) = length xs" for xs
    by (induction xs) auto
  have room': "length (u j) + length (u i) \<le> n"
    using room ij len by (simp add: u_def)
  have restore: "derives n (drain j i) u [] s"
  proof -
    have eq: "u(j := [], i := rev (u j) @ u i) = s"
      using ij empty by (auto simp: u_def fun_eq_iff)
    show ?thesis using drain_derives[of j i u n] ij room' eq by simp
  qed
  have empty_iff: "(dropWhile p xs = []) = list_all p xs" for xs
    by (induction xs) auto
  have ui: "u i = dropWhile p (s i)" using ij by (simp add: u_def)
  have pe: "(peek u i = None) = (dropWhile p (s i) = [])"
    by (simp only: peek_def ui; cases "dropWhile p (s i)"; simp only: list.case list.distinct option.distinct HOL.refl)
  have test: "(peek u i = None) = list_all p (s i)"
    using pe empty_iff[of "s i"] by blast
  show ?thesis unfolding all_probe_def
    by (rule derives_seq0[OF scan], rule derives.inspect)
       (simp only: Let_def test; rule derives_seq0[OF restore cont])
qed

section \<open>Opening fence probe\<close>

definition two_scan_probe :: "'i \<Rightarrow> 'i \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow>
    (bool \<Rightarrow> ('i,'a,scalar) phrase) \<Rightarrow> ('i,'a,scalar) phrase" where
  "two_scan_probe i j p q k = (scan_while i j p ;; scan_while i j q ;;
    Predict (\<lambda>v. let ok = v i = None in drain j i ;; k ok))"

lemma two_scan_probe_derives:
  assumes ij: "i \<noteq> j" and empty: "s j = []" and room: "length (s i) \<le> n"
    and cont: "derives n (k (list_all q (dropWhile p (s i)))) s out t"
  shows "derives n (two_scan_probe i j p q k) s out t"
proof -
  define u where "u = s(i := dropWhile p (s i), j := rev (takeWhile p (s i)))"
  define v where "v = u(i := dropWhile q (u i), j := rev (takeWhile q (u i)) @ u j)"
  have lenp: "length (takeWhile p xs) + length (dropWhile p xs) = length xs" for xs
    by (induction xs) auto
  have lenq: "length (takeWhile q xs) + length (dropWhile q xs) = length xs" for xs
    by (induction xs) auto
  have scan1: "derives n (scan_while i j p) s [] u"
    using scan_while_derives[of i j s n p] ij empty room by (simp add: u_def)
  have bound1: "length (u i) + length (u j) \<le> n"
    using room ij lenp[of "s i"] by (simp add: u_def add.commute)
  have scan2: "derives n (scan_while i j q) u [] v"
    using scan_while_derives[of i j u n q] ij bound1 by (simp add: v_def)
  have bound2: "length (v j) + length (v i) \<le> n"
    using bound1 ij lenq[of "u i"] by (simp add: v_def add.assoc add.commute add.left_commute)
  have restore: "derives n (drain j i) v [] s"
  proof -
    have eq: "v(j := [], i := rev (v j) @ v i) = s"
      using ij empty by (auto simp: u_def v_def fun_eq_iff)
    show ?thesis using drain_derives[of j i v n] ij bound2 eq by simp
  qed
  have vi: "v i = dropWhile q (dropWhile p (s i))" using ij by (simp add: u_def v_def)
  have test: "(peek v i = None) = list_all q (dropWhile p (s i))"
  proof -
    have a: "(dropWhile q xs = []) = list_all q xs" for xs by (induction xs) auto
    have b: "(peek v i = None) = (dropWhile q (dropWhile p (s i)) = [])"
      by (simp only: peek_def vi; cases "dropWhile q (dropWhile p (s i))";
          simp only: list.case list.distinct option.distinct HOL.refl)
    show ?thesis using a b by blast
  qed
  show ?thesis unfolding two_scan_probe_def
    by (rule derives_seq0[OF scan1], rule derives_seq0[OF scan2], rule derives.inspect)
       (simp only: Let_def test; rule derives_seq0[OF restore cont])
qed

definition fence_candidate :: "scalar list \<Rightarrow> scalar option" where
  "fence_candidate xs = (case xs of a # b # c # _ \<Rightarrow>
     if b = a \<and> c = a \<and> (point a = 96 \<or> point a = 126) then Some a else None
     | _ \<Rightarrow> None)"

definition fence_result :: "scalar list \<Rightarrow> scalar option" where
  "fence_result xs = (case fence_candidate (take 3 xs) of None \<Rightarrow> None | Some ch \<Rightarrow>
    if point ch = 126 \<or> list_all (\<lambda>x. point x \<noteq> 96) (dropWhile (\<lambda>x. x = ch) xs)
    then Some ch else None)"

definition fence_probe :: "'i \<Rightarrow> 'i \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow>
    (scalar option \<Rightarrow> ('i,'a,scalar) phrase) \<Rightarrow> ('i,'a,scalar) phrase" where
  "fence_probe i j dec k = window i 3 (\<lambda>xs.
    case fence_candidate (map dec xs) of None \<Rightarrow> k None | Some ch \<Rightarrow>
      if point ch = 126 then k (Some ch)
      else two_scan_probe i j (\<lambda>x. dec x = ch) (\<lambda>x. point (dec x) \<noteq> 96)
             (\<lambda>ok. k (if ok then Some ch else None)))"

lemma fence_probe_derives:
  assumes ij: "i \<noteq> j" and empty: "s j = []" and room: "length (s i) \<le> n"
    and cont: "derives n (k (fence_result (map dec (s i)))) s out t"
  shows "derives n (fence_probe i j dec k) s out t"
proof -
  have mapdrop: "map dec (dropWhile (\<lambda>x. dec x = c) xs) =
      dropWhile (\<lambda>x. x = c) (map dec xs)" for c xs
    by (induction xs) auto
  have all: "list_all (\<lambda>x. point (dec x) \<noteq> 96) (dropWhile (\<lambda>x. dec x = c) xs) =
      list_all (\<lambda>x. point x \<noteq> 96) (dropWhile (\<lambda>x. x = c) (map dec xs))" for c xs
  proof -
    have eq: "list_all (\<lambda>x. point x \<noteq> 96) (map dec (dropWhile (\<lambda>x. dec x = c) xs)) =
        list_all (\<lambda>x. point (dec x) \<noteq> 96) (dropWhile (\<lambda>x. dec x = c) xs)"
      by (simp add: list_all_iff)
    show ?thesis using eq mapdrop[of c xs] by metis
  qed
  show ?thesis unfolding fence_probe_def
  proof (rule window_derives[where n=n])
    show "length (s i) \<le> n" by (rule room)
    show "derives n (case fence_candidate (map dec (take 3 (s i))) of None \<Rightarrow> k None
      | Some ch \<Rightarrow> if point ch = 126 then k (Some ch)
        else two_scan_probe i j (\<lambda>x. dec x = ch) (\<lambda>x. point (dec x) \<noteq> 96)
             (\<lambda>ok. k (if ok then Some ch else None))) s out t"
    proof (cases "fence_candidate (take 3 (map dec (s i)))")
      case None
      then show ?thesis using cont by (simp add: fence_result_def take_map)
    next
      case (Some ch)
      show ?thesis
      proof (cases "point ch = 126")
        case True
        then show ?thesis using cont Some by (simp add: fence_result_def take_map)
      next
        case False
        have run: "derives n ((\<lambda>ok. k (if ok then Some ch else None))
          (list_all (\<lambda>x. point (dec x) \<noteq> 96) (dropWhile (\<lambda>x. dec x = ch) (s i)))) s out t"
          using cont Some False by (simp add: fence_result_def all)
        have "derives n (two_scan_probe i j (\<lambda>x. dec x = ch) (\<lambda>x. point (dec x) \<noteq> 96)
            (\<lambda>ok. k (if ok then Some ch else None))) s out t"
          by (rule two_scan_probe_derives) (rule ij, rule empty, rule room, rule run)
        then show ?thesis using Some False by (simp add: take_map)
      qed
    qed
  qed
qed

end
