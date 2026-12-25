theory Run_Length_Comparison
  imports Lookahead_Window
begin

section \<open>Comparing an unbounded run with a saved unary length\<close>

text \<open>The required length is the height of a track; the symbols themselves
  are immaterial and must be returned intact. Stop when either track ends
  or the test fails. The pair of exposed heads determines both the weak and
  strict comparison without storing a count in a control state.\<close>

definition match_head :: "('a \<Rightarrow> bool) \<Rightarrow> 'a option \<Rightarrow> bool" where
  "match_head p a = (case a of None \<Rightarrow> False | Some x \<Rightarrow> p x)"

definition tandem :: "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow> ('i,'a,scalar) phrase" where
  "tandem i j u v p = Repeat (Consume u) (\<lambda>a. match_head p (a i) \<and> a u \<noteq> None) (move1 i j ;; move1 u v)"

definition compare_run :: "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow>
    (bool \<Rightarrow> bool \<Rightarrow> ('i,'a,scalar) phrase) \<Rightarrow> ('i,'a,scalar) phrase" where
  "compare_run i j u v p k = (tandem i j u v p ;;
    Predict (\<lambda>a. drain j i ;; drain v u ;; k (a u = None) (\<not> match_head p (a i))))"

lemma exposed_test: "match_head p (peek s i) \<longleftrightarrow> 0 < length (takeWhile p (s i))"
  by (cases "s i") (auto simp: peek_def match_head_def)

lemma exposed_empty: "peek s i = None \<longleftrightarrow> s i = []"
  by (cases "s i") (auto simp: peek_def)

lemma tandem_derives:
  assumes dis: "distinct [i,j,u,v]" and cap: "length (s i) + length (s j) \<le> n"
    "length (s u) + length (s v) \<le> n"
  obtains t where "derives n (tandem i j u v p) s [] t"
    "t(j := [], i := rev (t j) @ t i, v := [], u := rev (t v) @ t u) =
     s(j := [], i := rev (s j) @ s i, v := [], u := rev (s v) @ s u)"
    "length (t i) + length (t j) \<le> n" "length (t u) + length (t v) \<le> n"
    "(peek t u = None) = (length (s u) \<le> length (takeWhile p (s i)))"
    "(\<not> match_head p (peek t i)) = (length (takeWhile p (s i)) \<le> length (s u))"
  using cap
proof (induction "s u" arbitrary: s thesis)
  case Nil
  have empty: "s u = []" by (rule Nil.hyps[symmetric])
  have stop: "derives n (tandem i j u v p) s [] s"
    unfolding tandem_def by (rule derives.stop) (simp add: exposed_empty empty)
  show ?case by (rule Nil.prems(1)[OF stop HOL.refl Nil.prems(2,3)])
    (simp_all add: exposed_empty exposed_test empty)
next
  case (Cons x xs)
  have top: "s u = x # xs" by (rule Cons.hyps(2)[symmetric])
  show thesis
  proof (cases "match_head p (peek s i)")
    case False
    have stop: "derives n (tandem i j u v p) s [] s"
      unfolding tandem_def by (rule derives.stop) (simp add: False)
    have zero: "length (takeWhile p (s i)) = 0" using False by (simp add: exposed_test)
    show thesis by (rule Cons.prems(1)[OF stop HOL.refl Cons.prems(2,3)])
      (simp_all add: False zero exposed_empty top)
  next
    case True
    obtain y ys where h: "s i = y # ys" "p y" using True
      by (cases "s i") (auto simp: match_head_def peek_def)
    let ?r = "s(i := ys, j := y # s j)"
    let ?w = "?r(u := xs, v := x # s v)"
    have a: "derives n (move1 i j) s [] ?r" by (rule move1_derives[where x=y])
      (use dis h Cons.prems(2) in auto)+
    have ru: "?r u = x # xs" and rv: "?r v = s v" using dis top by auto
    have b: "derives n (move1 u v) ?r [] ?w" using move1_derives[where src=u and dst=v and s="?r" and x=x and xs=xs and n=n]
      dis ru rv top Cons.prems(3) by (simp only: rv; auto)
    have wi: "?w i = ys" and wj: "?w j = y # s j" and wu: "?w u = xs" and wv: "?w v = x # s v"
      using dis by simp_all
    have room: "length (?w i) + length (?w j) \<le> n" "length (?w u) + length (?w v) \<le> n"
      using Cons.prems(2,3) by (simp_all only: wi wj wu wv h top length_Cons add_Suc_right)
    obtain t where run: "derives n (tandem i j u v p) ?w [] t"
      and eq: "t(j := [], i := rev (t j) @ t i, v := [], u := rev (t v) @ t u) =
        ?w(j := [], i := rev (?w j) @ ?w i, v := [], u := rev (?w v) @ ?w u)"
      and size: "length (t i) + length (t j) \<le> n" "length (t u) + length (t v) \<le> n"
      and le: "(peek t u = None) = (length (?w u) \<le> length (takeWhile p (?w i)))"
      and ge: "(\<not> match_head p (peek t i)) = (length (takeWhile p (?w i)) \<le> length (?w u))"
      by (rule Cons.hyps(1)[OF wu[symmetric] _ room])
    have uv: "u \<noteq> v" using dis by auto
    have step: "derives n (tandem i j u v p) s [] t" unfolding tandem_def
      by (rule derives_more0[OF _ derives_seq0[OF a b] run[unfolded tandem_def]])
         (simp_all add: True exposed_empty top uv)
    show thesis
      apply (rule Cons.prems(1)[OF step _ size])
        apply (simp only: eq wi wj wu wv)
        apply (use dis h top in \<open>auto simp: fun_eq_iff\<close>)[1]
       using le[unfolded wi wu] apply (simp add: top h)
      using ge[unfolded wi wu] by (simp add: top h)
  qed
qed

lemma compare_run_derives:
  assumes dis: "distinct [i,j,u,v]" and empty: "s j = []" "s v = []"
    and cap: "length (s i) \<le> n" "length (s u) \<le> n"
    and call: "derives n (k (length (s u) \<le> length (takeWhile p (s i)))
                         (length (takeWhile p (s i)) \<le> length (s u))) s out z"
  shows "derives n (compare_run i j u v p k) s out z"
proof -
  have space: "length (s i) + length (s j) \<le> n" "length (s u) + length (s v) \<le> n"
    using empty cap by simp_all
  obtain t where run: "derives n (tandem i j u v p) s [] t"
    and eq: "t(j := [], i := rev (t j) @ t i, v := [], u := rev (t v) @ t u) =
      s(j := [], i := rev (s j) @ s i, v := [], u := rev (s v) @ s u)"
    and size: "length (t i) + length (t j) \<le> n" "length (t u) + length (t v) \<le> n"
    and le: "(peek t u = None) = (length (s u) \<le> length (takeWhile p (s i)))"
    and ge: "(\<not> match_head p (peek t i)) = (length (takeWhile p (s i)) \<le> length (s u))"
    by (rule tandem_derives[where p=p, OF dis space])
  let ?r = "t(j := [], i := rev (t j) @ t i)"
  have a: "derives n (drain j i) t [] ?r" by (rule drain_derives) (use dis size in \<open>auto simp: add.commute\<close>)+
  have ru: "?r u = t u" and rv: "?r v = t v" using dis by auto
  have orig: "s(j := [], i := rev (s j) @ s i, v := [], u := rev (s v) @ s u) = s"
    using empty dis by (auto simp: fun_eq_iff)
  have restored: "?r(v := [], u := rev (?r v) @ ?r u) = s" by (simp only: rv ru eq orig)
  have b: "derives n (drain v u) ?r [] s"
  proof -
    have vu: "v \<noteq> u" using dis by auto
    have room: "length (?r v) + length (?r u) \<le> n" using size by (simp only: rv ru add.commute)
    show ?thesis by (rule drain_derives[where src=v and dst=u and s="?r", OF vu room, unfolded restored])
  qed
  show ?thesis unfolding compare_run_def by (rule derives_seq0[OF run], rule derives.inspect)
    (simp only: le ge derives_seq0[OF a derives_seq0[OF b call]])
qed
section \<open>Discarding a maximal run\<close>

definition toss_while :: "'i \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow> ('i,'a,scalar) phrase" where
  "toss_while i p = Repeat (Consume i) (\<lambda>v. match_head p (v i)) (Discard i)"

lemma toss_while_derives:
  "derives n (toss_while i p) s [] (s(i := dropWhile p (s i)))"
proof (induction "s i" arbitrary: s)
  case Nil
  have stop: "derives n (toss_while i p) s [] s"
    unfolding toss_while_def by (rule derives.stop) (use Nil.hyps in \<open>simp add: peek_def match_head_def\<close>)
  moreover have "s(i := dropWhile p (s i)) = s"
    using Nil.hyps by (auto simp: fun_eq_iff)
  ultimately show ?case by simp
next
  case (Cons x xs)
  have sx: "s i = x # xs" using Cons.hyps(2) by simp
  show ?case
  proof (cases "p x")
    case False
    have stop: "derives n (toss_while i p) s [] s"
      unfolding toss_while_def by (rule derives.stop) (use sx False in \<open>simp add: peek_def match_head_def\<close>)
    moreover have "s(i := dropWhile p (s i)) = s"
      using sx False by (auto simp: fun_eq_iff)
    ultimately show ?thesis by simp
  next
    case True
    have step: "derives n (Discard i) s [] (s(i := xs))"
      by (rule scalar_toss[where a=x]) (rule sx)
    have tail: "derives n (toss_while i p) (s(i := xs)) []
      (s(i := dropWhile p xs))"
      using Cons.hyps(1)[of "s(i := xs)"] by simp
    show ?thesis unfolding toss_while_def
      using derives_more0[OF _ step tail[unfolded toss_while_def]] sx True
      by (simp add: peek_def match_head_def)
  qed
qed

end
