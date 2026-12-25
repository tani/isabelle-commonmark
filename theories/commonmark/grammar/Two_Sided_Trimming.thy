theory Two_Sided_Trimming
  imports Run_Length_Comparison
begin

section \<open>Destructive prefix removal\<close>

definition clear_stack :: "'i \<Rightarrow> ('i,'a,scalar) phrase" where
  "clear_stack i = Repeat (Consume i) (\<lambda>v. v i \<noteq> None) (Discard i)"

lemma clear_stack_derives:
  "derives n (clear_stack i) s [] (s(i := []))"
proof (induction "s i" arbitrary: s)
  case Nil
  then show ?case unfolding clear_stack_def
    by (simp add: derives.stop peek_def fun_upd_idem)
next
  case (Cons x xs)
  have head: "s i = x # xs" using Cons.hyps(2) by simp
  have body: "derives n (Discard i) s [] (s(i := xs))" using head by (rule derives.toss)
  have tail: "derives n (clear_stack i) (s(i := xs)) [] (s(i := []))"
    using Cons.hyps(1)[of "s(i := xs)"] by simp
  have guard: "(\<lambda>v. v i \<noteq> None) (peek s)" using head by (simp add: peek_def)
  show ?case unfolding clear_stack_def
    by (rule derives_more0[where g="\<lambda>v. v i \<noteq> None" and a="Discard i", OF guard body])
      (use tail head in \<open>simp_all add: clear_stack_def\<close>)
qed

section \<open>Two-ended trimming\<close>

definition trim_phrase :: "'i \<Rightarrow> 'i \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow> ('i,'a,scalar) phrase" where
  "trim_phrase i j p = (toss_while i p ;; drain i j ;;
    toss_while j p ;; drain j i)"

definition trim_word :: "('a \<Rightarrow> bool) \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "trim_word p xs = rev (dropWhile p (rev (dropWhile p xs)))"

lemma trim_phrase_runs:
  assumes ij: "i \<noteq> j" and empty: "s j = []" and cap: "length (s i) \<le> n"
  shows "derives n (trim_phrase i j p) s [] (s(i := trim_word p (s i)))"
proof -
  define a where "a = dropWhile p (s i)"
  define b where "b = dropWhile p (rev a)"
  have alen: "length a \<le> n" using cap unfolding a_def by (meson dual_order.trans length_dropWhile_le)
  have blen: "length b \<le> n" unfolding b_def by (rule order_trans[OF length_dropWhile_le]) (use alen in simp)
  have p1: "derives n (toss_while i p) s [] (s(i := a))"
    using toss_while_derives[of n i p s] by (simp only: a_def)
  have p2: "derives n (drain i j) (s(i := a)) [] (s(i := [], j := rev a))"
    using drain_derives[of i j "s(i := a)" n] ij empty alen by simp
  have p3: "derives n (toss_while j p) (s(i := [], j := rev a)) []
      (s(i := [], j := b))"
    using toss_while_derives[of n j p "s(i := [], j := rev a)"]
    unfolding b_def by simp
  have p4: "derives n (drain j i) (s(i := [], j := b)) [] (s(i := rev b))"
  proof -
    have eq: "(s(i := [], j := b))(j := [], i := rev b) = s(i := rev b)"
      using ij empty by (auto simp: fun_eq_iff)
    have d: "derives n (drain j i) (s(i := [], j := b)) []
      ((s(i := [], j := b))(j := [], i := rev b))"
      using drain_derives[of j i "s(i := [], j := b)" n] ij blen by simp
    show ?thesis using d eq by simp
  qed
  show ?thesis unfolding trim_phrase_def trim_word_def
    using derives_seq0[OF p1 derives_seq0[OF p2 derives_seq0[OF p3 p4]]]
    unfolding a_def b_def .
qed

section \<open>ATX closing-sequence removal\<close>

definition atx_phrase :: "'i \<Rightarrow> 'i \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow> ('i,'a,scalar) phrase" where
  "atx_phrase i j space hash = (drain i j ;; toss_while j space ;;
    (scan_while j i hash ;;
    Predict (\<lambda>v. if v i \<noteq> None \<and> (case v j of None \<Rightarrow> False | Some c \<Rightarrow> space c)
      then clear_stack i else drain i j)) ;;
    drain j i ;; trim_phrase i j space)"

definition atx_word :: "('a \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "atx_word space hash xs =
    (let t = dropWhile space (rev xs);
         hs = takeWhile hash t; u = dropWhile hash t;
         r = (if hs \<noteq> [] \<and> (case u of [] \<Rightarrow> False | c # _ \<Rightarrow> space c)
              then u else t)
     in trim_word space (rev r))"

definition atx_remove :: "'i \<Rightarrow> 'i \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow> ('i,'a,scalar) phrase" where
  "atx_remove i j space hash = (scan_while j i hash ;;
    Predict (\<lambda>v. if v i \<noteq> None \<and> (case v j of None \<Rightarrow> False | Some c \<Rightarrow> space c)
      then clear_stack i else drain i j))"

definition atx_remainder :: "('a \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "atx_remainder space hash xs =
    (if takeWhile hash xs \<noteq> [] \<and>
      (case dropWhile hash xs of [] \<Rightarrow> False | c # _ \<Rightarrow> space c)
     then dropWhile hash xs else xs)"

lemma atx_remove_derives:
  assumes ij: "i \<noteq> j" and empty: "s i = []" and cap: "length (s j) \<le> n"
  shows "derives n (atx_remove i j space hash) s []
    (s(j := atx_remainder space hash (s j)))"
proof -
  define h where "h = takeWhile hash (s j)"
  define u where "u = dropWhile hash (s j)"
  define t where "t = s(j := u, i := rev h)"
  define cond where "cond = (h \<noteq> [] \<and> (case u of [] \<Rightarrow> False | c # _ \<Rightarrow> space c))"
  have split: "h @ u = s j" unfolding h_def u_def by simp
  have bound: "length h + length u \<le> n" using cap split by (metis length_append)
  have scan: "derives n (scan_while j i hash) s [] t"
    using scan_while_derives[of j i s n hash] ij empty cap
    unfolding t_def h_def u_def by simp
  have finish: "derives n (Predict (\<lambda>v. if v i \<noteq> None \<and>
      (case v j of None \<Rightarrow> False | Some c \<Rightarrow> space c)
      then clear_stack i else drain i j)) t []
      (s(j := atx_remainder space hash (s j)))"
  proof -
    have test: "(peek t i \<noteq> None \<and> (case peek t j of None \<Rightarrow> False | Some c \<Rightarrow> space c)) = cond"
      using ij unfolding t_def cond_def by (cases "rev h"; cases u) (simp_all add: peek_def)
    have result: "atx_remainder space hash (s j) = (if cond then u else s j)"
      unfolding atx_remainder_def cond_def h_def u_def by simp
    have branch: "derives n (if cond then clear_stack i else drain i j) t []
        (s(j := atx_remainder space hash (s j)))"
    proof (cases cond)
      case True
      have eq: "t(i := []) = s(j := u)" using ij empty unfolding t_def by (auto simp: fun_eq_iff)
      show ?thesis using clear_stack_derives[of n i t] eq True result by simp
    next
      case False
      have eq: "t(i := [], j := rev (t i) @ t j) = s" using ij empty split
        unfolding t_def by (auto simp: fun_eq_iff)
      have run: "derives n (drain i j) t [] s"
        using drain_derives[of i j t n] ij bound eq unfolding t_def by simp
      show ?thesis using run False result by (simp add: fun_upd_idem)
    qed
    show ?thesis by (rule derives.inspect) (use branch test in simp)
  qed
  show ?thesis unfolding atx_remove_def using derives_seq0[OF scan finish] .
qed

lemma atx_remainder_length:
  "length (atx_remainder space hash xs) \<le> length xs"
  unfolding atx_remainder_def by (auto intro: length_dropWhile_le)

lemma atx_phrase_runs:
  assumes ij: "i \<noteq> j" and empty: "s j = []" and cap: "length (s i) \<le> n"
  shows "derives n (atx_phrase i j space hash) s [] (s(i := atx_word space hash (s i)))"
proof -
  define a where "a = dropWhile space (rev (s i))"
  define b where "b = atx_remainder space hash a"
  have alen: "length a \<le> n" unfolding a_def
    by (rule order_trans[OF length_dropWhile_le]) (use cap in simp)
  have blen: "length b \<le> n" unfolding b_def
    by (rule order_trans[OF atx_remainder_length alen])
  have p1: "derives n (drain i j) s [] (s(i := [], j := rev (s i)))"
    using drain_derives[of i j s n] ij empty cap by simp
  have p2: "derives n (toss_while j space) (s(i := [], j := rev (s i))) []
      (s(i := [], j := a))"
    using toss_while_derives[of n j space "s(i := [], j := rev (s i))"]
    unfolding a_def by simp
  have p3: "derives n (atx_remove i j space hash) (s(i := [], j := a)) []
      (s(i := [], j := b))"
    using atx_remove_derives[of i j "s(i := [], j := a)" n space hash] ij alen
    unfolding b_def by simp
  have p4: "derives n (drain j i) (s(i := [], j := b)) [] (s(i := rev b))"
  proof -
    have eq: "(s(i := [], j := b))(j := [], i := rev b) = s(i := rev b)"
      using ij empty by (auto simp: fun_eq_iff)
    have d: "derives n (drain j i) (s(i := [], j := b)) []
      ((s(i := [], j := b))(j := [], i := rev b))"
      using drain_derives[of j i "s(i := [], j := b)" n] ij blen by simp
    show ?thesis using d eq by simp
  qed
  have p5: "derives n (trim_phrase i j space) (s(i := rev b)) []
      (s(i := trim_word space (rev b)))"
    using trim_phrase_runs[of i j "s(i := rev b)" n space] ij empty blen by simp
  have body: "derives n (drain i j ;; toss_while j space ;; atx_remove i j space hash ;;
      drain j i ;; trim_phrase i j space) s [] (s(i := trim_word space (rev b)))"
    using derives_seq0[OF p1 derives_seq0[OF p2 derives_seq0[OF p3 derives_seq0[OF p4 p5]]]] .
  show ?thesis using body unfolding atx_phrase_def atx_remove_def atx_word_def
    atx_remainder_def a_def b_def Let_def by simp
qed

end
