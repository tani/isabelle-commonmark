theory Clock_Loading imports Stack_Table_Encoding begin

section \<open>Filling clock lanes without changing input order\<close>
text \<open>We use the control lane as a temporary stack. Putting its state
  marker on the stack is postponed until the input has been restored.\<close>

fun tick_all :: "'k list \<Rightarrow> ('q,'i,'a,'k,'o) command_phrase" where
 "tick_all [] = Silent"
| "tick_all (x#xs) = (Store (Inr x) (Inl undefined) ;; tick_all xs)"

definition inc where
  "inc C xs k x = (if x \<in> set xs then C x + (k::nat) else C x)"

lemma tick_depth: "phrase_nesting (tick_all xs)=0"
  by (induction xs) simp_all

lemma attach_clock: "(attach W C)(Inr a := replicate n (Inl undefined)) = attach W (C(a:=n))"
  by (rule ext, case_tac x, simp_all add: attach_def)

lemma ticking:
  "distinct xs \<Longrightarrow> (\<And>x. x\<in>set xs \<Longrightarrow> C x < B) \<Longrightarrow>
   derives B (tick_all xs) (attach W C) ([]::'o list) (attach W (inc C xs 1))"
proof (induction xs arbitrary: C)
  case Nil show ?case by (simp add: inc_def derives.skip)
next
  case (Cons a xs)
  let ?C = "C(a:=Suc (C a))"
  have rd: "attach W C (Inr a) = replicate (C a) (Inl undefined)" by (simp add: attach_def)
  have lt: "C a<B" by (rule Cons.prems(2)) simp
  have push: "derives B (Store (Inr a) (Inl undefined)) (attach W C) []
      ((attach W C)(Inr a:=replicate (Suc (C a)) (Inl undefined)))"
    using derives.put[where s="attach W C" and i="Inr a" and a="Inl undefined" and n=B] lt by (simp add: rd)
  have rest: "derives B (tick_all xs) (attach W ?C) ([]::'o list) (attach W (inc ?C xs 1))"
    by (rule Cons.IH, use Cons.prems(1) in simp, insert Cons.prems, fastforce)
  have eq: "inc ?C xs 1 = inc C (a#xs) 1" using Cons.prems(1) by (auto simp: inc_def fun_eq_iff)
  show ?case using derives_seq0[OF push[unfolded attach_clock] rest] by (simp only: tick_all.simps eq)
qed

definition sweep_marks :: "'k list \<Rightarrow> 'i option \<Rightarrow> 'i option \<Rightarrow> ('q,'i,'a,'k,'o) command_phrase" where
 "sweep_marks A a b = Repeat (Consume (Inl a)) (\<lambda>v. v (Inl a) \<noteq> None)
   (Predict (\<lambda>v. Discard (Inl a) ;; Store (Inl b) (the (v (Inl a))) ;; tick_all A))"

lemma sweep_depth: "phrase_nesting (sweep_marks A a b)=1"
  by (simp add: sweep_marks_def tick_depth)

definition pair where
  "pair a b xs ys x = (if x=a then xs else if x=b then ys else [])"

lemma sweep_correct:
  assumes ab: "a\<noteq>b" and names: "distinct A"
    and space: "length xs + length ys \<le> B"
    and count: "\<And>x. x\<in>set A \<Longrightarrow> C x + length xs \<le> B"
  shows "derives B (sweep_marks A a b) (attach (pair a b xs ys) C) ([]::'o list)
     (attach (pair a b [] (rev xs @ ys)) (inc C A (length xs)))"
  using space count
proof (induction xs arbitrary: ys C)
  case Nil
  have eq: "inc C A 0 = C" by (auto simp: inc_def fun_eq_iff)
  show ?case by (simp add: eq sweep_marks_def derives.stop peek_def attach_def pair_def)
next
  case (Cons x xs)
  let ?S = "attach (pair a b (x#xs) ys) C"
  let ?T = "attach (pair a b xs ys) C"
  let ?U = "attach (pair a b xs (x#ys)) C"
  let ?V = "attach (pair a b xs (x#ys)) (inc C A 1)"
  have hd: "?S (Inl a)=x#xs" "?T (Inl b)=ys" "?V (Inl a)=xs"
    using ab by (simp_all add: attach_def pair_def)
  have upd: "?S(Inl a:=xs)=?T" "?T(Inl b:=x#ys)=?U"
    by (rule ext, case_tac xa, auto simp: attach_def pair_def ab)+
  have pop: "derives B (Discard (Inl a)) ?S [] (?S(Inl a:=xs))" by (rule derives.toss[where a=x]) (rule hd(1))
  have lt: "length ys < B" using Cons.prems(1) by (simp; arith)
  have push: "derives B (Store (Inl b) x) ?T [] (?T(Inl b:=x#ys))"
    using derives.put[where s="?T" and i="Inl b" and a=x and n=B] lt by (simp add: hd)
  have tick: "derives B (tick_all A) ?U [] ?V"
    by (rule ticking[OF names]) (use Cons.prems(2) in fastforce)
  have act: "derives B (Predict (\<lambda>v. Discard (Inl a) ;; Store (Inl b) (the (v (Inl a))) ;; tick_all A)) ?S [] ?V"
    by (rule derives.inspect, simp only: peek_def hd list.case option.sel,
        rule derives_seq0[OF pop[unfolded upd] derives_seq0[OF push[unfolded upd] tick]])
  have rest: "derives B (sweep_marks A a b) ?V ([]::'o list)
      (attach (pair a b [] (rev xs @ (x#ys))) (inc (inc C A 1) A (length xs)))"
    by (rule Cons.IH) (use Cons.prems in \<open>auto simp: inc_def\<close>)
  have eq: "inc (inc C A 1) A (length xs) = inc C A (length (x#xs))"
    by (auto simp: inc_def fun_eq_iff)
  show ?case
    using derives_more0[OF _ act rest[unfolded sweep_marks_def]]
    by (simp add: sweep_marks_def hd hd(3)[simplified] peek_def eq[simplified])
qed

definition load_clocks where
  "load_clocks A i q = (tick_all A ;; sweep_marks A (Some i) None ;;
       sweep_marks [] None (Some i) ;; Store (Inl None) (Inr q))"

lemma load_depth: "phrase_nesting (load_clocks A i q) = 1"
  by (simp add: load_clocks_def tick_depth sweep_depth)

definition raw where "raw i xs j = (if i=j then xs else [])"

lemma load_run:
  fixes xs :: "'a list" and q :: "'q" and A :: "'k list"
  assumes "distinct A" "length xs < B"
  shows "derives B (load_clocks A i q)
    (raw (Inl (Some i)) (map Inl xs)) []
    (attach (repr q (raw i xs)) (inc (\<lambda>_. 0) A (length xs+1)))"
proof -
  let ?x = "map Inl xs :: ('a + 'q) list"
  let ?a = "Some i"
  let ?C = "\<lambda>_::'k. 0"
  let ?D = "inc ?C A 1"
  let ?E = "inc ?D A (length ?x)"
  let ?W = "pair ?a None ?x []"
  have eq: "raw (Inl ?a) ?x = attach ?W ?C" 
    by (rule ext, case_tac x, auto simp: attach_def pair_def raw_def)
  have first: "derives B (tick_all A) (attach ?W ?C) [] (attach ?W ?D)"
    by (rule ticking[OF assms(1)]) (use assms in auto)
  have out: "derives B (sweep_marks A ?a None) (attach ?W ?D) []
       (attach (pair ?a None [] (rev ?x @ [])) ?E)"
    by (rule sweep_correct) (use assms in \<open>auto simp: inc_def\<close>)
  have swap: "pair ?a None [] (rev ?x @ []) = pair None ?a (rev ?x) []"
    "pair None ?a [] (rev (rev ?x) @ []) = ?W"
    by (auto simp: fun_eq_iff pair_def)
  have ret: "derives B (sweep_marks [] None ?a)
      (attach (pair None ?a (rev ?x) []) ?E) []
      (attach (pair None ?a [] (rev (rev ?x) @ [])) (inc ?E [] (length (rev ?x))))"
    by (rule sweep_correct) (use assms in auto)
  have stay: "inc ?E [] (length (rev ?x)) = ?E" by (auto simp: inc_def)
  have rd: "attach ?W ?E (Inl None) = []" by (simp add: attach_def pair_def)
  have pos: "0<B" using assms(2) by arith
  have push: "derives B (Store (Inl None) (Inr q)) (attach ?W ?E) []
       ((attach ?W ?E)(Inl None:=[Inr q]))"
    using derives.put[where s="attach ?W ?E" and i="Inl None" and a="Inr q" and n=B] assms by (simp add: rd[simplified] pos)
  have last: "(attach ?W ?E)(Inl None:=[Inr q]) = attach (repr q (raw i xs)) (inc ?C A (length xs+1))"
    by (rule ext, case_tac x, auto simp: attach_def pair_def inc_def raw_def repr_def split: option.splits if_splits)
  show ?thesis unfolding load_clocks_def eq
    by (rule derives_seq0[OF first derives_seq0[OF out[unfolded swap(1)]
         derives_seq0[OF ret[unfolded swap(2) stay] push[unfolded last]]]])
qed

end
