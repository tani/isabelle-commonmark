theory Nested_Clocks imports RTG.Grammar_Resources begin
section \<open>Restoring clocks in the actual grammar syntax\<close>
text \<open>A pair of fresh lanes is allocated at every nesting level. The body
  is an arbitrary phrase. We relate its execution to a trajectory indexed by
  time. The output prefix at each time is recorded separately, so the proof
  covers variable-rate output as well as a step after halting with no output.\<close>

definition pass :: "'a \<Rightarrow> 'k \<Rightarrow> 'k \<Rightarrow> ('i+'k,'a,'o) phrase \<Rightarrow> ('i+'k,'a,'o) phrase" where
  "pass m a b p = Repeat (Consume (Inr a)) (\<lambda>v. v (Inr a) \<noteq> None)
     (Discard (Inr a) ;; Store (Inr b) m ;; p)"

fun nest :: "'a \<Rightarrow> ('k \<times> 'k) list \<Rightarrow> ('i+'k,'a,'o) phrase \<Rightarrow> ('i+'k,'a,'o) phrase" where
  "nest m [] p = p"
| "nest m ((a,b)#l) p = (pass m a b (nest m l p) ;; pass m b a Silent)"

fun copies where
  "copies 0 p = Silent"
| "copies (Suc n) p = (p ;; copies n p)"

lemma nest_depth: "phrase_nesting (nest m l p) = length l + phrase_nesting p"
  by (induction m l p rule: nest.induct) (simp_all add: pass_def)

lemma copies_depth:
  "phrase_nesting p = 0 \<Longrightarrow> phrase_nesting (copies c p) = 0"
  by (induction c) simp_all

fun fresh_pairs where
  "fresh_pairs [] = True"
| "fresh_pairs ((a,b)#l) = (a \<noteq> b \<and> (\<forall>(x,y)\<in>set l. x\<noteq>a \<and> x\<noteq>b \<and> y\<noteq>a \<and> y\<noteq>b) \<and> fresh_pairs l)"

definition ready where
  "ready N C l \<longleftrightarrow> (\<forall>(a,b)\<in>set l. C a = (N::nat) \<and> C b = 0)"

locale clock_trace =
  fixes W :: "nat \<Rightarrow> ('i,'a) store"
    and Y :: "nat \<Rightarrow> 'o list"
    and m :: 'a
    and B M :: nat
begin

definition augment :: "nat \<Rightarrow> ('k \<Rightarrow> nat) \<Rightarrow> ('i+'k,'a) store" where
  "augment t C = case_sum (W t) (\<lambda>i. replicate (C i) m)"

lemma aug[simp]: "augment t C (Inr a) = replicate (C a) m"
  by (simp add: augment_def)

lemma update[simp]: "(augment t C)(Inr a := replicate n m) = augment t (C(a := n))"
  by (rule ext, case_tac x, simp_all add: augment_def)

lemma one_move:
  assumes "C a = Suc n" "C b = j" "a\<noteq>b" "j<B" and that: "derives B p (augment t (C(a:=n,b:=Suc j))) ys T"
  shows "derives B (Discard (Inr a) ;; Store (Inr b) m ;; p)
       (augment t C) ys T"
proof -
  have pop: "derives B (Discard (Inr a)) (augment t C) [] (augment t (C(a:=n)))"
    using derives.toss[where i="Inr a" and s="augment t C" and a=m and xs="replicate n m" and n=B] assms by simp
  have push: "derives B (Store (Inr b) m) (augment t (C(a:=n))) [] (augment t (C(a:=n,b:=Suc j)))"
  proof -
    have "derives B (Store (Inr b) m) (augment t (C(a:=n))) []
      ((augment t (C(a:=n)))(Inr b:=replicate (Suc j) m))"
      using derives.put[where i="Inr b" and s="augment t (C(a:=n))" and a=m and n=B] assms by simp
    then show ?thesis by (simp only: update)
  qed
  show ?thesis by (rule derives_seq0[OF pop derives_seq0[OF push that]])
qed


definition performs where
  "performs p t k C D \<longleftrightarrow> (\<exists>w. derives B p (augment t C) w (augment (t+k) D) \<and> Y (t+k) = Y t @ w)"

lemma performs_seq:
  "performs p t u C D \<Longrightarrow> performs q (t+u) v D E \<Longrightarrow> performs (p ;; q) t (u+v) C E"
  unfolding performs_def by (auto simp: add.assoc intro: derives.seq)

lemma performs_skip: "performs Silent t 0 C C"
  by (auto simp: performs_def intro: derives.skip)

lemma pass_correct:
  assumes diff: "a\<noteq>b"
    and body: "\<And>u D. u+d \<le> M \<Longrightarrow> (\<And>x. x\<noteq>a \<Longrightarrow> x\<noteq>b \<Longrightarrow> D x = C x) \<Longrightarrow> performs p u d D D"
    and init: "C a = n" "C b = j" "n+j \<le> B" "t+n*d \<le> M"
  shows "performs (pass m a b p) t (n*d) C (C(a:=0,b:=n+j))"
  using init body
proof (induction n arbitrary: j t C)
  case 0
  have eq: "C(a:=0,b:=0+j) = C" using 0 diff by (auto simp: fun_eq_iff)
  show ?case unfolding eq using 0 by (auto simp: performs_def pass_def peek_def intro: derives.stop)
next
  case (Suc n)
  let ?D = "C(a:=n,b:=Suc j)"
  have time: "t+d+n*d \<le> M" using Suc.prems(4) by (simp add: algebra_simps)
  obtain u where tu: "derives B p (augment t ?D) u (augment (t+d) ?D)" "Y (t+d) = Y t @ u"
    using Suc.prems(5)[of t ?D] time unfolding performs_def by auto
  have body: "derives B (Discard (Inr a) ;; Store (Inr b) m ;; p) (augment t C) u (augment (t+d) ?D)"
    by (rule one_move[OF Suc.prems(1,2) diff _ tu(1)]) (use Suc.prems(3) in arith)
  have rec: "performs (pass m a b p) (t+d) (n*d) ?D (?D(a:=0,b:=n+Suc j))"
    by (rule Suc.IH[OF _ _ _ time]) (use Suc.prems(3) diff in auto, rule Suc.prems(5), auto)
  have eq: "?D(a:=0,b:=n+Suc j) = C(a:=0,b:=Suc n+j)" by (auto simp: fun_eq_iff)
  have tt: "t + Suc n * d = t+d+n*d" by (simp add: algebra_simps)
  obtain v where tv: "derives B (pass m a b p) (augment (t+d) ?D) v (augment (t+d+n*d) (C(a:=0,b:=Suc n+j)))"
    "Y (t+d+n*d) = Y (t+d) @ v" using rec unfolding performs_def eq by blast
  show ?case unfolding performs_def tt
    by (rule exI[of _ "u @ v"], intro conjI,
        unfold pass_def, rule derives.more[OF _ body tv(1)[unfolded pass_def]])
      (simp_all add: diff Suc.prems(1) peek_def tu(2) tv(2))
qed


lemma copied:
  assumes step: "\<And>t C. t<M \<Longrightarrow> performs p t 1 C C"
  shows "t+c \<le> M \<Longrightarrow> performs (copies c p) t c C C"
proof (induction c arbitrary: t)
  case 0 then show ?case by (simp add: performs_skip)
next
  case (Suc c)
  have run: "performs (p ;; copies c p) t (1+c) C C"
    by (rule performs_seq[OF step Suc.IH]) (use Suc.prems in auto)
  then show ?case by simp
qed

lemma nested:
  assumes body: "\<And>t C. t+d \<le> M \<Longrightarrow> performs p t d C C"
    and room: "N \<le> B"
    and pre: "fresh_pairs l" "ready N C l" "t+N^length l*d \<le> M"
  shows "performs (nest m l p) t (N^length l*d) C C"
  using pre
proof (induction l arbitrary: t C)
  case Nil then show ?case by (simp add: body)
next
  case (Cons pair l)
  obtain a b where pair: "pair=(a,b)" by (cases pair)
  let ?u = "N^length l*d"
  let ?D = "C(a:=0,b:=N)"
  have diff: "a\<noteq>b" and cf: "C a=N" "C b=0" and fr: "fresh_pairs l"
    and time: "t+N*?u \<le> M"
    using Cons.prems by (auto simp: pair ready_def mult.assoc)
  have advance: "performs (pass m a b (nest m l p)) t (N*?u) C (C(a:=0,b:=N+0))"
  proof (rule pass_correct[OF diff _ cf _ time])
    fix u D assume u: "u+?u\<le>M" and h: "\<And>x. x\<noteq>a \<Longrightarrow> x\<noteq>b \<Longrightarrow> D x=C x"
    have "ready N D l" using Cons.prems(1,2) by (fastforce simp: pair ready_def split: prod.splits dest: h)
    then show "performs (nest m l p) u ?u D D" by (rule Cons.IH[OF fr _ u])
  qed (use room in simp)
  have rewind: "performs (pass m b a Silent) (t+N*?u) (N*0) ?D (?D(b:=0,a:=N+0))"
    by (rule pass_correct[where j=0]) (use room time diff in \<open>auto intro: performs_skip\<close>)
  have eq: "?D(b:=0,a:=N+0) = C" using cf diff by (auto simp: fun_eq_iff)
  have first: "performs (pass m a b (nest m l p)) t (N*?u) C ?D" using advance by simp
  show ?case using performs_seq[OF first rewind] by (simp add: pair eq[simplified] mult.assoc)
qed


theorem nested_clock:
  assumes step: "\<And>t D. t<M \<Longrightarrow> performs p t 1 D D"
    and depth: "phrase_nesting p=0"
    and initial_data: "N \<le> B" "fresh_pairs l" "ready N C l" "M = N ^ length l * c" "Y 0=[]"
  shows "phrase_nesting (nest m l (copies c p)) = length l"
    "derives B (nest m l (copies c p)) (augment 0 C) (Y M) (augment M C)"
proof -
  show "phrase_nesting (nest m l (copies c p)) = length l" by (simp add: nest_depth copies_depth[OF depth])
  have init: "0+N ^ length l * c \<le> M" by (simp add: initial_data)
  have run: "performs (nest m l (copies c p)) 0 (N ^ length l * c) C C"
    by (rule nested[OF _ initial_data(1,2,3) init]) (rule copied[OF step])
  then show "derives B (nest m l (copies c p)) (augment 0 C) (Y M) (augment M C)"
    by (auto simp: performs_def initial_data)
qed

end
end
