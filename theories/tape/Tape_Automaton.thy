theory Tape_Automaton
  imports Tape_Bank
begin

section \<open>Transactional recognition of a nonempty prefix\<close>

text \<open>An accepting edge consumes the current symbol. Running out of input
  in a nonfinal state, or taking a rejecting edge, rewinds the input. A
  nonempty buffer is therefore the success bit. The register holds at most
  one symbol; the program inspects no position below the exposed heads.\<close>

datatype 'q edge = FailEdge | LastEdge | NextEdge 'q

fun recognize :: "('q \<Rightarrow> 'a \<Rightarrow> 'q edge) \<Rightarrow> 'q \<Rightarrow> 'a list \<Rightarrow> ('a list \<times> 'a list) option" where
  "recognize step q [] = None"
| "recognize step q (x # xs) = (case step q x of FailEdge \<Rightarrow> None
    | LastEdge \<Rightarrow> Some ([x],xs)
    | NextEdge r \<Rightarrow> map_option (\<lambda>(p,z). (x # p,z)) (recognize step r xs))"

lemma recognize_prefix:
  "recognize step q xs = Some (p,z) \<Longrightarrow> xs = p @ z \<and> p \<noteq> []"
  by (induction xs arbitrary: q p) (auto split: edge.splits option.splits prod.splits)

definition transition :: "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> ('q \<Rightarrow> 'a) \<Rightarrow> ('a \<Rightarrow> 'q) \<Rightarrow> ('q \<Rightarrow> 'a \<Rightarrow> 'q edge) \<Rightarrow>
    ('i,'a) script" where
  "transition i j u enc dec step = Inspect (\<lambda>v. Toss u ;;
    (case (v u, v i) of (Some a, Some x) \<Rightarrow>
      (case step (dec a) x of FailEdge \<Rightarrow> drain j i | LastEdge \<Rightarrow> move1 i j
       | NextEdge r \<Rightarrow> move1 i j ;; Put u (enc r))
     | _ \<Rightarrow> drain j i))"

definition automaton :: "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> ('q \<Rightarrow> 'a) \<Rightarrow> ('a \<Rightarrow> 'q) \<Rightarrow> ('q \<Rightarrow> 'a \<Rightarrow> 'q edge) \<Rightarrow> 'q \<Rightarrow>
    ('i,'a) script" where
  "automaton i j u enc dec step q =
    (Put u (enc q) ;; Loop (Consume i) (\<lambda>v. v u \<noteq> None) (transition i j u enc dec step))"

fun lexical_end :: "'i \<Rightarrow> 'i \<Rightarrow> ('i,'a) store \<Rightarrow> ('a list \<times> 'a list) option \<Rightarrow> ('i,'a) store" where
  "lexical_end i j s None = s(j := [], i := rev (s j) @ s i)"
| "lexical_end i j s (Some (p,z)) = s(i := z, j := rev p @ s j)"

lemma runs_push_then:
  assumes "runs n (Put i x ;; p) s out t"
  shows "runs n p (s(i := x # s i)) out t"
proof -
  obtain u a b where "runs n (Put i x) s a u" and tail: "runs n p u b t" "out = a @ b"
    using assms by (cases rule: runs.cases) auto
  from \<open>runs n (Put i x) s a u\<close> have "a = [] \<and> u = s(i := x # s i)"
    by (cases rule: runs.cases) auto
  with tail show ?thesis by simp
qed

lemma automaton_runs:
  assumes dis: "distinct [i,j,u]" and inv: "\<And>q. dec (enc q) = q" and pos: "0 < n"
    and reg: "s u = []" and cap: "length (s i) + length (s j) \<le> n"
  shows "runs n (automaton i j u enc dec step q) s []
    (lexical_end i j s (recognize step q (s i)))"
  using reg cap
proof (induction "s i" arbitrary: q s)
  case Nil
  have src: "s i = []" by (rule Nil.hyps[symmetric])
  let ?r = "s(u := [enc q])"
  let ?t = "s(j := [], i := rev (s j) @ s i)"
  have push: "runs n (Put u (enc q)) s [] ?r" using runs.put[of s u n "enc q"] Nil.prems pos by simp
  have pop: "runs n (Toss u) ?r [] s"
  proof -
    have eq: "?r(u := []) = s" using Nil.prems(1) by (auto simp: fun_eq_iff)
    show ?thesis by (rule runs.toss[where s="?r" and i=u and a="enc q" and xs="[]", unfolded eq]) simp
  qed
  have rewind: "runs n (drain j i) s [] ?t" by (rule drain_runs) (use dis Nil.prems in \<open>auto simp: add.commute\<close>)+
  have one: "runs n (transition i j u enc dec step) ?r [] ?t"
    unfolding transition_def by (rule runs.inspect, rule runs_seq0[OF pop])
      (use dis src rewind in \<open>simp add: peek_def\<close>)
  show ?case unfolding automaton_def
    apply (rule runs_seq0[OF push])
    apply (rule runs_more0[OF _ one])
      apply (simp add: peek_def)
     apply (simp only: src recognize.simps lexical_end.simps)
     apply (rule runs.stop)
     apply (use dis Nil.prems in \<open>auto simp: peek_def\<close>)[1]
    using dis Nil.prems by (auto simp: peek_def)
next
  case (Cons x xs)
  have src: "s i = x # xs" by (rule Cons.hyps(2)[symmetric])
  let ?r = "s(u := [enc q])"
  let ?t = "s(i := xs, j := x # s j)"
  let ?body = "transition i j u enc dec step"
  let ?loop = "Loop (Consume i) (\<lambda>v. v u \<noteq> None) ?body"
  have push: "runs n (Put u (enc q)) s [] ?r" using runs.put[of s u n "enc q"] Cons.prems pos by simp
  have pop: "runs n (Toss u) ?r [] s"
  proof -
    have eq: "?r(u := []) = s" using Cons.prems(1) by (auto simp: fun_eq_iff)
    show ?thesis by (rule runs.toss[where s="?r" and i=u and a="enc q" and xs="[]", unfolded eq]) simp
  qed
  have a: "runs n (move1 i j) s [] ?t" by (rule move1_runs[where s=s and src=i, OF _ src]) (use dis Cons.prems src in auto)+
  have pu: "peek ?r u = Some (enc q)" by simp
  have pi: "peek ?r i = Some x" using dis by (simp add: src peek_def)
  have guard: "peek ?r u \<noteq> None" by (simp add: pu)
  show ?case
  proof (cases "step q x")
    case FailEdge
    let ?b = "s(j := [], i := rev (s j) @ s i)"
    have rewind: "runs n (drain j i) s [] ?b" by (rule drain_runs) (use dis Cons.prems in \<open>auto simp: add.commute\<close>)+
    have one: "runs n ?body ?r [] ?b" unfolding transition_def
      by (rule runs.inspect, rule runs_seq0[OF pop]) (simp only: pu pi inv prod.case option.case FailEdge edge.case rewind)
    have stop: "runs n ?loop ?b [] ?b" by (rule runs.stop) (use dis Cons.prems in \<open>auto simp: peek_def\<close>)
    have eq: "lexical_end i j s (recognize step q (s i)) = ?b" by (simp add: src FailEdge)
    have dec: "(\<lambda>v. v u \<noteq> None) (peek ?b) \<Longrightarrow> decreases (Consume i) ?r ?b"
      using dis Cons.prems by (auto simp: peek_def)
    show ?thesis unfolding automaton_def eq by (rule runs_seq0[OF push], rule runs_more0[OF _ one stop dec], rule guard)
  next
    case LastEdge
    have one: "runs n ?body ?r [] ?t" unfolding transition_def
      by (rule runs.inspect, rule runs_seq0[OF pop]) (simp only: pu pi inv prod.case option.case LastEdge edge.case a)
    have stop: "runs n ?loop ?t [] ?t" by (rule runs.stop) (use dis Cons.prems in \<open>auto simp: peek_def\<close>)
    have eq: "lexical_end i j s (recognize step q (s i)) = ?t" by (simp add: src LastEdge)
    have dec: "(\<lambda>v. v u \<noteq> None) (peek ?t) \<Longrightarrow> decreases (Consume i) ?r ?t"
      using dis Cons.prems by (auto simp: peek_def)
    show ?thesis unfolding automaton_def eq by (rule runs_seq0[OF push], rule runs_more0[OF _ one stop dec], rule guard)
  next
    case (NextEdge r)
    have ti: "?t i = xs" and tu: "?t u = []" using dis Cons.prems by auto
    have room: "length (?t i) + length (?t j) \<le> n" using Cons.prems(2) dis by (simp add: src)
    have set: "runs n (Put u (enc r)) ?t [] (?t(u := [enc r]))" using runs.put[of "?t" u n "enc r"] pos tu by simp
    have one: "runs n ?body ?r [] (?t(u := [enc r]))" unfolding transition_def
      by (rule runs.inspect, rule runs_seq0[OF pop])
        (simp only: pu pi inv prod.case option.case NextEdge edge.case runs_seq0[OF a set])
    have eq: "lexical_end i j ?t (recognize step r (?t i)) = lexical_end i j s (recognize step q (s i))"
      by (simp only: src ti recognize.simps NextEdge edge.case;
          cases "recognize step r xs"; use dis in \<open>auto simp: fun_eq_iff src split: prod.splits\<close>)
    have more: "runs n (automaton i j u enc dec step r) ?t [] (lexical_end i j s (recognize step q (s i)))"
      by (rule Cons.hyps(1)[where q=r and s="?t", OF ti[symmetric] tu room, unfolded eq])
    then have tail: "runs n ?loop (?t(u := [enc r])) [] (lexical_end i j s (recognize step q (s i)))"
      using runs_push_then[OF more[unfolded automaton_def]] by (simp only: tu)
    have dec: "(\<lambda>v. v u \<noteq> None) (peek (?t(u := [enc r]))) \<Longrightarrow> decreases (Consume i) ?r (?t(u := [enc r]))"
      using dis src by simp
    show ?thesis unfolding automaton_def by (rule runs_seq0[OF push], rule runs_more0[OF _ one tail dec], rule guard)
  qed
qed

lemma recognize_encoded:
  assumes "\<And>c. dec (enc c) = c"
  shows "recognize (\<lambda>q a. step q (dec a)) q (map enc xs) =
    map_option (\<lambda>(p,z). (map enc p, map enc z)) (recognize step q xs)"
proof (induction xs arbitrary: q)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  show ?case
  proof (cases "step q x")
    case (NextEdge r)
    show ?thesis by (cases "recognize step r xs") (simp_all add: assms NextEdge Cons.IH split: prod.splits)
  qed (simp_all add: assms)
qed

lemma automaton_encoded:
  assumes dis: "distinct [i,j,u]" and inv: "\<And>q. get (put q) = q" and pos: "0 < n"
    and reg: "s u = []" "s j = []" and cap: "length xs \<le> n"
    and raw: "s i = map enc xs" and dec: "\<And>c. dec (enc c) = c"
  shows "runs n (automaton i j u put get (\<lambda>q a. step q (dec a)) q) s []
    (case recognize step q xs of None \<Rightarrow> s | Some (p,z) \<Rightarrow> s(i := map enc z, j := rev (map enc p)))"
proof -
  have space: "length (s i) + length (s j) \<le> n" using raw reg cap by simp
  have eq: "s(j := [], i := rev (s j) @ s i) = s" using reg dis by (auto simp: fun_eq_iff)
  have run: "runs n (automaton i j u put get (\<lambda>q a. step q (dec a)) q) s []
    (lexical_end i j s (map_option (\<lambda>(p,z). (map enc p, map enc z)) (recognize step q xs)))"
    using automaton_runs[where step="\<lambda>q a. step q (dec a)" and q=q and s=s and enc=put and dec=get,
         OF dis inv pos reg(1) space] by (simp only: raw recognize_encoded[where dec=dec and enc=enc, OF dec])
  show ?thesis using run by (cases "recognize step q xs"; simp only: option.map option.case prod.case
      lexical_end.simps eq split: prod.splits; simp add: reg)
qed
section \<open>Remainder view of a successful scan\<close>

definition leftover :: "('q \<Rightarrow> 'a \<Rightarrow> 'q edge) \<Rightarrow> 'q \<Rightarrow> 'a list \<Rightarrow> 'a list option" where
  "leftover step q xs = map_option snd (recognize step q xs)"

lemma leftover_Nil [simp]: "leftover step q [] = None" by (simp add: leftover_def)

lemma leftover_Cons:
  "leftover step q (x # xs) = (case step q x of FailEdge \<Rightarrow> None | LastEdge \<Rightarrow> Some xs
     | NextEdge r \<Rightarrow> leftover step r xs)"
proof (cases "step q x")
  case (NextEdge r)
  show ?thesis by (cases "recognize step r xs") (simp_all add: leftover_def NextEdge split: prod.splits)
qed (simp_all add: leftover_def)

lemma recognized_slice:
  "recognize step q xs = map_option (\<lambda>r. (take (length xs - length r) xs,r)) (leftover step q xs)"
proof (cases "recognize step q xs")
  case None then show ?thesis by (simp add: leftover_def)
next
  case (Some y)
  obtain p r where y: "y = (p,r)" by (cases y)
  have eq: "xs = p @ r" using recognize_prefix[OF Some[unfolded y]] by simp
  show ?thesis unfolding leftover_def by (simp only: Some y option.map snd_conv; simp add: eq)
qed

lemma leftover_suffix:
  "leftover step q xs = Some r \<Longrightarrow> xs = take (length xs - length r) xs @ r \<and> length r < length xs"
  unfolding leftover_def by (cases "recognize step q xs"; auto split: prod.splits dest: recognize_prefix)

end
