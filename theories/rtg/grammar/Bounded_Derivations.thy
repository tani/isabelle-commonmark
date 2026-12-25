theory Bounded_Derivations
  imports Phrase_Semantics
begin

section \<open>Composition under a bound on attribute height\<close>

text \<open>The judgement below is a proof calculus for the unbounded
  semantics. Its parameter bounds all pushes, not the size of an output
  or the total number of rule applications. The equivalence with the peak
  judgement lets each production be verified using its own invariant.\<close>

inductive derives :: "nat \<Rightarrow> ('i,'a,'out) phrase \<Rightarrow> ('i,'a) store \<Rightarrow> 'out list \<Rightarrow> ('i,'a) store \<Rightarrow> bool"
  for n where
  skip: "derives n Silent s [] s"
| put: "length (s i) < n \<Longrightarrow> derives n (Store i a) s [] (s(i := a # s i))"
| toss: "s i = a # xs \<Longrightarrow> derives n (Discard i) s [] (s(i := xs))"
| send: "derives n (Yield c) s [c] s"
| seq: "derives n a s u t \<Longrightarrow> derives n b t v w \<Longrightarrow> derives n (a ;; b) s (u @ v) w"
| inspect: "derives n (f (peek s)) s u t \<Longrightarrow> derives n (Predict f) s u t"
| stop: "\<not> g (peek s) \<Longrightarrow> derives n (Repeat R g a) s [] s"
| more: "g (peek s) \<Longrightarrow> derives n a s u t \<Longrightarrow> derives n (Repeat R g a) t v w \<Longrightarrow>
      (g (peek t) \<Longrightarrow> decreases R s t) \<Longrightarrow> derives n (Repeat R g a) s (u @ v) w"

lemma derives_preserves_fits:
  assumes "derives n p s out t" "fits n s"
  shows "fits n t"
  using assms
proof (induction rule: derives.induct)
  case (put s i a)
  show ?case by (rule fits_push[OF put.prems put.hyps])
next
  case (toss s i a xs)
  show ?case by (rule fits_pop[OF toss.prems toss.hyps])
qed auto

lemma raise_capacity:
  "derives m a s ys t \<Longrightarrow> m \<le> n \<Longrightarrow> derives n a s ys t"
  by (induction rule: derives.induct) (auto intro: derives.intros)

lemma derives_seq0:
  "derives n a s [] t \<Longrightarrow> derives n b t ys w \<Longrightarrow> derives n (a ;; b) s ys w"
  using derives.seq[where u="[]"] by simp

lemma derives_seq_end:
  "derives n a s ys t \<Longrightarrow> derives n b t [] w \<Longrightarrow> derives n (a ;; b) s ys w"
  using derives.seq[where v="[]"] by simp

lemma derives_more0:
  "g (peek s) \<Longrightarrow> derives n a s [] t \<Longrightarrow> derives n (Repeat R g a) t ys w \<Longrightarrow>
    (g (peek t) \<Longrightarrow> decreases R s t) \<Longrightarrow> derives n (Repeat R g a) s ys w"
  by (rule derives.more[where u="[]", unfolded append_Nil])

lemma peek_update [simp]:
  "peek (s(i := xs)) i = (case xs of [] \<Rightarrow> None | x # _ \<Rightarrow> Some x)"
  by (simp add: peek_def)

lemma peek_other: "i \<noteq> j \<Longrightarrow> peek (s(i := xs)) j = peek s j"
  by (simp add: peek_def)

fun say :: "'out list \<Rightarrow> ('i,'a,'out) phrase" where
  "say [] = Silent"
| "say (c # cs) = (Yield c ;; say cs)"

lemma derives_say: "derives n (say ys) s ys s"
proof (induction ys)
  case Nil show ?case by (simp add: derives.skip)
next
  case (Cons c ys)
  show ?case using derives.seq[OF derives.send[where c=c] Cons.IH] by simp
qed

definition accounts :: "('i,'a,'out) translation \<Rightarrow> ('i,'a,'out) phrase \<Rightarrow> bool" where
  "accounts A p \<longleftrightarrow> (\<forall>n s ys t. derives n p s ys t \<longleftrightarrow> (\<exists>k\<le>n. A s ys t k))"

lemma repeat_intro:
  assumes body: "accounts A p" and deriv: "iterate_rule R g A s ys t k" and height: "k \<le> n"
  shows "derives n (Repeat R g p) s ys t"
  using deriv height
proof (induction rule: iterate_rule.induct)
  case exit
  show ?case by (rule derives.stop) (rule exit.hyps)
next
  case (step s u t k v w l)
  have first: "derives n p s u t" using step.hyps(2) step.prems body unfolding accounts_def by (metis max.bounded_iff)
  show ?case by (rule derives.more[OF _ first]) (use step in auto)
qed

lemma repeat_elim:
  assumes body: "accounts A p" and exec: "derives n (Repeat R g p) s ys t"
  shows "\<exists>k\<le>n. iterate_rule R g A s ys t k"
  using exec
proof (induction "Repeat R g p" s ys t rule: derives.induct)
  case stop
  then show ?case by (auto intro: iterate_rule.exit)
next
  case (more s u t v w)
  obtain k where k: "k \<le> n" "A s u t k" using body more.hyps(2) unfolding accounts_def by blast
  obtain l where l: "l \<le> n" "iterate_rule R g A t v w l" using more by blast
  show ?case by (intro exI[of _ "max k l"] conjI)
    (use k l in simp, rule iterate_rule.step[OF _ k(2) l(2)], use more in auto)
qed

inductive_simps derives_simple:
  "derives n Silent s ys t" "derives n (Store i a) s ys t" "derives n (Discard i) s ys t" "derives n (Yield c) s ys t"
  "derives n (p ;; q) s ys t" "derives n (Predict f) s ys t"

lemma accounts_iff:
  "accounts A p \<Longrightarrow> derives n p s y t \<longleftrightarrow> (\<exists>k\<le>n. A s y t k)"
  unfolding accounts_def by blast

lemma peak_accounted:
  fixes p :: "('i,'a,'out) phrase"
  shows "accounts (derive p) p"
proof (induction p)
  case (Discard i)
  show ?case unfolding accounts_def
  proof (intro allI)
    fix n and ys :: "'out list" and s t :: "('i,'a) store"
    show "derives n (Discard i) s ys t \<longleftrightarrow> (\<exists>k\<le>n. derive (Discard i) s ys t k)"
      by (cases "s i") (auto simp: derives_simple)
  qed
next
  case (Follow p q)
  show ?case unfolding accounts_def
    apply (simp only: derive.simps derives_simple accounts_iff[OF Follow.IH(1)] accounts_iff[OF Follow.IH(2)])
    apply (intro allI iffI; elim exE conjE; hypsubst)
    subgoal for n s ys t u r v k l
      by (intro exI[of _ "max k l"] conjI) (simp, blast)
    subgoal by (simp only: max.bounded_iff) blast
    done
next
  case (Predict f)
  show ?case unfolding accounts_def by (simp add: derives_simple accounts_iff[OF Predict.IH[OF rangeI]])
next
  case (Repeat R g p)
  show ?case unfolding accounts_def derive.simps
    by (blast intro: repeat_intro[OF Repeat.IH] dest: repeat_elim[OF Repeat.IH])
qed (auto simp: accounts_def derives_simple)

theorem derives_iff: "derives n p s ys t \<longleftrightarrow> (\<exists>k\<le>n. derive p s ys t k)"
  by (rule accounts_iff[OF peak_accounted])

lemma derive_fits:
  assumes "derive p s y t b" "fits B s" "b \<le> B"
  shows "fits B t"
proof -
  have "derives B p s y t" using assms(1,3) by (auto simp: derives_iff)
  from derives_preserves_fits[OF this assms(2)] show ?thesis .
qed

end
