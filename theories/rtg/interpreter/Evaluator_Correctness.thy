theory Evaluator_Correctness
  imports Phrase_Evaluation RTG.Bounded_Derivations
begin

section \<open>Soundness of the evaluator\<close>

lemma evaluate_loop_sound:
  assumes body: "\<And>s u t k. f s = Some (u, t, k) \<Longrightarrow> A s u t k \<and> k \<le> B"
    and run: "evaluate_loop R g f n s = Some (y, t, b)"
  shows "iterate_rule R g A s y t b \<and> b \<le> B"
  using run
proof (induction n arbitrary: s y t b)
  case 0
  then show ?case by (auto split: if_splits intro: iterate_rule.exit)
next
  case (Suc n)
  show ?case
  proof (cases "g (peek s)")
    case False
    with Suc.prems show ?thesis by (auto intro: iterate_rule.exit)
  next
    case True
    show ?thesis
    proof (cases "f s")
      case None
      with Suc.prems True show ?thesis by simp
    next
      case (Some r)
      then obtain u t1 k where f: "f s = Some (u, t1, k)" by (cases r) auto
      from body[OF f] have first: "A s u t1 k" and k: "k \<le> B" by simp_all
      from Suc.prems True f obtain v w l where
          dec: "\<not> (g (peek t1) \<and> \<not> decreases R s t1)"
        and rec: "evaluate_loop R g f n t1 = Some (v, w, l)"
        and out: "y = u @ v" "t = w" "b = max k l"
        by (auto split: if_splits option.splits prod.splits)
      from Suc.IH[OF rec] have rest: "iterate_rule R g A t1 v w l" and l: "l \<le> B" by simp_all
      have "iterate_rule R g A s (u @ v) w (max k l)"
        by (rule iterate_rule.step[OF True first rest]) (use dec in blast)
      then show ?thesis using out k l by simp
    qed
  qed
qed

lemma evaluate_bounded:
  "evaluate B p s = Some (y, t, b) \<Longrightarrow> derive p s y t b \<and> b \<le> B"
proof (induction p arbitrary: s y t b)
  case Silent
  then show ?case by simp
next
  case (Store i a)
  then show ?case by (auto split: if_splits)
next
  case (Discard i)
  then show ?case by (cases "s i") auto
next
  case (Yield c)
  then show ?case by simp
next
  case (Follow p q)
  from Follow.prems obtain u r k v l where
      p1: "evaluate B p s = Some (u, r, k)" and q1: "evaluate B q r = Some (v, t, l)"
    and out: "y = u @ v" "b = max k l"
    by (auto split: option.splits prod.splits)
  from Follow.IH(1)[OF p1] Follow.IH(2)[OF q1]
  have d1: "derive p s u r k" "k \<le> B" and d2: "derive q r v t l" "l \<le> B" by simp_all
  have "derive (p ;; q) s y t b" unfolding derive.simps using d1 d2 out by blast
  moreover have "b \<le> B" using d1 d2 out by simp
  ultimately show ?case by blast
next
  case (Predict f)
  then show ?case using Predict.IH[OF rangeI] by simp
next
  case (Repeat R g p)
  from Repeat.prems have run: "evaluate_loop R g (evaluate B p) (2 * B + 1) s = Some (y, t, b)"
    by (simp only: evaluate.simps)
  have "iterate_rule R g (derive p) s y t b \<and> b \<le> B"
    by (rule evaluate_loop_sound[OF _ run]) (use Repeat.IH in blast)
  then show ?case by simp
qed

theorem evaluate_sound:
  assumes "evaluate B p s = Some (y,t,b)"
  shows "derive p s y t b" and "b \<le> B"
  using evaluate_bounded[OF assms] by blast+

section \<open>Completeness of the evaluator\<close>

text \<open>A bounded loop measure. With every stack within the cap, the measure
  of a store is at most \<open>2*B\<close> and every accepted continuation strictly
  decreases it. A loop therefore needs at most \<open>2*B+1\<close> body executions.\<close>

lemma evaluate_loop_complete:
  assumes body: "\<And>s u t k. A s u t k \<Longrightarrow> fits B s \<Longrightarrow> k \<le> B \<Longrightarrow> f s = Some (u, t, k)"
    and keep: "\<And>s u t k. A s u t k \<Longrightarrow> fits B s \<Longrightarrow> k \<le> B \<Longrightarrow> fits B t"
    and run: "iterate_rule R g A s y t b"
  shows "fits B s \<Longrightarrow> b \<le> B \<Longrightarrow> (g (peek s) \<Longrightarrow> rank_value B R s < n) \<Longrightarrow>
    evaluate_loop R g f n s = Some (y, t, b)"
  using run
proof (induction arbitrary: n rule: iterate_rule.induct)
  case (exit s)
  then show ?case by (cases n) simp_all
next
  case (step s u t k v w l)
  from step.prems(3) step.hyps(1) have lt: "rank_value B R s < n" by blast
  then obtain m where n: "n = Suc m" by (cases n) auto
  from step.prems(2) have k: "k \<le> B" and l: "l \<le> B" by simp_all
  have f: "f s = Some (u, t, k)" by (rule body[OF step.hyps(2) step.prems(1) k])
  have fit: "fits B t" by (rule keep[OF step.hyps(2) step.prems(1) k])
  have dec: "\<not> (g (peek t) \<and> \<not> decreases R s t)" using step.hyps(4) by blast
  have rec: "evaluate_loop R g f m t = Some (v, w, l)"
  proof (rule step.IH[OF fit l])
    assume gt: "g (peek t)"
    from step.hyps(4) gt have "decreases R s t" by blast
    from rank_value_drop[OF fit this] lt n
    show "rank_value B R t < m" by simp
  qed
  show ?case using step.hyps(1) f dec rec by (simp add: n)
qed

theorem evaluate_complete:
  "derive p s y t b \<Longrightarrow> fits B s \<Longrightarrow> b \<le> B \<Longrightarrow> evaluate B p s = Some (y, t, b)"
proof (induction p arbitrary: s y t b)
  case Silent
  then show ?case by simp
next
  case (Store i a)
  then show ?case by (simp add: fun_upd_def)
next
  case (Discard i)
  then show ?case by (cases "s i") (auto simp: fun_upd_def)
next
  case (Yield c)
  then show ?case by simp
next
  case (Follow p q)
  from Follow.prems(1) obtain u v r k l where
      p1: "derive p s u r k" and q1: "derive q r v t l" and out: "y = u @ v" "b = max k l"
    by auto
  from Follow.prems(3) out have k: "k \<le> B" and l: "l \<le> B" by simp_all
  have fit: "fits B r" by (rule derive_fits[OF p1 Follow.prems(2) k])
  show ?case
    by (simp add: Follow.IH(1)[OF p1 Follow.prems(2) k] Follow.IH(2)[OF q1 fit l] out)
next
  case (Predict f)
  then show ?case using Predict.IH[OF rangeI] by simp
next
  case (Repeat R g p)
  from Repeat.prems(1) have run: "iterate_rule R g (derive p) s y t b" by simp
  have rm: "g (peek s) \<Longrightarrow> rank_value B R s < 2 * B + 1"
    using rank_value_bound[OF Repeat.prems(2), of R] by simp
  show ?case
    unfolding evaluate.simps
    by (rule evaluate_loop_complete[where A = "derive p", OF Repeat.IH derive_fits run
        Repeat.prems(2,3) rm])
qed

end
