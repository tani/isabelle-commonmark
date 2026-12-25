theory Stage_Compiler imports Selector_Diagonalization begin

text \<open>We extend an arbitrary base evaluator with one family of ordinary
search programs. The parameters are a matrix index and a finite mask.
Programs guess which labels never arrive. They wait only for the other
labels below the requested period. The evaluator unfolds recursively only
at strictly earlier stages, including when the program predicts itself.\<close>

type_synonym family3 = "nat \<Rightarrow> matrix"
definition signal where "signal R U = single (injury R (predict_by U))"
definition ready_at where
 "ready_at W e p b = (\<forall>i<p. W i \<longrightarrow> (\<exists>n<b. e n = Some i))"

definition stage_compile where
 "stage_compile W e d s =
   (if \<exists>b\<le>s. ready_at W e (cyc d) b \<and> max (pre d) b + cyc d \<le> s
    then Some (compile W e d) else None)"

lemma signal_local:
 assumes eq: "\<And>j d t. t<s \<Longrightarrow> U j d t = V j d t" and k: "k<s"
 shows "signal R U k = signal R V k"
proof -
  have a: "injury R (predict_by U) i t = injury R (predict_by V) i t" if "t<s" for i t
  proof -
    have b: "predict_by U n i t = predict_by V n i t" for n
      unfolding predict_by_def using eq that by (metis le_less_trans)
    show ?thesis by (simp add: injury_def b split: prod.splits)
  qed
  have h: "(signal R U k = Some i) = (signal R V k = Some i)" for i
  proof -
    have b: "injury R (predict_by U) i t = injury R (predict_by V) i t"
      if "k=tick i 0 u" "t\<le>u" for u t
      using a tick_bounds(3)[OF that(1)] that(2) k by (meson le_less_trans)
    show ?thesis unfolding signal_def single_iff
    proof (rule ex_cong1)
      fix u
      show "(k=tick i 0 u \<and> injury R (predict_by U) i u \<and> (\<forall>t<u. \<not>injury R (predict_by U) i t))
         = (k=tick i 0 u \<and> injury R (predict_by V) i u \<and> (\<forall>t<u. \<not>injury R (predict_by V) i t))"
        by (cases "k=tick i 0 u") (use b[where u=u] in \<open>meson less_imp_le order_refl\<close>, simp)
    qed
  qed
  then show ?thesis by (cases "signal R U k"; cases "signal R V k"; metis option.distinct(1))
qed

lemma wait_spec:
  assumes a: "ready_at W e p b"
  shows "ready_at W e p (wait_all W e p)" "wait_all W e p \<le> b"
proof -
  have eq: "wait_all W e p = (LEAST t. ready_at W e p t)" unfolding wait_all_def ready_at_def by simp
  show "ready_at W e p (wait_all W e p)" unfolding eq by (rule LeastI[where k=b], rule a)
  show "wait_all W e p \<le> b" unfolding eq by (rule Least_le, rule a)
qed

lemma compile_local:
 assumes eq: "\<And>n. n<s \<Longrightarrow> e n=f n"
 shows "stage_compile W e d s = stage_compile W f d s"
proof -
  let ?p = "cyc d"
  have r: "ready_at W e ?p b = ready_at W f ?p b" if "b\<le>s" for b
    unfolding ready_at_def using eq that by (metis less_le_trans)
  show ?thesis
  proof (cases "\<exists>b\<le>s. ready_at W e ?p b \<and> max (pre d) b + ?p \<le> s")
    case False then show ?thesis using r unfolding stage_compile_def by (auto; blast)
  next
    case True
    obtain b where b: "b\<le>s" "ready_at W e ?p b" "max (pre d) b + ?p \<le> s" using True by blast
    let ?m = "wait_all W e ?p"
    let ?n = "wait_all W f ?p"
    note e = wait_spec[OF b(2)]
    note f = wait_spec[OF b(2)[unfolded r[OF b(1)]]]
    have same: "?m=?n"
    proof (rule antisym)
      have "ready_at W e ?p ?n" using r[OF order_trans[OF f(2) b(1)]] f by simp
      then show "?m\<le>?n" by (rule wait_spec(2))
      have "ready_at W f ?p ?m" using r[OF order_trans[OF e(2) b(1)]] e by simp
      then show "?n\<le>?m" by (rule wait_spec(2))
    qed
    have lim: "max (pre d) ?n + ?p \<le> s" using b(3) f(2) by arith
    have masks: "{n. n<max (pre d) ?n + ?p \<and> reads d (shifted e n)}
         = {n. n<max (pre d) ?n + ?p \<and> reads d (shifted f n)}"
    proof (rule set_eqI)
      fix n
      show "(n \<in> {n. n<max (pre d) ?n + ?p \<and> reads d (shifted e n)}) =
          (n \<in> {n. n<max (pre d) ?n + ?p \<and> reads d (shifted f n)})"
        by (cases "n<s"; simp only: mem_Collect_eq offset_def; use lim eq[of n] in \<open>auto; arith\<close>)
    qed
    have comp: "compile W e d = compile W f d"
      unfolding compile_def same encode_def masks by simp
    show ?thesis using comp r True unfolding stage_compile_def by (auto; blast)
  qed
qed
end
