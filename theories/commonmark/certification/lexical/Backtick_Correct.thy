theory Backtick_Correct
  imports CommonMark_Grammar.Backtick CommonMark_Attributes.Inline_Attributes
begin

section \<open>Backtick search agreement\<close>

definition backtick_final :: "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> scalar \<Rightarrow> ('i,scalar) store \<Rightarrow> ('i,scalar) store" where
  "backtick_final i u b f flag s =
    (case cvi_close_run (length (s u)) (s b) (s i) of
      None \<Rightarrow> s(i := [], b := rev (s i) @ s b)
    | Some (body, rest) \<Rightarrow> s(i := rest, b := rev body, f := [flag]))"

lemma tick_prefix_replicate:
  "takeWhile (\<lambda>x. x = c) xs = replicate (length (takeWhile (\<lambda>x. x = c) xs)) c"
  by (induction xs) auto

lemma tick_prefix_reverse:
  "rev (takeWhile (\<lambda>x. x = c) xs) = takeWhile (\<lambda>x. x = c) xs"
  using tick_prefix_replicate[of c xs] by (metis rev_replicate)

lemma backtick_agreement:
  assumes dis: "distinct [i,j,u,v,b,f]"
    and si: "s i = xs" and sb: "s b = acc" and su: "length (s u) = m"
    and empty: "s j = []" "s v = []" "s f = []"
    and cap: "length (s i) + length (s b) \<le> n" "length (s u) \<le> n" "s u \<noteq> []"
  shows "derives n (backtick_search i j u v b f (\<lambda>x. x = cvi_tick) flag) s []
    (backtick_final i u b f flag s)"
  using si sb su empty cap
proof (induction m acc xs arbitrary: s rule: cvi_close_run.induct)
  case (1 m acc)
  have stop: "derives n (backtick_search i j u v b f (\<lambda>x. x = cvi_tick) flag) s [] s"
    by (rule backtick_search_stop) (use "1.prems" in simp)
  moreover have "backtick_final i u b f flag s = s"
    using dis "1.prems" by (auto simp: backtick_final_def fun_eq_iff)
  ultimately show ?case by simp
next
  case (2 m acc c r)
  show ?case
  proof (cases "c = cvi_tick")
    case True
    let ?p = "\<lambda>x. x = cvi_tick"
    let ?a = "takeWhile ?p (c # r)"
    let ?w = "dropWhile ?p (c # r)"
    show ?thesis
    proof (cases "length ?a = m")
      case True
      have run0: "derives n (backtick_search i j u v b f ?p flag) s []
        (s(i := dropWhile ?p (s i), f := [flag]))"
        by (rule backtick_search_match[OF dis, where x=c and xs=r])
          (use "2.prems" True \<open>c = cvi_tick\<close> in auto)
      have run: "derives n (backtick_search i j u v b f ?p flag) s []
        (s(i := ?w, f := [flag]))" using run0 "2.prems" by simp
      have final: "backtick_final i u b f flag s = s(i := ?w, f := [flag])"
        using dis "2.prems" True \<open>c = cvi_tick\<close>
        by (auto simp: backtick_final_def Let_def fun_eq_iff)
      show ?thesis using run final by (simp only:)
    next
      case False
      define t where "t = s(i := ?w, b := rev ?a @ s b)"
      have parts: "c # r = ?a @ ?w" by simp
      have ar: "rev ?a = replicate (length ?a) cvi_tick"
        using tick_prefix_reverse[of cvi_tick "c # r"] tick_prefix_replicate[of cvi_tick "c # r"] by metis
      have ib: "i \<noteq> b" "b \<noteq> i" using dis by auto
      have ta: "t i = ?w" "t b = replicate (length ?a) cvi_tick @ acc"
        using "2.prems"(2) ar by (simp_all only: t_def fun_upd_apply ib if_False if_True HOL.refl)
      have size: "length ?a + length ?w = length (c # r)"
        using parts by (metis length_append)
      have tb: "length (t b) = length ?a + length (s b)"
        using ta(2) "2.prems"(2) by simp
      have rest: "length (t i) + length (t b) \<le> n"
        using "2.prems"(1,7) size ta(1) tb by arith
      have tail: "derives n (backtick_search i j u v b f ?p flag) t []
        (backtick_final i u b f flag t)"
        by (rule "2.IH"(1)[OF \<open>c = cvi_tick\<close> HOL.refl HOL.refl False])
          (use dis "2.prems" ta rest in \<open>auto simp: t_def\<close>)
      have tu: "t u = s u" using dis by (auto simp: t_def)
      have ceq: "cvi_close_run (length (s u)) (s b) (s i) =
          cvi_close_run (length (t u)) (t b) (t i)"
        using cvi_close_run.simps(2)[of m acc c r] "2.prems"(1-3)
          \<open>c = cvi_tick\<close> False ta tu
        by (simp only: Let_def if_True if_False HOL.refl)
      have final: "backtick_final i u b f flag t = backtick_final i u b f flag s"
      proof (cases "cvi_close_run (length (t u)) (t b) (t i)")
        case None
        have reversed: "rev ?w @ rev ?a = rev (s i)"
          using parts "2.prems"(1) by (metis rev_append)
        have stores: "t(i := [], b := rev (t i) @ t b) =
            s(i := [], b := rev (s i) @ s b)"
          using dis reversed by (auto simp: t_def fun_eq_iff append_assoc[symmetric]
            simp del: takeWhile.simps dropWhile.simps rev.simps)
        show ?thesis by (simp only: backtick_final_def ceq None option.case stores)
      next
        case (Some pair)
        obtain body rest where pair: "pair = (body,rest)" by (cases pair) auto
        have stores: "t(i := rest, b := rev body, f := [flag]) =
            s(i := rest, b := rev body, f := [flag])"
          using dis by (auto simp: t_def fun_eq_iff)
        show ?thesis by (simp only: backtick_final_def ceq Some pair option.case prod.case stores)
      qed
      show ?thesis
        by (rule backtick_search_mismatch[OF dis])
          (use "2.prems" False \<open>c = cvi_tick\<close> tail final in \<open>auto simp: t_def\<close>)
    qed
  next
    case False
    define t where "t = s(i := r, b := c # s b)"
    have tail: "derives n (backtick_search i j u v b f (\<lambda>x. x = cvi_tick) flag) t []
      (backtick_final i u b f flag t)"
      by (rule "2.IH"(2)[OF False]) (use dis "2.prems" in \<open>auto simp: t_def\<close>)
    have final: "backtick_final i u b f flag t = backtick_final i u b f flag s"
      using dis "2.prems" False
      by (auto simp: backtick_final_def t_def fun_eq_iff split: option.splits prod.splits)
    show ?thesis
      by (rule backtick_search_plain) (use dis "2.prems" False tail final in \<open>auto simp: t_def\<close>)
  qed
qed

theorem backtick_search_agreement:
  assumes "distinct [i,j,u,v,b,f]"
    "s j = []" "s v = []" "s f = []"
    "length (s i) + length (s b) \<le> n" "length (s u) \<le> n" "s u \<noteq> []"
  shows "derives n (backtick_search i j u v b f (\<lambda>x. x = cvi_tick) flag) s []
    (case cvi_close_run (length (s u)) (s b) (s i) of
      None \<Rightarrow> s(i := [], b := rev (s i) @ s b)
    | Some (body, rest) \<Rightarrow> s(i := rest, b := rev body, f := [flag]))"
  unfolding backtick_final_def[symmetric]
  by (rule backtick_agreement[where xs="s i" and acc="s b" and m="length (s u)"])
    (use assms in auto)

corollary backtick_search_success:
  assumes "distinct [i,j,u,v,b,f]"
    "s j = []" "s v = []" "s f = []"
    "length (s i) + length (s b) \<le> n" "length (s u) \<le> n" "s u \<noteq> []"
    "cvi_close_run (length (s u)) (s b) (s i) = Some (body, rest)"
  shows "derives n (backtick_search i j u v b f (\<lambda>x. x = cvi_tick) flag) s []
    (s(i := rest, b := rev body, f := [flag]))"
  using backtick_search_agreement[OF assms(1-7), of flag] assms(8)
  by simp

corollary backtick_search_failure:
  assumes "distinct [i,j,u,v,b,f]"
    "s j = []" "s v = []" "s f = []"
    "length (s i) + length (s b) \<le> n" "length (s u) \<le> n" "s u \<noteq> []"
    "cvi_close_run (length (s u)) (s b) (s i) = None"
  shows "derives n (backtick_search i j u v b f (\<lambda>x. x = cvi_tick) flag) s []
    (s(i := [], b := rev (s i) @ s b))"
  using backtick_search_agreement[OF assms(1-7), of flag] assms(8)
  by simp

end
