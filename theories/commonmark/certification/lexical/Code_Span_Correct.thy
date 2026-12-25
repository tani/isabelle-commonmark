theory Code_Span_Correct
  imports CommonMark_Grammar.Code_Span Backtick_Correct Code_Trim_Correct
begin

section \<open>Code span machine against the lexer\<close>

lemma span_tick_eq: "span_tick = cvi_tick"
  by (simp add: span_tick_def cvi_tick_def)

lemma cvi_close_run_size:
  "cvi_close_run m acc xs = Some (body, rest) \<Longrightarrow>
    length body + length rest \<le> length acc + length xs"
proof (induction m acc xs rule: cvi_close_run.induct)
  case (1 m acc)
  then show ?case by simp
next
  case (2 m acc c r)
  show ?case
  proof (cases "c = cvi_tick")
    case True
    let ?k = "length (takeWhile (\<lambda>x. x = cvi_tick) (c # r))"
    let ?w = "dropWhile (\<lambda>x. x = cvi_tick) (c # r)"
    have part: "?k + length ?w = length (c # r)"
      by (metis length_append takeWhile_dropWhile_id)
    show ?thesis
    proof (cases "?k = m")
      case True
      then show ?thesis
        using "2.prems" \<open>c = cvi_tick\<close> part by (auto simp: Let_def)
    next
      case False
      have rec: "cvi_close_run m (replicate ?k cvi_tick @ acc) ?w = Some (body, rest)"
        using "2.prems" False \<open>c = cvi_tick\<close> by (simp add: Let_def)
      show ?thesis
        using "2.IH"(1)[OF \<open>c = cvi_tick\<close> HOL.refl HOL.refl False rec] part by simp
    qed
  next
    case False
    have rec: "cvi_close_run m (c # acc) r = Some (body, rest)"
      using "2.prems" False by simp
    show ?thesis using "2.IH"(2)[OF False rec] by simp
  qed
qed

lemma code_span_core:
  assumes empty: "\<forall>l. l \<noteq> SpIn \<longrightarrow> s l = []"
    and head: "s SpIn = cvi_tick # r" and cap: "length (s SpIn) \<le> n"
  shows "derives n (code_span flag) s []
    (case cvi_close_run (length (takeWhile (\<lambda>x. x = cvi_tick) (s SpIn))) []
        (dropWhile (\<lambda>x. x = cvi_tick) (s SpIn)) of
      None \<Rightarrow> span_final s (dropWhile (\<lambda>x. x = cvi_tick) (s SpIn))
        (takeWhile (\<lambda>x. x = cvi_tick) (s SpIn)) []
    | Some (body, rest) \<Rightarrow> span_final s rest (cvi_code_text body) [flag])"
proof -
  let ?p = "\<lambda>x. x = cvi_tick"
  define xs where "xs = s SpIn"
  define a where "a = takeWhile ?p xs"
  define s1 where "s1 = dropWhile ?p xs"
  define m where "m = length a"
  have xs_head: "xs = cvi_tick # r" using head by (simp add: xs_def)
  have m_pos: "0 < m" using xs_head by (simp add: a_def m_def)
  have arep: "a = replicate m cvi_tick" using tick_prefix_replicate[of cvi_tick xs]
    by (simp add: a_def m_def)
  have la: "length a = m" by (simp add: m_def)
  have a_ne: "a \<noteq> []" using m_pos la by auto
  have arev: "rev a = a" using arep by simp
  have part: "m + length s1 = length xs"
    by (metis a_def m_def s1_def length_append takeWhile_dropWhile_id)
  have cap1: "m + length s1 \<le> n" using cap part by (simp add: xs_def)
  have e: "s SpOut = []" "s SpRun = []" "s SpSave = []" "s SpMark = []" "s SpBody = []"
    "s SpFlag = []" "s SpSpare = []" using empty by simp_all
  define t1 where "t1 = s(SpIn := s1, SpRun := a)"
  have scan0: "derives n (scan_while SpIn SpRun ?p) s []
      (s(SpIn := dropWhile ?p (s SpIn), SpRun := rev (takeWhile ?p (s SpIn)) @ s SpRun))"
    by (rule scan_while_derives) (use cap e(2) in simp_all)
  have scan_eq: "s(SpIn := dropWhile ?p (s SpIn), SpRun := rev (takeWhile ?p (s SpIn)) @ s SpRun) = t1"
    using arev[unfolded a_def xs_def] e(2) by (simp add: t1_def a_def s1_def xs_def)
  have scan: "derives n (scan_while SpIn SpRun ?p) s [] t1"
    using scan0 by (simp only: scan_eq)
  have t1v: "t1 SpIn = s1" "t1 SpRun = a" "t1 SpSave = []" "t1 SpMark = []" "t1 SpBody = []"
    "t1 SpFlag = []" "t1 SpSpare = []" "t1 SpOut = []"
    using e by (simp_all add: t1_def)
  have bt: "derives n (backtick_search SpIn SpSave SpRun SpMark SpBody SpFlag ?p flag) t1 []
    (case cvi_close_run (length (t1 SpRun)) (t1 SpBody) (t1 SpIn) of
      None \<Rightarrow> t1(SpIn := [], SpBody := rev (t1 SpIn) @ t1 SpBody)
    | Some (body, rest) \<Rightarrow> t1(SpIn := rest, SpBody := rev body, SpFlag := [flag]))"
    by (rule backtick_search_agreement)
      (use t1v la a_ne cap1 in \<open>simp_all add: t1v la\<close>)
  have len: "length (t1 SpRun) = m" using t1v la by simp
  have close: "cvi_close_run (length (t1 SpRun)) (t1 SpBody) (t1 SpIn) = cvi_close_run m [] s1"
    using len t1v by simp
  show ?thesis
  proof (cases "cvi_close_run m [] s1")
    case None
    define t2 where "t2 = t1(SpIn := [], SpBody := rev s1)"
    have bt2: "derives n (backtick_search SpIn SpSave SpRun SpMark SpBody SpFlag ?p flag) t1 [] t2"
      using bt close None by (simp add: t2_def t1v)
    define t3 where "t3 = t2(SpBody := [], SpIn := rev (t2 SpBody) @ t2 SpIn)"
    have d1: "derives n (drain SpBody SpIn) t2 [] t3"
      unfolding t3_def by (rule drain_derives) (use cap1 in \<open>simp_all add: t2_def t1v\<close>)
    have t3v: "t3 SpRun = a" "t3 SpOut = []" "t3 SpIn = s1" "t3 SpBody = []"
      by (simp_all add: t3_def t2_def t1v)
    have d2: "derives n (drain SpRun SpOut) t3 [] (t3(SpRun := [], SpOut := rev (t3 SpRun) @ t3 SpOut))"
      by (rule drain_derives) (use cap1 t3v la in \<open>simp_all add: t3v la\<close>)
    have fin: "t3(SpRun := [], SpOut := rev (t3 SpRun) @ t3 SpOut) =
        span_final s s1 a []"
      using empty arev t3v
      by (auto simp: span_final_def fun_eq_iff t3_def t2_def t1_def)
    have pk: "peek t2 SpFlag = None" by (simp add: peek_def t2_def t1v)
    have br: "derives n (drain SpBody SpIn ;; drain SpRun SpOut) t2 [] (span_final s s1 a [])"
      using derives_seq0[OF d1 d2] fin by simp
    have branch: "derives n (Predict (\<lambda>v. if v SpFlag \<noteq> None
        then code_trim SpBody SpOut SpSpare id id ;; clear_stack SpRun
        else drain SpBody SpIn ;; drain SpRun SpOut)) t2 [] (span_final s s1 a [])"
      by (rule derives.inspect) (simp add: pk br)
    have "derives n (code_span flag) s [] (span_final s s1 a [])"
      unfolding code_span_def span_tick_eq
      by (rule derives_seq0[OF scan derives_seq0[OF bt2 branch]])
    then show ?thesis using None by (simp add: a_def s1_def xs_def m_def)
  next
    case (Some pair)
    obtain body rest where pair: "pair = (body, rest)" by (cases pair) auto
    have cr: "cvi_close_run m [] s1 = Some (body, rest)" using Some pair by simp
    define t2 where "t2 = t1(SpIn := rest, SpBody := rev body, SpFlag := [flag])"
    have bt2: "derives n (backtick_search SpIn SpSave SpRun SpMark SpBody SpFlag ?p flag) t1 [] t2"
      using bt close cr by (simp add: t2_def)
    have size: "length body + length rest \<le> length s1"
      using cvi_close_run_size[OF cr] by simp
    have blen: "length body \<le> n" using size cap1 by simp
    have t2v: "t2 SpBody = rev (map id body)" "t2 SpOut = []" "t2 SpSpare = []"
      "t2 SpRun = a" "t2 SpIn = rest"
      using t1v by (simp_all add: t2_def)
    define t3 where "t3 = t2(SpBody := [], SpOut := map id (cvi_code_text body))"
    have trim: "derives n (code_trim SpBody SpOut SpSpare id id) t2 [] t3"
      unfolding t3_def by (rule code_trim_agreement_derives) (use t2v blen in simp_all)
    have clear: "derives n (clear_stack SpRun) t3 [] (t3(SpRun := []))"
      by (rule clear_stack_derives)
    have fin: "t3(SpRun := []) = span_final s rest (cvi_code_text body) [flag]"
      using empty
      by (auto simp: span_final_def fun_eq_iff t3_def t2_def t1_def)
    have pk: "peek t2 SpFlag = Some flag" by (simp add: peek_def t2_def)
    have br: "derives n (code_trim SpBody SpOut SpSpare id id ;; clear_stack SpRun) t2 []
        (span_final s rest (cvi_code_text body) [flag])"
      using derives_seq0[OF trim clear] fin by simp
    have branch: "derives n (Predict (\<lambda>v. if v SpFlag \<noteq> None
        then code_trim SpBody SpOut SpSpare id id ;; clear_stack SpRun
        else drain SpBody SpIn ;; drain SpRun SpOut)) t2 []
        (span_final s rest (cvi_code_text body) [flag])"
      by (rule derives.inspect) (simp add: pk br)
    have "derives n (code_span flag) s [] (span_final s rest (cvi_code_text body) [flag])"
      unfolding code_span_def span_tick_eq
      by (rule derives_seq0[OF scan derives_seq0[OF bt2 branch]])
    then show ?thesis using Some pair by (simp add: a_def s1_def xs_def m_def)
  qed
qed

fun span_payload :: "piece list \<Rightarrow> source" where
  "span_payload [Node (CodeSpan t)] = t"
| "span_payload [Node (Text t)] = t"
| "span_payload _ = []"

fun span_ok :: "piece list \<Rightarrow> bool" where
  "span_ok [Node (CodeSpan t)] = True"
| "span_ok _ = False"

lemma lex_tick_cases:
  assumes "xs = cvi_tick # r" "cvi_lex q xs = (ps, q', rest)"
  shows "(\<exists>t. ps = [Node (CodeSpan t)]) \<or> ps = [cvi_text (takeWhile (\<lambda>x. x = cvi_tick) xs)]"
proof -
  let ?m = "length (takeWhile (\<lambda>x. x = cvi_tick) xs)"
  have rep: "takeWhile (\<lambda>x. x = cvi_tick) xs = replicate ?m cvi_tick"
    by (rule tick_prefix_replicate)
  show ?thesis
  proof (cases "cvi_close_run ?m [] (dropWhile (\<lambda>x. x = cvi_tick) xs)")
    case None
    then show ?thesis using assms rep by (simp add: cvi_lex_def Let_def)
  next
    case (Some pair)
    obtain body rs where pair: "pair = (body, rs)" by (cases pair) auto
    then show ?thesis using assms Some by (auto simp: cvi_lex_def Let_def)
  qed
qed

theorem code_span_lex_derives:
  assumes empty: "\<forall>l. l \<noteq> SpIn \<longrightarrow> s l = []"
    and head: "s SpIn = cvi_tick # r" and cap: "length (s SpIn) \<le> n"
    and lex: "cvi_lex q (s SpIn) = (ps, q', rest)"
  shows "derives n (code_span flag) s []
    (span_final s rest (span_payload ps) (if span_ok ps then [flag] else []))"
proof -
  let ?m = "length (takeWhile (\<lambda>x. x = cvi_tick) (s SpIn))"
  have rep: "takeWhile (\<lambda>x. x = cvi_tick) (s SpIn) = replicate ?m cvi_tick"
    by (rule tick_prefix_replicate)
  have core: "derives n (code_span flag) s []
    (case cvi_close_run ?m [] (dropWhile (\<lambda>x. x = cvi_tick) (s SpIn)) of
      None \<Rightarrow> span_final s (dropWhile (\<lambda>x. x = cvi_tick) (s SpIn))
        (takeWhile (\<lambda>x. x = cvi_tick) (s SpIn)) []
    | Some (body, rest) \<Rightarrow> span_final s rest (cvi_code_text body) [flag])"
    by (rule code_span_core[OF empty head cap])
  show ?thesis
  proof (cases "cvi_close_run ?m [] (dropWhile (\<lambda>x. x = cvi_tick) (s SpIn))")
    case None
    have "ps = [cvi_text (takeWhile (\<lambda>x. x = cvi_tick) (s SpIn))]"
      "rest = dropWhile (\<lambda>x. x = cvi_tick) (s SpIn)"
      using lex head None rep by (simp_all add: cvi_lex_def Let_def)
    then show ?thesis using core None by (simp add: cvi_text_def)
  next
    case (Some pair)
    obtain body rs where pair: "pair = (body, rs)" by (cases pair) auto
    have "ps = [Node (CodeSpan (cvi_code_text body))]" "rest = rs"
      using lex head Some pair by (simp_all add: cvi_lex_def Let_def)
    then show ?thesis using core Some pair by simp
  qed
qed

corollary code_span_success:
  assumes "\<forall>l. l \<noteq> SpIn \<longrightarrow> s l = []" "s SpIn = cvi_tick # r" "length (s SpIn) \<le> n"
    and "cvi_lex q (s SpIn) = ([Node (CodeSpan t)], q', rest)"
  shows "derives n (code_span flag) s [] (span_final s rest t [flag])"
  using code_span_lex_derives[OF assms] by simp

corollary code_span_failure:
  assumes "\<forall>l. l \<noteq> SpIn \<longrightarrow> s l = []" "s SpIn = cvi_tick # r" "length (s SpIn) \<le> n"
    and "cvi_lex q (s SpIn) = ([cvi_text ts], q', rest)"
  shows "derives n (code_span flag) s [] (span_final s rest ts [])"
  using code_span_lex_derives[OF assms] by (simp add: cvi_text_def)

corollary code_span_start_derives:
  assumes "xs = cvi_tick # r" "length xs \<le> n" "cvi_lex q xs = (ps, q', rest)"
  shows "derives n (code_span flag) (span_start xs) []
    (span_final (span_start xs) rest (span_payload ps) (if span_ok ps then [flag] else []))"
  by (rule code_span_lex_derives) (use assms in \<open>simp_all add: span_start_def\<close>)

end
