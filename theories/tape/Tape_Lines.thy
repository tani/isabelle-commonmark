theory Tape_Lines
  imports Tape_Normalize Tape_Words
begin

section \<open>Extracting one line from the token track\<close>

text \<open>The normalization pass leaves the line tokens on one track in reverse
  order. A drain reverses them onto a fresh track so that the first token is
  exposed. One iteration scans scalars up to the next line-end token, pushing
  them on a scratch track, consumes the line-end token and drains the scratch
  track onto the line track, so the first scalar of the line is exposed. Every
  decision consults only the exposed token. The scratch track is blank again
  afterwards and the tail of the token stream is untouched.\<close>

subsection \<open>Scripts\<close>

definition line_open :: "'i \<Rightarrow> ('a \<Rightarrow> line_token) \<Rightarrow> ('i,'a) tops \<Rightarrow> bool" where
  "line_open src dec v = (case v src of None \<Rightarrow> False | Some a \<Rightarrow> dec a \<noteq> LineEnd)"

definition take_unit ::
  "'i \<Rightarrow> 'i \<Rightarrow> ('a \<Rightarrow> line_token) \<Rightarrow> (scalar \<Rightarrow> 'a) \<Rightarrow> ('i,'a) script" where
  "take_unit src scr dec enc = Inspect (\<lambda>v. case v src of
      None \<Rightarrow> Skip
    | Some a \<Rightarrow> (case dec a of UnitChar c \<Rightarrow> Toss src ;; Put scr (enc c) | LineEnd \<Rightarrow> Skip))"

definition scan_line ::
  "'i \<Rightarrow> 'i \<Rightarrow> ('a \<Rightarrow> line_token) \<Rightarrow> (scalar \<Rightarrow> 'a) \<Rightarrow> ('i,'a) script" where
  "scan_line src scr dec enc = Loop (Consume src) (line_open src dec) (take_unit src scr dec enc)"

definition end_line :: "'i \<Rightarrow> ('a \<Rightarrow> line_token) \<Rightarrow> ('i,'a) script" where
  "end_line src dec = Inspect (\<lambda>v. case v src of
      None \<Rightarrow> Skip | Some a \<Rightarrow> if dec a = LineEnd then Toss src else Skip)"

definition read_line ::
  "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> ('a \<Rightarrow> line_token) \<Rightarrow> (scalar \<Rightarrow> 'a) \<Rightarrow> ('i,'a) script" where
  "read_line src scr dst dec enc =
    scan_line src scr dec enc ;; end_line src dec ;; drain scr dst"

definition unwind_lines :: "'i \<Rightarrow> 'i \<Rightarrow> ('i,'a) script" where
  "unwind_lines lt inp = drain lt inp"

subsection \<open>One line\<close>

lemma scan_line_runs:
  assumes dec: "\<And>x. dec (tok x) = x" and ne: "src \<noteq> scr"
    and src: "s src = map tok (map UnitChar l @ LineEnd # r)"
    and room: "length (s scr) + length l \<le> n"
  shows "runs n (scan_line src scr dec enc) s []
    (s(src := map tok (LineEnd # r), scr := rev (map enc l) @ s scr))"
  using src room
proof (induction l arbitrary: s)
  case Nil
  have stop: "runs n (scan_line src scr dec enc) s [] s"
    unfolding scan_line_def line_open_def using Nil.prems(1) dec
    by (intro runs.stop) (simp add: peek_def)
  have eq: "s(src := map tok (LineEnd # r), scr := rev (map enc []) @ s scr) = s"
    using Nil.prems(1) by (auto simp: fun_eq_iff)
  show ?case unfolding eq by (rule stop)
next
  case (Cons c l)
  have sx: "s src = tok (UnitChar c) # map tok (map UnitChar l @ LineEnd # r)"
    using Cons.prems(1) by simp
  define s1 where "s1 = s(src := map tok (map UnitChar l @ LineEnd # r))"
  define t where "t = s(src := map tok (map UnitChar l @ LineEnd # r), scr := enc c # s scr)"
  have pop: "runs n (Toss src) s [] s1"
    unfolding s1_def using sx by (rule runs.toss)
  have cap: "length (s1 scr) < n"
    using Cons.prems(2) ne by (simp add: s1_def)
  have push: "runs n (Put scr (enc c)) s1 [] t"
  proof -
    have "runs n (Put scr (enc c)) s1 [] (s1(scr := enc c # s1 scr))"
      by (rule runs.put) (rule cap)
    moreover have "s1(scr := enc c # s1 scr) = t"
      using ne by (auto simp: s1_def t_def fun_eq_iff)
    ultimately show ?thesis by simp
  qed
  have body: "runs n (take_unit src scr dec enc) s [] t"
    unfolding take_unit_def
    by (rule runs.inspect) (use runs_seq0[OF pop push] sx dec in \<open>simp add: peek_def\<close>)
  have ts: "t src = map tok (map UnitChar l @ LineEnd # r)" using ne by (simp add: t_def)
  have ih: "runs n (scan_line src scr dec enc) t []
    (t(src := map tok (LineEnd # r), scr := rev (map enc l) @ t scr))"
    by (rule Cons.IH) (use Cons.prems(2) ne ts in \<open>simp_all add: t_def\<close>)
  have eq: "t(src := map tok (LineEnd # r), scr := rev (map enc l) @ t scr) =
    s(src := map tok (LineEnd # r), scr := rev (map enc (c # l)) @ s scr)"
    using ne by (auto simp: t_def fun_eq_iff)
  have guard: "line_open src dec (peek s)"
    using sx dec by (simp add: line_open_def peek_def)
  show ?case unfolding eq[symmetric] scan_line_def
    by (rule runs_more0[where g="line_open src dec", OF guard body ih[unfolded scan_line_def]]) (use ts sx in simp)
qed

lemma end_line_runs:
  assumes dec: "\<And>x. dec (tok x) = x" and "s src = map tok (LineEnd # r)"
  shows "runs n (end_line src dec) s [] (s(src := map tok r))"
proof -
  have "runs n (Toss src) s [] (s(src := map tok r))"
    using assms(2) by (intro runs.toss) simp
  then show ?thesis
    unfolding end_line_def using assms dec by (intro runs.inspect) (simp add: peek_def)
qed

theorem read_line_runs:
  assumes dec: "\<And>x. dec (tok x) = x"
    and d1: "src \<noteq> scr" and d2: "src \<noteq> dst" and d3: "scr \<noteq> dst"
    and src: "s src = map tok (map UnitChar l @ LineEnd # r)"
    and blank: "s scr = []"
    and room: "length (s dst) + length l \<le> n"
  shows "runs n (read_line src scr dst dec enc) s []
    (s(src := map tok r, dst := map enc l @ s dst))"
proof -
  define t where "t = s(src := map tok (LineEnd # r), scr := rev (map enc l))"
  have a: "runs n (scan_line src scr dec enc) s [] t"
  proof -
    have "runs n (scan_line src scr dec enc) s []
      (s(src := map tok (LineEnd # r), scr := rev (map enc l) @ s scr))"
      by (rule scan_line_runs) (use dec d1 src room blank in simp_all)
    then show ?thesis by (simp add: t_def blank)
  qed
  have b: "runs n (end_line src dec) t [] (t(src := map tok r))"
    by (rule end_line_runs) (use dec d1 in \<open>simp_all add: t_def\<close>)
  define u where "u = t(src := map tok r)"
  have us: "u scr = rev (map enc l)" using d1 by (simp add: u_def t_def)
  have c: "runs n (drain scr dst) u [] (u(scr := [], dst := rev (u scr) @ u dst))"
    by (rule drain_runs[OF d3]) (use us room d2 d3 in \<open>simp add: u_def t_def\<close>)
  have eq: "u(scr := [], dst := rev (u scr) @ u dst) = s(src := map tok r, dst := map enc l @ s dst)"
    using blank d1 d2 d3 by (auto simp: fun_eq_iff u_def t_def us)
  have c': "runs n (drain scr dst) u [] (s(src := map tok r, dst := map enc l @ s dst))"
    using c eq by simp
  show ?thesis unfolding read_line_def
    by (rule runs_seq0[OF a runs_seq0[OF b[folded u_def] c']])
qed

corollary read_line_runs_lines:
  assumes "\<And>x. dec (tok x) = x"
    and "src \<noteq> scr" "src \<noteq> dst" "scr \<noteq> dst"
    and "s src = map tok (tokens_of_lines (l # ls))" and "s scr = []"
    and "length (s dst) + length l \<le> n"
  shows "runs n (read_line src scr dst dec enc) s []
    (s(src := map tok (tokens_of_lines ls), dst := map enc l @ s dst))"
  by (rule read_line_runs) (use assms in simp_all)

lemma line_fits_tokens: "length l + 1 \<le> length (tokens_of_lines (l # ls))"
  by simp

subsection \<open>Initial reversal\<close>

theorem unwind_lines_runs:
  assumes "lt \<noteq> inp" "s lt = rev (map tok ts)" "length ts + length (s inp) \<le> n"
  shows "runs n (unwind_lines lt inp) s []
    (s(lt := [], inp := map tok ts @ s inp))"
proof -
  have "runs n (drain lt inp) s [] (s(lt := [], inp := rev (s lt) @ s inp))"
    by (rule drain_runs[OF assms(1)]) (use assms in simp)
  then show ?thesis unfolding unwind_lines_def using assms(2) by simp
qed

end
