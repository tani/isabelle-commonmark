theory Line_Extraction_Correct
  imports CommonMark_Grammar.Line_Extraction CommonMark_Attributes.Line_Projection
begin

section \<open>Line extraction agrees with normalization\<close>

text \<open>The token stream produced by the normalization pass is exactly the
  concatenation of the normalized lines, each followed by one line-end
  token. Iteration number @{term k} of the line reader therefore exposes
  the scalars of the @{term k}-th line of @{term "normalize xs"} in order and
  leaves the tokens of the remaining lines on the input track.\<close>

subsection \<open>Sizes\<close>

lemma line_in_tokens:
  "l \<in> set ls \<Longrightarrow> length l + 1 \<le> length (tokens_of_lines ls)"
  by (induction ls) auto

lemma normalize_tokens_length:
  "length (tokens_of_lines (normalize xs)) \<le> length xs + 1"
  using line_tokens_length[of xs] by (simp add: line_tokens_normalize)

theorem normalize_line_length:
  "l \<in> set (normalize xs) \<Longrightarrow> length l \<le> length xs"
  using line_in_tokens[of l "normalize xs"] normalize_tokens_length[of xs] by simp

lemma tokens_of_lines_empty_iff:
  "tokens_of_lines ls = [] \<longleftrightarrow> ls = []"
  by (cases ls) simp_all

subsection \<open>Iteration over the normalized lines\<close>

abbreviation line_input ::
  "(line_token \<Rightarrow> 'a) \<Rightarrow> source \<Rightarrow> nat \<Rightarrow> 'a list" where
  "line_input tok xs k \<equiv> map tok (tokens_of_lines (drop k (normalize xs)))"

theorem read_normalized_line:
  assumes dec: "\<And>x. dec (tok x) = x"
    and d1: "src \<noteq> scr" and d2: "src \<noteq> dst" and d3: "scr \<noteq> dst"
    and k: "k < length (normalize xs)"
    and input: "s src = line_input tok xs k"
    and blank: "s scr = []"
    and room: "length (s dst) + length xs \<le> n"
  shows "derives n (read_line src scr dst dec enc) s []
    (s(src := line_input tok xs (Suc k), dst := map enc (normalize xs ! k) @ s dst))"
proof -
  have drop: "drop k (normalize xs) = normalize xs ! k # drop (Suc k) (normalize xs)"
    by (rule Cons_nth_drop_Suc[OF k, symmetric])
  have len: "length (normalize xs ! k) \<le> length xs"
    by (rule normalize_line_length) (use k in simp)
  have "derives n (read_line src scr dst dec enc) s []
    (s(src := map tok (tokens_of_lines (drop (Suc k) (normalize xs))),
       dst := map enc (normalize xs ! k) @ s dst))"
    by (rule read_line_derives_lines)
       (use dec d1 d2 d3 input drop blank room len in simp_all)
  then show ?thesis by simp
qed

corollary read_first_line:
  assumes dec: "\<And>x. dec (tok x) = x"
    and "src \<noteq> scr" "src \<noteq> dst" "scr \<noteq> dst"
    and "normalize xs = l # ls"
    and "s src = map tok (line_tokens xs)" and "s scr = []"
    and "length (s dst) + length xs \<le> n"
  shows "derives n (read_line src scr dst dec enc) s []
    (s(src := map tok (tokens_of_lines ls), dst := map enc l @ s dst))"
proof -
  have pos: "0 < length (normalize xs)" using assms(5) by simp
  have in0: "s src = line_input tok xs 0" using assms(5,6) by (simp add: line_tokens_normalize)
  have "derives n (read_line src scr dst dec enc) s []
    (s(src := line_input tok xs (Suc 0), dst := map enc (normalize xs ! 0) @ s dst))"
    by (rule read_normalized_line[OF dec assms(2,3,4) pos in0 assms(7,8)])
  then show ?thesis using assms(5) by simp
qed

lemma line_input_empty:
  "line_input tok xs k = [] \<longleftrightarrow> length (normalize xs) \<le> k"
  by (simp add: tokens_of_lines_empty_iff)

subsection \<open>Initial reversal\<close>

theorem unwind_normalized_derives:
  assumes "lt \<noteq> inp" "s lt = rev (map tok (line_tokens xs))" "s inp = []"
    and "length xs + 1 \<le> n"
  shows "derives n (unwind_lines lt inp) s []
    (s(lt := [], inp := line_input tok xs 0))"
proof -
  have "derives n (unwind_lines lt inp) s [] (s(lt := [], inp := map tok (line_tokens xs) @ s inp))"
    by (rule unwind_lines_derives) (use assms line_tokens_length[of xs] in simp_all)
  then show ?thesis using assms(3) by (simp add: line_tokens_normalize)
qed

theorem unwind_then_first_line:
  assumes dec: "\<And>x. dec (tok x) = x"
    and "lt \<noteq> inp" "lt \<noteq> scr" "lt \<noteq> dst" "inp \<noteq> scr" "inp \<noteq> dst" "scr \<noteq> dst"
    and "normalize xs = l # ls"
    and "s lt = rev (map tok (line_tokens xs))" "s inp = []" "s scr = []" "s dst = []"
    and "length xs + 1 \<le> n"
  shows "derives n (unwind_lines lt inp ;; read_line inp scr dst dec enc) s []
    (s(lt := [], inp := map tok (tokens_of_lines ls), dst := map enc l))"
proof -
  define t where "t = s(lt := [], inp := line_input tok xs 0)"
  have a: "derives n (unwind_lines lt inp) s [] t"
    unfolding t_def by (rule unwind_normalized_derives) (use assms in simp_all)
  have tin: "t inp = map tok (line_tokens xs)" by (simp add: t_def line_tokens_normalize)
  have tscr: "t scr = []" using assms by (simp add: t_def)
  have tdst: "t dst = []" using assms by (simp add: t_def)
  have b: "derives n (read_line inp scr dst dec enc) t []
    (t(inp := map tok (tokens_of_lines ls), dst := map enc l @ t dst))"
    by (rule read_first_line) (use assms dec tin tscr tdst in auto)
  have eq: "t(inp := map tok (tokens_of_lines ls), dst := map enc l @ t dst) =
    s(lt := [], inp := map tok (tokens_of_lines ls), dst := map enc l)"
    using assms by (auto simp: t_def fun_eq_iff)
  show ?thesis using derives_seq0[OF a b] eq by simp
qed

subsection \<open>Normalization of terminated lines\<close>

text \<open>Edge cases of the scanner stated against ordinary lines: the empty
  input, input ending in a terminator, consecutive blank lines and an
  unterminated last line. Terminators are LF, CR or CRLF, used uniformly.\<close>

definition eol :: "source \<Rightarrow> bool" where
  "eol t \<longleftrightarrow> (\<exists>a. t = [a] \<and> (point a = 10 \<or> point a = 13)) \<or>
    (\<exists>a b. t = [a, b] \<and> point a = 13 \<and> point b = 10)"

definition join_lines :: "source \<Rightarrow> source list \<Rightarrow> source" where
  "join_lines t ls = concat (map (\<lambda>l. l @ t) ls)"

lemma join_lines_simps [simp]:
  "join_lines t [] = []"
  "join_lines t (l # ls) = l @ t @ join_lines t ls"
  by (simp_all add: join_lines_def)

lemma scan_lines_clean_prefix:
  "clean_line l \<Longrightarrow> scan_lines (l @ cs) buf acc = scan_lines cs (rev l @ buf) acc"
  by (induction l arbitrary: buf) (auto simp: clean_line_def)

lemma after_cr_joined:
  assumes "\<forall>l\<in>set ls. clean_line l" "r = [] \<or> clean_line r" "point a = 13"
  shows "after_cr (join_lines [a] ls @ r) = join_lines [a] ls @ r"
proof (cases ls)
  case Nil
  then show ?thesis using assms(2) by (cases r) (auto simp: after_cr_def clean_line_def)
next
  case (Cons l ls')
  then show ?thesis using assms by (cases l) (auto simp: after_cr_def clean_line_def)
qed

lemma scan_lines_joined:
  assumes "eol t" "\<forall>l\<in>set ls. clean_line l" "r = [] \<or> clean_line r"
  shows "scan_lines (join_lines t ls @ r) [] acc = scan_lines r [] (rev ls @ acc)"
  using assms(2)
proof (induction ls arbitrary: acc)
  case Nil
  then show ?case by simp
next
  case (Cons l ls)
  have cl: "clean_line l" and cls: "\<forall>l\<in>set ls. clean_line l" using Cons.prems by simp_all
  from assms(1) consider (lf) a where "t = [a]" "point a = 10"
    | (cr) a where "t = [a]" "point a = 13"
    | (crlf) a b where "t = [a, b]" "point a = 13" "point b = 10"
    unfolding eol_def by auto
  then show ?case
  proof cases
    case lf
    then show ?thesis
      using Cons.IH[OF cls, of "l # acc"] cl by (simp add: scan_lines_clean_prefix)
  next
    case cr
    have "after_cr (join_lines [a] ls @ r) = join_lines [a] ls @ r"
      by (rule after_cr_joined[OF cls assms(3) cr(2)])
    then show ?thesis
      using Cons.IH[OF cls, of "l # acc"] cl cr by (simp add: scan_lines_clean_prefix)
  next
    case crlf
    then show ?thesis
      using Cons.IH[OF cls, of "l # acc"] cl by (simp add: scan_lines_clean_prefix after_cr_def)
  qed
qed

theorem normalize_joined:
  assumes "eol t" "\<forall>l\<in>set ls. clean_line l" "clean_line r"
  shows "normalize (join_lines t ls @ r) = ls @ (if r = [] then [] else [r])"
proof -
  have "scan_lines r [] (rev ls) = rev (rev ls) @ (if r = [] then [] else [r])"
  proof (cases r)
    case Nil
    then show ?thesis by simp
  next
    case (Cons c cs)
    have "scan_lines r [] (rev ls) = scan_lines [] (rev r) (rev ls)"
        using scan_lines_clean_prefix[OF assms(3), of "[]" "[]" "rev ls"] by simp
    then show ?thesis using Cons by simp
  qed
  then show ?thesis
    using scan_lines_joined[OF assms(1,2), of r "[]"] assms(3)
    by (simp add: normalize_def)
qed

corollary normalize_terminated:
  "\<lbrakk>eol t; \<forall>l\<in>set ls. clean_line l\<rbrakk> \<Longrightarrow> normalize (join_lines t ls) = ls"
  using normalize_joined[of t ls "[]"] by (simp add: clean_line_def)

corollary normalize_unterminated:
  "\<lbrakk>eol t; \<forall>l\<in>set ls. clean_line l; clean_line r; r \<noteq> []\<rbrakk> \<Longrightarrow>
    normalize (join_lines t ls @ r) = ls @ [r]"
  using normalize_joined[of t ls r] by simp

corollary line_tokens_terminated:
  "\<lbrakk>eol t; \<forall>l\<in>set ls. clean_line l\<rbrakk> \<Longrightarrow> line_tokens (join_lines t ls) = tokens_of_lines ls"
  by (simp add: line_tokens_normalize normalize_terminated)

corollary line_tokens_unterminated:
  "\<lbrakk>eol t; \<forall>l\<in>set ls. clean_line l; clean_line r; r \<noteq> []\<rbrakk> \<Longrightarrow>
    line_tokens (join_lines t ls @ r) = tokens_of_lines (ls @ [r])"
  by (simp add: line_tokens_normalize normalize_unterminated)

end
