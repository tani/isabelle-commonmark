theory Spec_Normalize
  imports CommonMark_Base.Vocabulary
begin

section \<open>CommonMark 2.1--2.3: lines and insecure characters\<close>

text \<open>The input domain includes NUL. Inside a line it denotes the replacement
  character. Neither spaces nor tabs change here: tab stops apply only when a
  block rule measures indentation.\<close>

definition spec_character :: "scalar \<Rightarrow> scalar \<Rightarrow> bool" where
  "spec_character c d \<longleftrightarrow>
    point c \<noteq> 10 \<and> point c \<noteq> 13 \<and> d = (if point c = 0 then scalar_of 65533 else c)"

abbreviation spec_line :: "source \<Rightarrow> source \<Rightarrow> bool" where
  "spec_line \<equiv> list_all2 spec_character"

text \<open>The first argument is the entire line ending, the second is its right
  context. CR before LF cannot by itself be an ending.\<close>

inductive spec_ending :: "source \<Rightarrow> source \<Rightarrow> bool" where
  lf: "point c = 10 \<Longrightarrow> spec_ending [c] rest"
| cr: "point c = 13 \<Longrightarrow> (\<forall>d ds. rest = d # ds \<longrightarrow> point d \<noteq> 10) \<Longrightarrow>
       spec_ending [c] rest"
| pair: "point c = 13 \<Longrightarrow> point d = 10 \<Longrightarrow> spec_ending [c,d] rest"

text \<open>Each line owns its terminator, if present. EOF does not introduce a
  phantom empty line. A terminated line may have an empty body.\<close>

inductive spec_normalize :: "source \<Rightarrow> source list \<Rightarrow> bool" where
  empty: "spec_normalize [] []"
| final: "xs \<noteq> [] \<Longrightarrow> spec_line xs line \<Longrightarrow> spec_normalize xs [line]"
| more: "spec_line xs line \<Longrightarrow> spec_ending e rest \<Longrightarrow> spec_normalize rest lines \<Longrightarrow>
         spec_normalize (xs @ e @ rest) (line # lines)"

lemma spec_ending_nonempty: "spec_ending e rest \<Longrightarrow> e \<noteq> []"
  by (cases rule: spec_ending.cases) auto

lemma spec_normalize_empty [simp]: "spec_normalize [] ls \<longleftrightarrow> ls = []"
  by (auto elim: spec_normalize.cases dest: spec_ending_nonempty intro: spec_normalize.empty)

lemma spec_normalize_lines:
  assumes "spec_normalize xs ls"
  shows "length ls \<le> length xs"
  using assms
proof (induction rule: spec_normalize.induct)
  case (more xs line e rest lines)
  then have "0 < length e" by (simp add: spec_ending_nonempty)
  with more.IH show ?case by (simp only: length_append length_Cons; linarith)
next
  case (final xs line)
  then show ?case by (cases xs) auto
qed simp

text \<open>Line boundaries and content are forced by the source. In particular,
  the CRLF rule wins even when the line before it is empty.\<close>

lemma spec_ending_unique:
  assumes "spec_ending e r" "spec_ending f s" "e @ r = f @ s"
  shows "r = s"
  using assms by (elim spec_ending.cases) auto

lemma spec_line_unique:
  "spec_line xs a \<Longrightarrow> spec_line xs b \<Longrightarrow> a = b"
  by (induction arbitrary: b rule: list_all2_induct) (auto simp: spec_character_def list_all2_Cons1)

lemma spec_line_extent:
  assumes "spec_line xs a" "spec_ending e rest"
  shows "takeWhile (\<lambda>c. point c \<notin> {10,13}) (xs @ e @ rest) = xs"
  using assms by (induction rule: list_all2_induct)
    (auto elim: spec_ending.cases simp: spec_character_def)

lemma spec_line_only:
  "spec_line xs a \<Longrightarrow> takeWhile (\<lambda>c. point c \<notin> {10,13}) xs = xs"
  by (induction rule: list_all2_induct) (auto simp: spec_character_def)

lemma spec_line_no_ending:
  assumes "spec_line xs a" "spec_ending e rest" "spec_line (xs @ e @ rest) b"
  shows False
  using spec_line_extent[OF assms(1,2)] spec_line_only[OF assms(3)] spec_ending_nonempty[OF assms(2)]
  by auto

theorem spec_normalize_unique:
  assumes "spec_normalize xs ls" "spec_normalize xs ms"
  shows "ls = ms"
  using assms
proof (induction arbitrary: ms rule: spec_normalize.induct)
  case empty
  then show ?case by simp
next
  case (final xs line)
  from final.prems show ?case
    using final.hyps by (cases rule: spec_normalize.cases)
      (auto dest: spec_line_no_ending spec_line_unique)
next
  case (more xs line e rest lines)
  from more.prems show ?case
  proof (cases rule: spec_normalize.cases)
    case empty
    with more.hyps show ?thesis by (auto dest: spec_ending_nonempty)
  next
    case final
    with more.hyps show ?thesis by (blast dest: spec_line_no_ending)
  next
    case (more ys other f tail others)
    have eq: "xs = ys"
      using spec_line_extent[OF more.hyps(1,2)] spec_line_extent[OF more(3,4)] more(1) by simp
    have "rest = tail"
      using eq more(1) by (intro spec_ending_unique[OF more.hyps(2) more(4)]) simp
    with eq more show ?thesis using more.IH more.hyps(1) spec_line_unique by blast
  qed
qed

text \<open>There is no syntax error at the transport boundary. Every finite
  source decomposes into normalized lines.\<close>

lemma spec_line_exists:
  assumes "\<forall>c \<in> set xs. point c \<notin> {10,13}"
  shows "\<exists>line. spec_line xs line"
  using assms
proof (induction xs)
  case Nil
  then show ?case by (intro exI[where x="[]"]) simp
next
  case (Cons c cs)
  then obtain line where "spec_line cs line" by auto
  moreover have "spec_character c (if point c = 0 then scalar_of 65533 else c)"
    using Cons.prems by (simp add: spec_character_def)
  ultimately show ?case by (meson list_all2_Cons1)
qed

lemma spec_ending_exists:
  assumes "point c \<in> {10,13}"
  shows "\<exists>e rest. c # cs = e @ rest \<and> spec_ending e rest"
proof (cases "point c = 10")
  case True
  then show ?thesis by (intro exI[where x="[c]"] exI[where x=cs]) (auto intro: spec_ending.lf)
next
  case False
  then have cr: "point c = 13" using assms by simp
  show ?thesis
  proof (cases "\<exists>d ds. cs = d # ds \<and> point d = 10")
    case True
    then obtain d ds where "cs = d # ds" "point d = 10" by blast
    with cr show ?thesis by (intro exI[where x="[c,d]"] exI[where x=ds]) (auto intro: spec_ending.pair)
  next
    case False
    with cr show ?thesis by (intro exI[where x="[c]"] exI[where x=cs]) (auto intro: spec_ending.cr)
  qed
qed

theorem spec_normalize_total: "\<exists>ls. spec_normalize xs ls"
proof (induction xs rule: length_induct)
  case (1 xs)
  let ?p = "\<lambda>c. point c \<notin> {10,13}"
  let ?body = "takeWhile ?p xs"
  have split: "xs = ?body @ dropWhile ?p xs" by simp
  obtain line where body: "spec_line ?body line"
    by (rule spec_line_exists[of "?body", THEN exE]) (auto dest: set_takeWhileD)
  show ?case
  proof (cases "dropWhile ?p xs")
    case Nil
    with split have "xs = ?body" by (simp only: append_Nil2)
    with body have "spec_line xs line" by metis
    then show ?thesis by (cases "xs = []") (auto intro: spec_normalize.intros)
  next
    case (Cons c cs)
    then have "point c \<in> {10,13}" by (simp only: dropWhile_eq_Cons_conv not_not)
    then obtain e rest where eq: "c # cs = e @ rest" and e: "spec_ending e rest"
      using spec_ending_exists by blast
    have src: "xs = ?body @ e @ rest" using Cons split eq by metis
    have "length rest < length xs" using arg_cong[OF src, of length] spec_ending_nonempty[OF e]
      by (cases e) auto
    then obtain lines where "spec_normalize rest lines" using 1 by blast
    then show ?thesis using spec_normalize.more[OF body e] src by metis
  qed
qed

corollary spec_normalize_ex1: "\<exists>!ls. spec_normalize xs ls"
  using spec_normalize_total spec_normalize_unique by blast

text \<open>One scalar per body character, with room for a distinguished end
  token after each line, including a possible unterminated final line.\<close>

theorem spec_normalize_packed_size:
  "spec_normalize xs ls \<Longrightarrow> length (concat ls) + length ls \<le> length xs + 1"
proof (induction rule: spec_normalize.induct)
  case empty
  then show ?case by simp
next
  case (final xs line)
  then show ?case by (simp add: list_all2_lengthD)
next
  case (more xs line e rest lines)
  have "0 < length e" by (simp add: spec_ending_nonempty[OF more.hyps(2)])
  with more.IH list_all2_lengthD[OF more.hyps(1)] show ?case
    by (simp only: concat.simps length_append length_Cons; linarith)
qed

end
