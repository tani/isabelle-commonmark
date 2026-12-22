theory Tokens
  imports CM_Syntax.Vocabulary RTG.RTG_Syntax
begin

section \<open>Normalization and line-boundary pass\<close>

text \<open>The lexical rules turn raw scalars into line tokens. Every line, including a final
  line without terminator, ends in an explicit line-end token. LF, CR and CRLF
  are one boundary each; NUL becomes the replacement character; EOF after a
  terminator creates no extra line. Only the previous scalar's kind is
  remembered (three modes), never data.\<close>

datatype line_token = UnitChar scalar | LineEnd

instantiation line_token :: finite
begin
instance
proof
  have "(UNIV :: line_token set) = insert LineEnd (range UnitChar)"
    by (rule set_eqI) (case_tac x; auto)
  moreover have "finite (range UnitChar)" by simp
  ultimately show "finite (UNIV :: line_token set)"
    by (metis finite.insertI)
qed
end

datatype scan_mode = AtStart | InLine | AfterCR

text \<open>Pure specification of the scan, one scalar per step.\<close>

rtg_token scan_char :: "scalar \<Rightarrow> scalar" where
  "scan_char c" ::=
    "(if point c = 0 then scalar_of 65533 else c)"
rtg_end

rtg_render scan_out :: "scan_mode \<Rightarrow> scalar \<Rightarrow> line_token option" where
  "scan_out m c" ::=
    "(if point c = 10 then (if m = AfterCR then None else Some LineEnd)
      else if point c = 13 then Some LineEnd
      else Some (UnitChar (scan_char c)))"
rtg_end

rtg_token scan_next :: "scan_mode \<Rightarrow> scalar \<Rightarrow> scan_mode" where
  "scan_next m c" ::=
    "(if point c = 10 then AtStart else if point c = 13 then AfterCR else InLine)"
rtg_end

rtg_render scan_end :: "scan_mode \<Rightarrow> line_token option" where
  "scan_end m" ::=
    "(if m = InLine then Some LineEnd else None)"
rtg_end

rtg_render opt_list :: "'a option \<Rightarrow> 'a list" where
  "opt_list x" ::=
    "(case x of None \<Rightarrow> [] | Some y \<Rightarrow> [y])"
rtg_end

lemma opt_list_simps [simp]: "opt_list None = []" "opt_list (Some y) = [y]"
  by (simp_all add: opt_list_def)

lemma length_opt_list: "length (opt_list x) \<le> 1"
  by (cases x) simp_all

fun line_scan :: "scan_mode \<Rightarrow> source \<Rightarrow> line_token list" where
  "line_scan m [] = opt_list (scan_end m)"
| "line_scan m (c # cs) = opt_list (scan_out m c) @ line_scan (scan_next m c) cs"

rtg_render line_tokens :: "source \<Rightarrow> line_token list" where
  "line_tokens xs" ::=
    "line_scan AtStart xs"
rtg_end

lemma line_scan_lf:
  "point c = 10 \<Longrightarrow> line_scan m (c # cs) =
    (if m = AfterCR then [] else [LineEnd]) @ line_scan AtStart cs"
  by (simp add: scan_out_def scan_next_def)

lemma line_scan_cr:
  "point c = 13 \<Longrightarrow> line_scan m (c # cs) = LineEnd # line_scan AfterCR cs"
  by (simp add: scan_out_def scan_next_def)

lemma line_scan_unit:
  "\<lbrakk>point c \<noteq> 10; point c \<noteq> 13\<rbrakk> \<Longrightarrow>
   line_scan m (c # cs) = UnitChar (scan_char c) # line_scan InLine cs"
  by (simp add: scan_out_def scan_next_def)

lemma line_scan_eof [simp]:
  "line_scan AtStart [] = []" "line_scan AfterCR [] = []"
  "line_scan InLine [] = [LineEnd]"
  by (simp_all add: scan_end_def)

lemma scan_char_nul: "point c = 0 \<Longrightarrow> scan_char c = scalar_of 65533"
  by (simp add: scan_char_def)

lemma line_tokens_empty [simp]: "line_tokens [] = []"
  by (simp add: line_tokens_def scan_end_def)

lemma line_scan_length: "length (line_scan m ys) \<le> length ys + 1"
proof (induction ys arbitrary: m)
  case Nil
  show ?case using length_opt_list[of "scan_end m"] by simp
next
  case (Cons c cs)
  have "length (opt_list (scan_out m c)) \<le> 1" by (rule length_opt_list)
  moreover have "length (line_scan (scan_next m c) cs) \<le> length cs + 1" by (rule Cons.IH)
  ultimately show ?case by simp
qed

theorem line_tokens_length: "length (line_tokens xs) \<le> length xs + 1"
  unfolding line_tokens_def by (rule line_scan_length)

subsection \<open>Structure of the token stream\<close>

rtg_render tokens_of_lines :: "source list \<Rightarrow> line_token list" where
  "tokens_of_lines ls" ::=
    "concat (map (\<lambda>l. map UnitChar l @ [LineEnd]) ls)"
rtg_end

lemma tokens_of_lines_simps [simp]:
  "tokens_of_lines [] = []"
  "tokens_of_lines (l # ls) = map UnitChar l @ LineEnd # tokens_of_lines ls"
  by (simp_all add: tokens_of_lines_def)

rtg_predicate clean_line :: "source \<Rightarrow> bool" where
  "clean_line l" ::=
    "(\<forall>c\<in>set l. point c \<noteq> 0 \<and> point c \<noteq> 10 \<and> point c \<noteq> 13)"
rtg_end

lemma point_scan_char: "point (scan_char c) = (if point c = 0 then 65533 else point c)"
  by (simp add: scan_char_def point_scalar_of scalar_valid_def)

lemma line_scan_clean:
  "UnitChar c \<in> set (line_scan m xs) \<Longrightarrow>
    point c \<noteq> 0 \<and> point c \<noteq> 10 \<and> point c \<noteq> 13"
  by (induction xs arbitrary: m)
     (auto simp: scan_end_def scan_out_def opt_list_def point_scan_char
       split: if_splits)

theorem line_tokens_clean:
  "UnitChar c \<in> set (line_tokens xs) \<Longrightarrow>
    point c \<noteq> 0 \<and> point c \<noteq> 10 \<and> point c \<noteq> 13"
  unfolding line_tokens_def by (rule line_scan_clean)

end
