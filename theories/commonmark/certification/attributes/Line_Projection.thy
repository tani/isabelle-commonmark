theory Line_Projection
  imports CommonMark_Grammar.Line_Tokens
begin

section \<open>Grouping the tokens synthesized by the lexical production\<close>

text \<open>The proof of the block invariant uses a list of lines. Recover it
  from the grammar's tokens by cutting at each explicit end marker. The
  buffer is reversed so prefix lemmas also work for unfinished lines.\<close>

rtg_cases token_lines :: "source \<Rightarrow> line_token list \<Rightarrow> source list" where \<open>
  token_lines(buf, []) ::= []
| token_lines(buf, UnitChar c # ts) ::= token_lines (c # buf) ts
| token_lines(buf, LineEnd # ts) ::= rev buf # token_lines [] ts
\<close>

lemma token_lines_inverse:
  assumes "m \<noteq> InLine \<Longrightarrow> buf = []"
  shows "tokens_of_lines (token_lines buf (line_scan m cs)) = map UnitChar (rev buf) @ line_scan m cs"
  using assms
proof (induction cs arbitrary: buf m)
  case Nil then show ?case by (cases m) (simp_all add: scan_end_def)
next
  case (Cons c cs)
  have unit: "tokens_of_lines (token_lines (scan_char c # u) (line_scan InLine cs)) =
      map UnitChar (rev u) @ UnitChar (scan_char c) # line_scan InLine cs" for u
    using Cons.IH[where buf="scan_char c # u" and m=InLine] by simp
  then show ?case using Cons.prems
    by (cases m; auto simp: scan_out_def scan_next_def unit Cons.IH split: if_splits)
qed

rtg_attribute scan_lines :: "source \<Rightarrow> source \<Rightarrow> source list \<Rightarrow> source list" where \<open>
  ScanLines(cs, buf, acc) ::=
    rev acc @ token_lines buf (line_scan (if buf = [] then AtStart else InLine) cs)
\<close>

rtg_attribute normalize :: "source \<Rightarrow> source list" where \<open>
  Normalize(xs) ::= scan_lines xs [] []
\<close>

theorem line_tokens_normalize: "line_tokens xs = tokens_of_lines (normalize xs)"
  by (simp add: line_tokens_def normalize_def scan_lines_def token_lines_inverse)

subsection \<open>Projection equations for concrete input families\<close>

rtg_attribute after_cr :: "source \<Rightarrow> source" where \<open>
  AfterCr(xs) ::=
    match(xs) {
      [] => []
    | y # ys =>
        choose {
          point y = 10 => ys
        | _ => xs
        }
    }
\<close>

lemma line_after_cr: "line_scan AfterCR cs = line_scan AtStart (after_cr cs)"
  by (cases cs) (auto simp: after_cr_def scan_end_def scan_next_def scan_out_def split: if_splits)

lemma scan_lines_simps [simp]:
  "scan_lines [] buf acc = rev (if buf = [] then acc else rev buf # acc)"
  "scan_lines (c # cs) buf acc =
    (if point c = 13 then scan_lines (after_cr cs) [] (rev buf # acc)
     else if point c = 10 then scan_lines cs [] (rev buf # acc)
     else scan_lines cs ((if point c = 0 then scalar_of 65533 else c) # buf) acc)"
  by (simp_all add: scan_lines_def scan_end_def scan_out_def scan_next_def scan_char_def line_after_cr split: if_splits)

end
