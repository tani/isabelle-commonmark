theory Tape_Line_Agreement
  imports CommonMark_Tape.Tape_Run CommonMark_Convert.Convert_Normalize
begin

section \<open>Raw scalar scanner correspondence\<close>

lemma line_after_cr: "line_scan AfterCR cs = line_scan AtStart (after_cr cs)"
  by (cases cs) (auto simp: after_cr_def scan_end_def scan_next_def scan_out_def split: if_splits)

lemma line_scan_commit:
  assumes "m = (if buf = [] then AtStart else InLine)"
  shows "tokens_of_lines (scan_lines cs buf acc) =
      tokens_of_lines (rev acc) @ map UnitChar (rev buf) @ line_scan m cs"
  using assms
proof (induction cs buf acc arbitrary: m rule: scan_lines.induct)
  case (1 buf acc)
  then show ?case by (cases buf)
    (simp_all add: tokens_of_lines_def scan_end_def)
next
  case (2 c cs buf acc)
  have tok: "tokens_of_lines (rev acc @ [rev buf]) =
      tokens_of_lines (rev acc) @ map UnitChar (rev buf) @ [LineEnd]"
    by (simp add: tokens_of_lines_def)
  have mode: "m \<noteq> AfterCR" using "2.prems" by simp
  show ?case
  proof (cases "point c = 13")
    case True
    from "2.IH"(1)[OF True, of AtStart] True show ?thesis
      by (simp add: scan_next_def scan_out_def line_after_cr tok)
  next
    case cr: False
    show ?thesis
    proof (cases "point c = 10")
      case True
      from "2.IH"(2)[OF cr True, of AtStart] cr True mode show ?thesis
        by (simp add: scan_out_def scan_next_def tok)
    next
      case False
      from "2.IH"(3)[OF cr False, of InLine] cr False show ?thesis
        by (simp add: scan_out_def scan_next_def scan_char_def)
    qed
  qed
qed

theorem line_tokens_normalize: "line_tokens xs = tokens_of_lines (normalize xs)"
  using line_scan_commit[of AtStart "[]" xs "[]"] by (simp add: line_tokens_def normalize_def)

end
