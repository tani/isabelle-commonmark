theory Match_Normalize
  imports CommonMark_Spec.Spec_Normalize CommonMark_Convert.Convert_Normalize
begin

section \<open>Line scanner correspondence\<close>

lemma scan_line_body:
  "spec_line xs line \<Longrightarrow> scan_lines (xs @ tail) buf acc = scan_lines tail (rev line @ buf) acc"
  by (induction arbitrary: buf rule: list_all2_induct) (auto simp: spec_character_def)

lemma scan_line_ending:
  "spec_ending e rest \<Longrightarrow> scan_lines (e @ rest) buf acc = scan_lines rest [] (rev buf # acc)"
proof (induction rule: spec_ending.induct)
  case (cr c rest)
  then show ?case by (cases rest) (auto simp: after_cr_def)
qed (simp_all add: after_cr_def)

text \<open>At a line boundary the reversed output buffer is an arbitrary prefix
  of complete lines. The specification determines the remaining suffix.\<close>

lemma scan_lines_complete:
  "spec_normalize xs ls \<Longrightarrow> scan_lines xs [] acc = rev acc @ ls"
proof (induction arbitrary: acc rule: spec_normalize.induct)
  case empty
  then show ?case by simp
next
  case (final xs line)
  have "line \<noteq> []" using final.hyps list_all2_lengthD by fastforce
  with scan_line_body[OF final.hyps(2), of "[]" "[]" acc] show ?case by simp
next
  case (more xs line e rest lines)
  then show ?case
    by (simp only: scan_line_body[OF more.hyps(1)] scan_line_ending[OF more.hyps(2)] more.IH) simp
qed

theorem normalize_agreement: "spec_normalize xs ls \<longleftrightarrow> normalize xs = ls"
proof -
  obtain ms where n: "spec_normalize xs ms" using spec_normalize_total by blast
  then have "normalize xs = ms" by (simp add: normalize_def scan_lines_complete)
  with n show ?thesis using spec_normalize_unique by blast
qed

corollary normalize_bound:
  "length (concat (normalize xs)) + length (normalize xs) \<le> length xs + 1"
  by (rule spec_normalize_packed_size) (simp add: normalize_agreement)

end
