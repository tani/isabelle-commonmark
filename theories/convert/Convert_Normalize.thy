theory Convert_Normalize
  imports CommonMark_Base.Vocabulary
begin

section \<open>Single-pass line scanner\<close>

text \<open>The current line and the completed lines are accumulated in reverse.
  Only CR can consume a second scalar. A trailing terminator commits the
  current line immediately, so an empty buffer at EOF creates no new line.\<close>

definition after_cr :: "source \<Rightarrow> source" where
  "after_cr xs = (case xs of [] \<Rightarrow> [] | y # ys \<Rightarrow> if point y = 10 then ys else xs)"

lemma after_cr_length: "length (after_cr xs) \<le> length xs"
  by (cases xs) (simp_all add: after_cr_def)

function scan_lines :: "source \<Rightarrow> source \<Rightarrow> source list \<Rightarrow> source list" where
  "scan_lines [] buf acc = rev (if buf = [] then acc else rev buf # acc)"
| "scan_lines (c # cs) buf acc =
    (if point c = 13 then scan_lines (after_cr cs) [] (rev buf # acc)
     else if point c = 10 then scan_lines cs [] (rev buf # acc)
     else scan_lines cs ((if point c = 0 then scalar_of 65533 else c) # buf) acc)"
  by pat_completeness auto
termination
  by (relation "measure (\<lambda>(cs,buf,acc). length cs)") (auto intro: le_imp_less_Suc after_cr_length)

definition normalize :: "source \<Rightarrow> source list" where
  "normalize xs = scan_lines xs [] []"

end
