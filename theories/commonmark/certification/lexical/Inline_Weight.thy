theory Inline_Weight
  imports CommonMark_Attributes.Inline_Attributes CommonMark_Lookahead.Reference_Scan_Bounds
begin

section \<open>Accounting for links without charging a target at every use\<close>

text \<open>These weights are proof measures, not executable choices. For a
  named target we charge a fixed key allowance to the link node rather
  than the length of a destination stored in the definition table.\<close>

definition local_cost :: "target \<Rightarrow> nat" where
  "local_cost t = length (destination t) + title_cost (link_title t)"

definition keyed :: "references \<Rightarrow> target \<Rightarrow> bool" where
  "keyed rs t \<longleftrightarrow> (\<exists>k. length k \<le> 2997 \<and> find_target rs k = Some t)"

definition target_cost :: "references \<Rightarrow> target \<Rightarrow> nat" where
  "target_cost rs t = (if keyed rs t then 0 else local_cost t)"

lemma target_cost_le: "target_cost rs t \<le> local_cost t" by (simp add: target_cost_def)

primrec iw :: "references \<Rightarrow> inline \<Rightarrow> nat" and iw_list :: "references \<Rightarrow> inline list \<Rightarrow> nat" where
  "iw rs (Text s) = length s"
| "iw rs SoftBreak = 1"
| "iw rs HardBreak = 1"
| "iw rs (CodeSpan s) = 1 + length s"
| "iw rs (RawInline s) = 1 + length s"
| "iw rs (Emphasis xs) = 1 + iw_list rs xs"
| "iw rs (Strong xs) = 1 + iw_list rs xs"
| "iw rs (Link t xs) = 1 + target_cost rs t + iw_list rs xs"
| "iw rs (Image t xs) = 1 + target_cost rs t + iw_list rs xs"
| "iw_list rs [] = 0"
| "iw_list rs (x # xs) = iw rs x + iw_list rs xs"

lemma iw_list_sum: "iw_list rs xs = sum_list (map (iw rs) xs)" by (induction xs) simp_all
lemma iw_append [simp]: "iw_list rs (xs @ ys) = iw_list rs xs + iw_list rs ys"
  by (simp add: iw_list_sum)
lemma iw_rev [simp]: "iw_list rs (rev xs) = iw_list rs xs" by (induction xs) (simp_all add: add.commute)

fun pw :: "references \<Rightarrow> piece \<Rightarrow> nat" where
  "pw rs (Node x) = iw rs x"
| "pw rs (Delims d n co cc) = n"

definition pw_list :: "references \<Rightarrow> piece list \<Rightarrow> nat" where
  "pw_list rs ps = sum_list (map (pw rs) ps)"

lemma pw_list_simps [simp]:
  "pw_list rs [] = 0" "pw_list rs (p # ps) = pw rs p + pw_list rs ps"
  "pw_list rs (ps @ qs) = pw_list rs ps + pw_list rs qs" "pw_list rs (rev ps) = pw_list rs ps"
  by (simp_all add: pw_list_def) (induction ps; simp add: add.commute)

end
