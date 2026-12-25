theory Setext_Underline_Correct
  imports CommonMark_Grammar.Setext_Underline CommonMark_Frames.Thematic_Break_Correct CommonMark_Frames.Indentation_Correct
begin

lemma underline_candidate_observes:
  assumes ij: "i \<noteq> j" and ih: "i \<noteq> h" and jh: "j \<noteq> h"
    and empty: "s j = []" "s h = []"
    and input: "s i = map enc xs" and dec: "\<And>c. dec (enc c) = c"
    and cap: "length xs \<le> n"
  shows "observes n (Setext_Underline.underline_probe i j h dec col) s
    (if \<not> bc_blank xs \<and> bc_ind (col,xs) \<le> 3 then bc_underline (bc_rest (col,xs)) else None)"
proof -
  have room: "length (s i) \<le> n" using input cap by simp
  have ind: "observes n (indent_probe i dec col 4) s (min 4 (bc_lead col xs))"
    by (rule observesI, rule indent_probe_bc_lead_derives[where enc=enc and xs=xs]) (rule room, rule dec, rule input, assumption)
  let ?p = "\<lambda>x. tape_horizontal (dec x)"
  let ?u = "s(i := dropWhile ?p (s i), j := rev (takeWhile ?p (s i)))"
  have src: "?u i = map enc (dropWhile horizontal xs)"
    using ij input dec by (simp add: dropWhile_map o_def)
  have scratch: "?u h = []" using ih jh empty by simp
  have len: "length (?u i) \<le> n" using cap length_dropWhile_le[of horizontal xs] by (simp only: src length_map; linarith)
  have sub: "observes n (Thematic_Break.underline_probe i h dec) ?u
      (bc_underline (dropWhile horizontal xs))"
    by (rule observesI, rule underline_probe_agrees[OF ih scratch src len dec]) assumption
  have past: "observes n (past_run i j ?p (Thematic_Break.underline_probe i h dec)) s
      (bc_underline (dropWhile horizontal xs))"
    by (rule past_run_observes[OF ij empty(1) room sub])
  have blank: "bc_blank xs \<Longrightarrow> bc_underline (dropWhile horizontal xs) = None"
  proof -
    assume "bc_blank xs"
    then have "dropWhile horizontal xs = []"
      by (simp add: bc_blank_def list_all_iff)
    then show ?thesis by (subst \<open>dropWhile horizontal xs = []\<close>) (simp only: bc_underline_def list.case)
  qed
  have eq: "(if min 4 (bc_lead col xs) \<le> 3 then bc_underline (dropWhile horizontal xs) else None) =
      (if \<not> bc_blank xs \<and> bc_ind (col,xs) \<le> 3 then bc_underline (bc_rest (col,xs)) else None)"
    using blank by (auto simp: bc_ind_def bc_rest_def min_def)
  show ?thesis unfolding Setext_Underline.underline_probe_def
    apply (rule eq[THEN subst])
    apply (rule ask_then_observes[OF ind])
    using past by (auto intro: immediate)
qed

lemma underline_candidate_range:
  "bc_underline xs = None \<or> bc_underline xs = Some 1 \<or> bc_underline xs = Some 2"
  by (cases xs) (auto simp: bc_underline_def split: if_splits)

lemma underline_guarded_range:
  "(if \<not> bc_blank xs \<and> bc_ind (col,xs) \<le> 3 then bc_underline (bc_rest (col,xs)) else None) \<in> {None, Some 1, Some 2}"
  using underline_candidate_range[of "bc_rest (col,xs)"] by auto

end
