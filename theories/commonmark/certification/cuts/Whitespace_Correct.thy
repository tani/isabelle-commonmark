theory Whitespace_Correct
  imports CommonMark_Grammar.Whitespace CommonMark_Attributes.Reference_Attributes CommonMark_Attributes.Tag_Attributes
begin

section \<open>Machine gaps and line endings against the local scanners\<close>

lemma ws_tail_rd_gap_b: "rd_gap_b xs = ws_tail xs"
  by (induction xs) simp_all

lemma rd_gap_a_eq: "rd_gap_a xs = ws_gap_rest xs"
  by (induction xs) (simp_all add: ws_tail_rd_gap_b)

lemma rd_eol_eq: "rd_eol xs = ws_eol_rest xs"
  by (induction xs) simp_all

lemma point_hx_lf: "point hx_lf = 10"
  by (simp add: hx_lf_def hx_ch_def point_scalar_of scalar_valid_def)

lemma hx_lf_iff: "c = hx_lf \<longleftrightarrow> point c = 10"
  by (simp add: point_inject[symmetric] point_hx_lf)

lemma hx_ows_eq: "hx_ows xs = rd_gap_a xs"
  unfolding hx_ows_def rd_gap_a_eq ws_gap_rest_cases
proof (cases "dropWhile horizontal xs")
  case Nil then show "(case dropWhile horizontal xs of [] \<Rightarrow> []
     | c # r \<Rightarrow> if c = hx_lf then dropWhile horizontal r else c # r) =
    (case dropWhile horizontal xs of [] \<Rightarrow> []
     | c # r \<Rightarrow> if point c = 10 then dropWhile horizontal r else c # r)"
    by (simp only: Nil list.case)
next
  case (Cons c r) then show "(case dropWhile horizontal xs of [] \<Rightarrow> []
     | c # r \<Rightarrow> if c = hx_lf then dropWhile horizontal r else c # r) =
    (case dropWhile horizontal xs of [] \<Rightarrow> []
     | c # r \<Rightarrow> if point c = 10 then dropWhile horizontal r else c # r)"
    by (simp only: Cons list.case hx_lf_iff)
qed

lemma rd_gap_a_split: "ws_gap_pre xs @ rd_gap_a xs = xs"
  by (simp add: rd_gap_a_eq ws_gap_split)

lemma rd_gap_a_length: "length (rd_gap_a xs) \<le> length xs"
  by (simp add: rd_gap_a_eq ws_gap_rest_length)

lemma rd_gap_a_total:
  "length (ws_gap_pre xs) + length (rd_gap_a xs) = length xs"
  by (simp add: rd_gap_a_eq ws_gap_pre_length)

lemma rd_eol_split: "rd_eol xs = Some r \<Longrightarrow> ws_eol_pre xs @ r = xs"
  by (simp add: rd_eol_eq ws_eol_split)

lemma rd_eol_length: "rd_eol xs = Some r \<Longrightarrow> length r \<le> length xs"
  by (simp add: rd_eol_eq ws_eol_rest_length)

lemma shift_gap_rd:
  assumes "i \<noteq> j" "\<And>x. dec (enc x) = x" "s i = map enc xs" "length (s i) + length (s j) \<le> n"
  shows "derives n (shift_gap i j dec) s []
    (s(i := map enc (rd_gap_a xs), j := rev (map enc (ws_gap_pre xs)) @ s j))"
  using shift_gap_derives[where s=s and n=n and i=i and j=j and dec=dec and enc=enc and xs=xs, OF assms]
  by (simp only: rd_gap_a_eq)

lemma gap_probe_rd:
  assumes "i \<noteq> j" "\<And>x. dec (enc x) = x" "s i = map enc xs" "s j = []" "length (s i) \<le> n"
    and "observes n q (s(i := map enc (rd_gap_a xs), j := rev (map enc (ws_gap_pre xs)))) x"
  shows "observes n (gap_probe i j dec q) s x"
proof -
  have q: "observes n q (s(i := map enc (ws_gap_rest xs), j := rev (map enc (ws_gap_pre xs)))) x"
    using assms(6) by (simp only: rd_gap_a_eq)
  show ?thesis by (rule gap_probe_observes[where enc=enc and xs=xs, OF assms(1-5) q])
qed

lemma eol_probe_rd:
  assumes "i \<noteq> j" "\<And>x. dec (enc x) = x" "s i = map enc xs" "s j = []" "length (s i) \<le> n"
  shows "observes n (eol_probe i j dec) s (rd_eol xs \<noteq> None)"
  using eol_probe_observes[where enc=enc and xs=xs, OF assms] by (simp only: rd_eol_eq)

lemma eol_move_rd:
  assumes "i \<noteq> j" "\<And>x. dec (enc x) = x" "s i = map enc xs" "length (s i) + length (s j) \<le> n"
    "rd_eol xs = Some r"
  shows "derives n (eol_move i j dec) s []
    (s(i := map enc r, j := rev (map enc (ws_eol_pre xs)) @ s j))"
  by (rule eol_move_derives[where enc=enc and xs=xs, OF assms(1-4) assms(5)[unfolded rd_eol_eq]])

end
