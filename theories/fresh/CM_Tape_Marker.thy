theory CM_Tape_Marker
  imports CM_Tape_Window CM_Vocabulary
begin

definition marker_value :: "source \<Rightarrow> nat" where
  "marker_value ds = foldl (\<lambda>n c. 10 * n + (point c - 48)) 0 ds"

definition marker_result :: "source \<Rightarrow> (bool \<times> scalar \<times> nat \<times> nat \<times> bool) option" where
  "marker_result xs = (case xs of [] \<Rightarrow> None | c # r \<Rightarrow>
    if point c = 45 \<or> point c = 43 \<or> point c = 42 then
      Some (False, c, 0, 1, r = [] \<or> horizontal (hd r))
    else let ds = takeWhile ascii_digit xs; n = length ds in
      if 1 \<le> n \<and> n \<le> 9 then
        (case drop n xs of [] \<Rightarrow> None | d # after \<Rightarrow>
          if point d = 46 \<or> point d = 41 then
            Some (True, d, marker_value ds, Suc n, after = [] \<or> horizontal (hd after))
          else None)
      else None)"

definition marker_probe :: "'i \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow>
    ((bool \<times> scalar \<times> nat \<times> nat \<times> bool) option \<Rightarrow> ('i,'a) script) \<Rightarrow> ('i,'a) script" where
  "marker_probe i dec k = window i 11 (\<lambda>xs. k (marker_result (map dec xs)))"

lemma marker_probe_runs:
  assumes "length (s i) \<le> n" "s i = map enc xs"
    "\<And>x. dec (enc x) = x"
    "runs n (k (marker_result (take 11 xs))) s out t"
  shows "runs n (marker_probe i dec k) s out t"
  unfolding marker_probe_def
  by (rule window_runs) (use assms in \<open>simp_all add: take_map o_def\<close>)

lemma marker_width:
  "marker_result xs = Some (ord, c, v, w, follow) \<Longrightarrow> 0 < w \<and> w \<le> 10"
  by (cases xs) (auto simp: marker_result_def Let_def split: list.splits if_splits)


end
