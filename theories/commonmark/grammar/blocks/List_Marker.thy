theory List_Marker
  imports RTG.RTG_Syntax Lookahead_Window
begin

rtg_token marker_value :: "source \<Rightarrow> nat" where
  "marker_value ds" ::=
    "foldl (\<lambda>n c. 10 * n + (point c - 48)) 0 ds"
rtg_end

rtg_token marker_result :: "source \<Rightarrow> (bool \<times> scalar \<times> nat \<times> nat \<times> bool) option" where
  "marker_result xs" ::=
    "(case xs of [] \<Rightarrow> None | c # r \<Rightarrow>
    if point c = (ASCII ''-'') \<or> point c = (ASCII ''+'') \<or> point c = (ASCII ''*'') then
      Some (False, c, 0, 1, r = [] \<or> horizontal (hd r))
    else let ds = takeWhile ascii_digit xs; n = length ds in
      if 1 \<le> n \<and> n \<le> 9 then
        (case drop n xs of [] \<Rightarrow> None | d # after \<Rightarrow>
          if point d = (ASCII ''.'') \<or> point d = (ASCII '')'') then
            Some (True, d, marker_value ds, Suc n, after = [] \<or> horizontal (hd after))
          else None)
      else None)"
rtg_end

rtg_fragment marker_probe :: "'i \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow>
    ((bool \<times> scalar \<times> nat \<times> nat \<times> bool) option \<Rightarrow> ('i,'a,scalar) phrase) \<Rightarrow> ('i,'a,scalar) phrase" where
  "marker_probe i dec k" ::=
    bind_top "window i 11" "xs" (\<open>k (marker_result (map dec xs))\<close>)
  rtg_end

lemma marker_probe_derives:
  assumes "length (s i) \<le> n" "s i = map enc xs"
    "\<And>x. dec (enc x) = x"
    "derives n (k (marker_result (take 11 xs))) s out t"
  shows "derives n (marker_probe i dec k) s out t"
  unfolding marker_probe_def
  by (rule window_derives) (use assms in \<open>simp_all add: take_map o_def\<close>)

lemma marker_width:
  "marker_result xs = Some (ord, c, v, w, follow) \<Longrightarrow> 0 < w \<and> w \<le> 10"
  by (cases xs) (auto simp: marker_result_def Let_def split: list.splits if_splits)


end
