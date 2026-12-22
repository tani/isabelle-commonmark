theory URI
  imports Thematic
begin

section \<open>URI autolink probe\<close>

definition uri_scheme_ch :: "scalar \<Rightarrow> bool" where
  "uri_scheme_ch c = (ascii_alnum c \<or> c = scalar_of 43 \<or> c = scalar_of 46 \<or> c = scalar_of 45)"

definition uri_body_ch :: "scalar \<Rightarrow> bool" where
  "uri_body_ch c = (\<not> ascii_control c \<and> c \<noteq> scalar_of 32 \<and> c \<noteq> scalar_of 60 \<and> c \<noteq> scalar_of 62)"

definition uri_prefix :: "scalar list \<Rightarrow> bool" where
  "uri_prefix xs = ((xs \<noteq> [] \<and> ascii_alpha (hd xs)) \<and>
    2 \<le> length (takeWhile uri_scheme_ch xs) \<and>
    length (takeWhile uri_scheme_ch xs) \<le> 32 \<and>
    (dropWhile uri_scheme_ch xs \<noteq> [] \<and> hd (dropWhile uri_scheme_ch xs) = scalar_of 58))"

definition uri_probe :: "'i \<Rightarrow> 'i \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow> (bool \<Rightarrow> ('i,'a,scalar) phrase) \<Rightarrow> ('i,'a,scalar) phrase" where
  "uri_probe i j dec k = window i 34 (\<lambda>w.
    scan_probe i j (\<lambda>a. uri_body_ch (dec a))
      (\<lambda>v. k (uri_prefix (map dec w) \<and> map_option dec v = Some (scalar_of 62))))"

lemma uri_probe_derives:
  assumes "i \<noteq> j" "s j = []" "length (s i) \<le> n"
    "derives n (k (uri_prefix (map dec (take 34 (s i))) \<and>
       map_option dec (case dropWhile (\<lambda>a. uri_body_ch (dec a)) (s i) of [] \<Rightarrow> None | a # _ \<Rightarrow> Some a) = Some (scalar_of 62))) s out t"
  shows "derives n (uri_probe i j dec k) s out t"
  unfolding uri_probe_def
  apply (rule window_derives)
   apply (rule assms(3))
  apply (rule scan_probe_derives)
     apply (rule assms(1))
    apply (rule assms(2))
   apply (rule assms(3))
  using assms(4) .

end
