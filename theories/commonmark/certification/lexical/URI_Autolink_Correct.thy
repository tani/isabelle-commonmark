theory URI_Autolink_Correct
  imports CommonMark_Grammar.URI_Autolink CommonMark_Attributes.Inline_Attributes
begin

lemma uri_character_agreement:
  "uri_scheme_ch = cvi_scheme_ch" "uri_body_ch = cvi_uri_ch"
  by (auto simp: fun_eq_iff uri_scheme_ch_def uri_body_ch_def cvi_scheme_ch_def
      cvi_uri_ch_def cvi_plus_def cvi_dot_def cvi_hyphen_def cvi_sp_def cvi_lt_def cvi_gt_def)

lemma uri_takeWhile_take:
  "takeWhile P (take n xs) = take n (takeWhile P xs)"
  proof (induction xs arbitrary: n)
  case Nil then show ?case by simp
next
  case (Cons a xs) then show ?case by (cases n) auto
qed

lemma uri_dropWhile_take:
  "dropWhile P (take n xs) = take (n - length (takeWhile P xs)) (dropWhile P xs)"
  proof (induction xs arbitrary: n)
  case Nil then show ?case by simp
next
  case (Cons a xs) then show ?case by (cases n) auto
qed

lemma uri_prefix_take:
  "uri_prefix (take 34 xs) = uri_prefix xs"
  unfolding uri_prefix_def
  by (cases xs) (auto simp: uri_takeWhile_take uri_dropWhile_take split: list.splits)

lemma uri_scheme_body: "uri_scheme_ch c \<Longrightarrow> uri_body_ch c"
  unfolding uri_scheme_ch_def uri_body_ch_def ascii_alnum_def ascii_alpha_def
    ascii_digit_def ascii_control_def
  by (auto simp: point_scalar_of scalar_valid_def)

lemma uri_colon_body: "uri_body_ch (scalar_of 58)"
  by (simp add: uri_body_ch_def ascii_control_def point_scalar_of scalar_valid_def)

lemma uri_gt_not_body: "\<not> uri_body_ch (scalar_of 62)"
  by (simp add: uri_body_ch_def)

lemma uri_takeWhile_nested:
  assumes "\<And>x. P x \<Longrightarrow> Q x"
  shows "takeWhile P (takeWhile Q xs) = takeWhile P xs"
  using assms by (induction xs) auto

lemma uri_dropWhile_nested:
  assumes "\<And>x. P x \<Longrightarrow> Q x"
  shows "dropWhile P (takeWhile Q xs) = takeWhile Q (dropWhile P xs)"
  using assms by (induction xs) auto

lemma uri_takeWhile_head:
  assumes "Q c"
  shows "(takeWhile Q xs \<noteq> [] \<and> hd (takeWhile Q xs) = c) = (xs \<noteq> [] \<and> hd xs = c)"
  using assms by (cases xs) auto

lemma uri_alpha_body: "ascii_alpha c \<Longrightarrow> uri_body_ch c"
  by (rule uri_scheme_body) (simp add: uri_scheme_ch_def ascii_alnum_def)

lemma uri_alpha_head:
  "(takeWhile uri_body_ch xs \<noteq> [] \<and> ascii_alpha (hd (takeWhile uri_body_ch xs))) =
   (xs \<noteq> [] \<and> ascii_alpha (hd xs))"
  by (cases xs) (auto dest: uri_alpha_body)

lemma uri_prefix_body:
  "uri_prefix (takeWhile uri_body_ch xs) = uri_prefix xs"
  unfolding uri_prefix_def
  by (simp only: uri_takeWhile_nested[OF uri_scheme_body]
      uri_dropWhile_nested[OF uri_scheme_body] uri_takeWhile_head[where Q=uri_body_ch and c="scalar_of 58", OF uri_colon_body] uri_alpha_head)

lemma uri_scheme_all:
  "list_all uri_body_ch (takeWhile uri_scheme_ch xs)"
  by (induction xs) (auto dest: uri_scheme_body)

lemma uri_valid_body:
  "(uri_prefix xs \<and> list_all uri_body_ch xs) = cvi_is_uri xs"
proof -
  have all: "list_all uri_body_ch xs = list_all uri_body_ch (dropWhile uri_scheme_ch xs)"
    using uri_scheme_all[of xs] takeWhile_dropWhile_id[of uri_scheme_ch xs]
    by (metis list_all_append)
  show ?thesis
    unfolding uri_prefix_def cvi_is_uri_def uri_character_agreement[symmetric] cvi_colon_def
    using all uri_colon_body
    by (cases xs; cases "dropWhile uri_scheme_ch xs") auto
qed

lemma uri_scan_closer:
  "(case dropWhile uri_body_ch xs of [] \<Rightarrow> None | x # _ \<Rightarrow> Some x) = Some (scalar_of 62) \<longleftrightarrow>
   (dropWhile (\<lambda>x. x \<noteq> scalar_of 62) xs \<noteq> [] \<and>
    list_all uri_body_ch (takeWhile (\<lambda>x. x \<noteq> scalar_of 62) xs))"
  by (induction xs) (auto simp: uri_gt_not_body split: list.splits)

lemma uri_scan_body:
  assumes "(case dropWhile uri_body_ch xs of [] \<Rightarrow> None | x # _ \<Rightarrow> Some x) = Some (scalar_of 62)"
  shows "takeWhile uri_body_ch xs = takeWhile (\<lambda>x. x \<noteq> scalar_of 62) xs"
  using assms by (induction xs) (auto simp: uri_gt_not_body split: list.splits)

lemma uri_probe_pure_agreement:
  "(uri_prefix (take 34 xs) \<and>
    (case dropWhile uri_body_ch xs of [] \<Rightarrow> None | x # _ \<Rightarrow> Some x) = Some (scalar_of 62)) =
   (dropWhile (\<lambda>x. x \<noteq> cvi_gt) xs \<noteq> [] \<and> cvi_is_uri (takeWhile (\<lambda>x. x \<noteq> cvi_gt) xs))"
proof -
  let ?body = "takeWhile (\<lambda>x. x \<noteq> scalar_of 62) xs"
  let ?seen = "(case dropWhile uri_body_ch xs of [] \<Rightarrow> None | x # _ \<Rightarrow> Some x) = Some (scalar_of 62)"
  have "?seen \<Longrightarrow> uri_prefix xs = uri_prefix ?body"
    using uri_prefix_body[of xs] uri_scan_body[of xs] by metis
  moreover have "dropWhile (\<lambda>x. x \<noteq> scalar_of 62) xs \<noteq> [] \<and> list_all uri_body_ch ?body \<Longrightarrow>
      uri_prefix xs = uri_prefix ?body"
    using uri_prefix_body[of xs] uri_scan_body[of xs] uri_scan_closer[of xs] by metis
  ultimately show ?thesis
    using uri_scan_closer[of xs] uri_valid_body[of ?body]
    by (auto simp: uri_prefix_take cvi_gt_def)
qed

lemma uri_map_scan:
  "map_option dec (case dropWhile (\<lambda>a. uri_body_ch (dec a)) xs of [] \<Rightarrow> None | a # _ \<Rightarrow> Some a) =
   (case dropWhile uri_body_ch (map dec xs) of [] \<Rightarrow> None | a # _ \<Rightarrow> Some a)"
  by (induction xs) auto

theorem uri_probe_attribute_derives:
  assumes "i \<noteq> j" "s j = []" "length (s i) \<le> n" "s i = map enc xs"
    "\<And>c. dec (enc c) = c"
    "derives n (k (dropWhile (\<lambda>x. x \<noteq> cvi_gt) xs \<noteq> [] \<and>
       cvi_is_uri (takeWhile (\<lambda>x. x \<noteq> cvi_gt) xs))) s out t"
  shows "derives n (uri_probe i j dec k) s out t"
proof (rule uri_probe_derives[OF assms(1-3)])
  have decoded: "map dec (s i) = xs" using assms(4,5) by (simp add: o_def)
  have win: "map dec (take 34 (s i)) = take 34 xs" using decoded by (metis take_map)
  show "derives n (k (uri_prefix (map dec (take 34 (s i))) \<and>
       map_option dec (case dropWhile (\<lambda>a. uri_body_ch (dec a)) (s i) of [] \<Rightarrow> None | a # _ \<Rightarrow> Some a) = Some (scalar_of 62))) s out t"
    using assms(6) uri_probe_pure_agreement[of xs] decoded win
    by (simp add: uri_map_scan)
qed

lemma uri_probe_autolink:
  assumes "uri_prefix (take 34 xs) \<and>
    (case dropWhile uri_body_ch xs of [] \<Rightarrow> None | x # _ \<Rightarrow> Some x) = Some (scalar_of 62)"
  obtains rest where
    "dropWhile (\<lambda>x. x \<noteq> cvi_gt) xs = cvi_gt # rest"
    "cvi_is_uri (takeWhile (\<lambda>x. x \<noteq> cvi_gt) xs)"
    "cvi_autolink (cvi_lt # xs) =
      Some (takeWhile (\<lambda>x. x \<noteq> cvi_gt) xs, takeWhile (\<lambda>x. x \<noteq> cvi_gt) xs, rest)"
proof -
  from assms uri_probe_pure_agreement[of xs]
  have present: "dropWhile (\<lambda>x. x \<noteq> cvi_gt) xs \<noteq> []"
    and valid: "cvi_is_uri (takeWhile (\<lambda>x. x \<noteq> cvi_gt) xs)" by auto
  then obtain d rest where drop: "dropWhile (\<lambda>x. x \<noteq> cvi_gt) xs = d # rest"
    by (cases "dropWhile (\<lambda>x. x \<noteq> cvi_gt) xs") auto
  have "d = cvi_gt" using drop by (induction xs) (auto split: if_splits)
  with drop valid show thesis
    by (intro that[of rest]) (auto simp: cvi_autolink_def Let_def)
qed

end
