theory List_Marker_Correct
  imports CommonMark_Grammar.List_Marker CommonMark_Attributes.Block_Attributes Ordered_Start_Bound
begin

definition marker_view :: "(bc_key \<times> nat option \<times> nat \<times> source) option \<Rightarrow>
    (bool \<times> scalar \<times> nat \<times> nat \<times> bool) option" where
  "marker_view m = (case m of None \<Rightarrow> None | Some (key, st, w, after) \<Rightarrow>
    (case key of BKBullet c \<Rightarrow> Some (False, c, 0, w, after = [] \<or> horizontal (hd after))
     | BKOrdered c \<Rightarrow> Some (True, c, (case st of None \<Rightarrow> 0 | Some v \<Rightarrow> v), w, after = [] \<or> horizontal (hd after))))"

lemma marker_result_agrees:
  "marker_result xs = marker_view (bc_marker xs)"
  by (cases xs) (auto simp: marker_result_def marker_view_def bc_marker_def marker_value_def bc_val_def Let_def split: list.splits if_splits)

lemma marker_takeWhile_take:
  "takeWhile p (take n xs) = take n (takeWhile p xs)"
  proof (induction n arbitrary: xs)
  case 0 then show ?case by simp
next
  case (Suc n) then show ?case by (cases xs) auto
qed

lemma marker_follow_take:
  "0 < n \<Longrightarrow> (take n xs = [] \<or> horizontal (hd (take n xs))) =
     (xs = [] \<or> horizontal (hd xs))"
  by (cases n; cases xs) auto

lemma marker_probe_window_agreement:
  assumes "length (s i) \<le> n" "s i = map enc xs" "\<And>x. dec (enc x) = x"
    "derives n (k (marker_view (bc_marker (take 11 xs)))) s out t"
  shows "derives n (marker_probe i dec k) s out t"
  by (rule marker_probe_derives[where enc=enc and xs=xs])
     (use assms in \<open>simp_all add: marker_result_agrees\<close>)

lemma marker_result_alt:
  "marker_result xs = (if xs = [] then None
    else if point (hd xs) = 45 \<or> point (hd xs) = 43 \<or> point (hd xs) = 42 then
      Some (False, hd xs, 0, 1, tl xs = [] \<or> horizontal (hd (tl xs)))
    else let ds = takeWhile ascii_digit xs; n = length ds; rest = drop n xs in
      if 1 \<le> n \<and> n \<le> 9 \<and> rest \<noteq> [] \<and>
           (point (hd rest) = 46 \<or> point (hd rest) = 41)
      then Some (True, hd rest, marker_value ds, Suc n,
        tl rest = [] \<or> horizontal (hd (tl rest))) else None)"
  by (cases xs) (auto simp: marker_result_def Let_def split: list.splits if_splits)

lemma marker_result_take:
  "marker_result (take 11 xs) = marker_result xs"
proof (cases "length (takeWhile ascii_digit xs) \<le> 9")
  case True
  then show ?thesis
    by (auto simp: marker_result_alt marker_takeWhile_take drop_take tl_take marker_follow_take Let_def split: if_splits list.splits)
next
  case False
  then show ?thesis
    by (auto simp: marker_result_alt marker_takeWhile_take drop_take tl_take marker_follow_take Let_def split: if_splits list.splits)
qed

lemma marker_view_take:
  "marker_view (bc_marker (take 11 xs)) = marker_view (bc_marker xs)"
  using marker_result_take[of xs] by (simp only: marker_result_agrees)

lemma marker_probe_agreement:
  assumes "length (s i) \<le> n" "s i = map enc xs" "\<And>x. dec (enc x) = x"
    "derives n (k (marker_view (bc_marker xs))) s out t"
  shows "derives n (marker_probe i dec k) s out t"
  by (rule marker_probe_derives[where enc=enc and xs=xs])
     (use assms in \<open>simp_all add: marker_result_agrees marker_view_take\<close>)

lemma marker_value_bound:
  assumes "list_all ascii_digit ds" "length ds \<le> 9"
  shows "marker_value ds < 10 ^ 9"
  using ordered_digits_bound[OF assms]
  by (simp add: marker_value_def bc_val_def)

lemma marker_value_take_digits:
  "length (takeWhile ascii_digit xs) \<le> 9 \<Longrightarrow>
    marker_value (takeWhile ascii_digit xs) < 10 ^ 9"
  by (rule marker_value_bound) (auto simp: list_all_iff dest: set_takeWhileD)

lemma marker_start_bound:
  "marker_result xs = Some (ord, c, v, w, follow) \<Longrightarrow> v < 10 ^ 9"
  using marker_value_take_digits[of xs]
  by (cases xs) (auto simp: marker_result_def Let_def split: list.splits if_splits)

end
