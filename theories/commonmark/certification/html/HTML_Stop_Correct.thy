theory HTML_Stop_Correct
  imports CommonMark_Grammar.HTML_Stop CommonMark_Attributes.Tag_Attributes
begin

lemma tape_lower_agree: "tape_html_lower c = hx_lower c"
  by (simp add: tape_html_lower_def hx_lower_def)

lemma tape_lower_eq: "tape_html_lower = hx_lower"
  by (rule ext) (rule tape_lower_agree)

lemma fixed_search_has:
  assumes "pat \<noteq> []" "length pat \<le> m"
  shows "fixed_search m (\<lambda>xs. take (length pat) xs = pat) xs = hx_has pat xs"
  using assms
  by (induction xs) (auto simp: hx_has_def hx_prefix_def split: option.splits)

lemma html_horizontal_agree: "tape_horizontal c = horizontal c"
  by (simp add: tape_horizontal_def horizontal_def)

lemma html_type1_window:
  "tape_html_window 1 (take 11 xs) =
   (hx_prefix (ascii ''</'') xs \<and>
    list_ex (\<lambda>s. map hx_lower (take (length s) (drop 2 xs)) = ascii s \<and>
      hx_prefix (ascii ''>'') (drop (2 + length s) xs)) hx_raw_names)"
  by (simp add: tape_html_window_def hx_prefix_def hx_raw_names_def tape_lower_eq
      ascii_def tape_html_lower_def hx_lower_def take_map take_drop numeral_2_eq_2 split: list.splits)

lemma fixed_search_end1:
  "fixed_search 11 (tape_html_window 1) xs = hx_end1 xs"
proof (induction xs)
  case Nil then show ?case by simp
next
  case (Cons a xs)
  note h = html_type1_window[of "a # xs"]
  show ?case using Cons.IH h by (simp only: fixed_search.simps hx_end1.simps take.simps)
qed

lemma html_end_agreement: "tape_html_end ty xs = html_end ty xs"
proof (cases "ty = 1")
  case True
  then show ?thesis using fixed_search_end1[of xs] by (simp add: tape_html_end_def html_end_def)
next
  case False
  have h2: "fixed_search 11 (tape_html_window 2) xs = hx_has (ascii ''-->'') xs"
    using fixed_search_has[where pat="ascii ''-->''" and m=11 and xs=xs]
    unfolding tape_html_window_def by (simp add: ascii_def numeral_2_eq_2 numeral_3_eq_3)
  have h3: "fixed_search 11 (tape_html_window 3) xs = hx_has (ascii ''?>'') xs"
    using fixed_search_has[where pat="ascii ''?>''" and m=11 and xs=xs]
    unfolding tape_html_window_def by (simp add: ascii_def numeral_2_eq_2 numeral_3_eq_3)
  have h4: "fixed_search 11 (tape_html_window 4) xs = hx_has (ascii ''>'') xs"
    using fixed_search_has[where pat="ascii ''>''" and m=11 and xs=xs]
    unfolding tape_html_window_def by (simp add: ascii_def numeral_2_eq_2 numeral_3_eq_3)
  have h5: "fixed_search 11 (tape_html_window 5) xs = hx_has (ascii '']]>'') xs"
    using fixed_search_has[where pat="ascii '']]>''" and m=11 and xs=xs]
    unfolding tape_html_window_def by (simp add: ascii_def numeral_2_eq_2 numeral_3_eq_3)
  have no: "ty \<noteq> 1 \<Longrightarrow> ty \<noteq> 2 \<Longrightarrow> ty \<noteq> 3 \<Longrightarrow> ty \<noteq> 4 \<Longrightarrow> ty \<noteq> 5 \<Longrightarrow>
     fixed_search 11 (tape_html_window ty) xs = False"
    by (induction xs) (simp_all add: tape_html_window_def)
  have hor: "tape_horizontal = horizontal" by (rule ext) (rule html_horizontal_agree)
  show ?thesis using False
    by (cases "ty = 2"; cases "ty = 3"; cases "ty = 4"; cases "ty = 5";
        cases "ty = 6 \<or> ty = 7")
       (simp_all add: tape_html_end_def html_end_def h2 h3 h4 h5 no hor)

qed

theorem html_end_probe_agreement:
  assumes "i \<noteq> j" "i \<noteq> f" "j \<noteq> f" "s j = []" "s f = []" "0 < n"
    "length (s i) \<le> n" "derives n (k (html_end ty (map dec (s i)))) s out t"
  shows "derives n (html_end_probe i j f mark dec ty k) s out t"
  by (rule html_end_probe_derives[OF assms(1-7)])
    (use assms(8) in \<open>simp only: html_end_agreement\<close>)

end
