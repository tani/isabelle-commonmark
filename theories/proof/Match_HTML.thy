theory Match_HTML
  imports CommonMark_Spec.Spec_HTML CommonMark_Convert.Convert_HTML
begin

section \<open>Agreement of the HTML scanners with the lexical judgments\<close>

subsection \<open>Characters\<close>

lemma scalar_of_eq_iff [simp]:
  "n < 55296 \<Longrightarrow> m < 55296 \<Longrightarrow> (scalar_of n = scalar_of m) = (n = m)"
  by (simp add: point_inject[symmetric] point_scalar_of scalar_valid_def)

lemma point_scalar_of_small [simp]: "n < 55296 \<Longrightarrow> point (scalar_of n) = n"
  by (simp add: point_scalar_of scalar_valid_def)

lemma hx_ch_html: "hx_ch = html_ch"
  by (rule ext) (simp add: hx_ch_def html_ch_def)

lemma hx_lower_html: "hx_lower = html_lower"
  by (rule ext) (simp add: hx_lower_def html_lower_def)

lemma hx_ch_inj [simp]: "(hx_ch a = hx_ch b) = (a = b)"
proof -
  have p: "\<And>c. point (hx_ch c) = (of_char c :: nat)"
  proof -
    fix c :: char
    have "(of_char c :: nat) < 256" using nat_of_char_less_256[of c] by simp
    then have "(of_char c :: nat) < 55296" by linarith
    then show "point (hx_ch c) = (of_char c :: nat)"
      by (simp add: hx_ch_def)
  qed
  show ?thesis
    by (metis p inj_of_char injD)
qed

lemma hx_lf_html: "[hx_lf] = html_lf"
  by (simp add: hx_lf_def hx_ch_def html_lf_def ascii_def)

lemma ascii_hx [simp]:
  "ascii ''<'' = [hx_lt]" "ascii ''>'' = [hx_gt]" "ascii ''/'' = [hx_slash]"
  "ascii ''='' = [hx_eq]" "ascii ''?'' = [hx_quest]" "ascii ''!'' = [hx_bang]"
  by (simp_all add: ascii_def hx_lt_def hx_gt_def hx_slash_def hx_eq_def hx_quest_def
      hx_bang_def hx_ch_def)

subsection \<open>Optional whitespace\<close>

lemma hx_lf_not_horizontal [simp]: "\<not> horizontal hx_lf"
  by (simp add: horizontal_def hx_lf_def hx_ch_def)

lemma hx_tw_all: "list_all P (takeWhile P xs)"
  by (induction xs) simp_all

lemma hx_ows_split: "\<exists>w. xs = w @ hx_ows xs \<and> html_ows w"
proof (cases "dropWhile horizontal xs")
  case Nil
  then have a: "list_all horizontal xs" by (simp add: list_all_iff)
  have o: "hx_ows xs = []" by (simp add: hx_ows_def Nil)
  have "html_ows xs" unfolding html_ows_def
    by (rule exI[of _ xs], rule exI[of _ "[]"], rule exI[of _ "[]"]) (simp add: a)
  then show ?thesis using o by (intro exI[of _ xs]) simp
next
  case (Cons c r)
  let ?T = "takeWhile horizontal xs"
  have xs: "xs = ?T @ c # r" using Cons by (metis takeWhile_dropWhile_id)
  have ta: "list_all horizontal ?T" by (rule hx_tw_all)
  show ?thesis
  proof (cases "c = hx_lf")
    case True
    let ?U = "takeWhile horizontal r"
    have o: "hx_ows xs = dropWhile horizontal r" by (simp add: hx_ows_def Cons True)
    have e: "xs = (?T @ [c] @ ?U) @ dropWhile horizontal r"
      using xs by (metis append_Cons append_Nil append_assoc takeWhile_dropWhile_id)
    have tb: "list_all horizontal ?U" by (rule hx_tw_all)
    have "html_ows (?T @ [c] @ ?U)" unfolding html_ows_def
      by (rule exI[of _ ?T], rule exI[of _ html_lf], rule exI[of _ ?U])
         (simp add: ta tb True hx_lf_html)
    then show ?thesis using o e by (intro exI[of _ "?T @ [c] @ ?U"]) simp
  next
    case False
    have o: "hx_ows xs = c # r" by (simp add: hx_ows_def Cons False)
    have "html_ows ?T" unfolding html_ows_def
      by (rule exI[of _ ?T], rule exI[of _ "[]"], rule exI[of _ "[]"]) (simp add: ta)
    then show ?thesis using o xs by (intro exI[of _ ?T]) simp
  qed
qed

lemma hx_dropWhile_all:
  "list_all horizontal a \<Longrightarrow> dropWhile horizontal (a @ r) = dropWhile horizontal r"
  by (induction a) simp_all

lemma hx_ows_exact:
  assumes "html_ows w" "r = [] \<or> (\<not> horizontal (hd r) \<and> hd r \<noteq> hx_lf)"
  shows "hx_ows (w @ r) = r"
proof -
  from assms(1) obtain a b c where w: "w = a @ b @ c" and a: "list_all horizontal a"
    and b: "b = [] \<or> b = html_lf" and c: "list_all horizontal c"
    by (auto simp: html_ows_def)
  have dr: "dropWhile horizontal r = r" using assms(2) by (cases r) auto
  from b show ?thesis
  proof
    assume b0: "b = []"
    have dc: "dropWhile horizontal c = []"
      using c by (simp add: list_all_iff)
    show ?thesis
      using b0 w a c assms(2) dr
      by (cases r) (auto simp: hx_ows_def hx_dropWhile_all dc)
  next
    assume "b = html_lf"
    then have "b = [hx_lf]" by (simp add: hx_lf_html)
    then show ?thesis
      using w a c dr by (simp add: hx_ows_def hx_dropWhile_all)
  qed
qed

subsection \<open>Marker search\<close>

lemma hx_prefix_iff: "hx_prefix pat xs = html_begins xs pat"
proof
  assume "hx_prefix pat xs"
  then have "xs = pat @ drop (length pat) xs"
    unfolding hx_prefix_def by (metis append_take_drop_id)
  then show "html_begins xs pat" unfolding html_begins_def by blast
next
  assume "html_begins xs pat"
  then show "hx_prefix pat xs" unfolding html_begins_def hx_prefix_def by auto
qed

lemma hx_find_sound:
  "hx_find pat xs = Some r \<Longrightarrow> pat \<noteq> [] \<Longrightarrow>
     \<exists>a. xs = a @ pat @ r \<and> \<not> html_contains a pat"
proof (induction xs)
  case Nil
  then show ?case by simp
next
  case (Cons x ys)
  show ?case
  proof (cases "hx_prefix pat (x # ys)")
    case True
    with Cons(2) have r: "r = drop (length pat) (x # ys)" by simp
    from True have "x # ys = pat @ r" unfolding hx_prefix_def r
      by (metis append_take_drop_id)
    moreover have "\<not> html_contains [] pat" using Cons(3) by (auto simp: html_contains_def)
    ultimately show ?thesis by (intro exI[of _ "[]"]) simp
  next
    case False
    with Cons(2) have "hx_find pat ys = Some r" by simp
    from Cons(1)[OF this Cons(3)] obtain a where a: "ys = a @ pat @ r"
      and na: "\<not> html_contains a pat" by blast
    have "\<not> html_contains (x # a) pat"
    proof
      assume "html_contains (x # a) pat"
      then obtain u v where uv: "x # a = u @ pat @ v" by (auto simp: html_contains_def)
      show False
      proof (cases u)
        case Nil
        from Nil uv a have "x # ys = pat @ (v @ pat @ r)" by simp
        then have "hx_prefix pat (x # ys)" by (simp add: hx_prefix_def)
        with False show False by simp
      next
        case (Cons y u')
        with uv have "a = u' @ pat @ v" by simp
        with na show False by (auto simp: html_contains_def)
      qed
    qed
    with a show ?thesis by (intro exI[of _ "x # a"]) simp
  qed
qed

lemma hx_straddle:
  assumes pat: "pat \<noteq> []" "last pat \<notin> set (butlast pat)"
    and a: "a \<noteq> []" "\<not> html_contains a pat"
  shows "\<not> hx_prefix pat (a @ pat @ r)"
proof
  assume h: "hx_prefix pat (a @ pat @ r)"
  then have e: "pat = take (length pat) (a @ (pat @ r))" by (simp add: hx_prefix_def)
  show False
  proof (cases "length pat \<le> length a")
    case True
    then have "take (length pat) (a @ (pat @ r)) = take (length pat) a" by simp
    with e have "a = pat @ drop (length pat) a" by (metis append_take_drop_id)
    with a(2) show False unfolding html_contains_def
      by (metis append_Nil)
  next
    case False
    let ?k = "length pat - length a"
    have la: "0 < length a" using a(1) by simp
    have k1: "0 < length pat - length a" using False by arith
    have k2: "length pat - length a < length pat" using False la by arith
    note l1 = k1 k2
    have t1: "take (length pat) (a @ (pat @ r)) = a @ take ?k (pat @ r)"
      using False by simp
    have t2: "take ?k (pat @ r) = take ?k pat" using l1 by simp
    have e2: "pat = a @ take ?k pat" using e t1 t2 by simp
    have "pat ! (length pat - 1) = (a @ take ?k pat) ! (length pat - 1)" using e2 by simp
    also have "\<dots> = take ?k pat ! (length pat - 1 - length a)"
    proof -
      have "\<not> length pat - 1 < length a" using False by simp
      then show ?thesis by (simp add: nth_append)
    qed
    also have "\<dots> = pat ! (?k - 1)"
    proof -
      have ix: "length pat - 1 - length a = ?k - 1" by simp
      show ?thesis unfolding ix by (rule nth_take) (use l1 in simp)
    qed
    finally have eq: "pat ! (length pat - 1) = pat ! (?k - 1)" .
    have "pat ! (?k - 1) = butlast pat ! (?k - 1)" using l1 by (simp add: nth_butlast)
    moreover have "?k - 1 < length (butlast pat)" using l1 by simp
    ultimately have "last pat \<in> set (butlast pat)"
      using eq pat(1) by (metis last_conv_nth nth_mem)
    with pat(2) show False by simp
  qed
qed

lemma hx_find_exact:
  assumes pat: "pat \<noteq> []" "last pat \<notin> set (butlast pat)"
  shows "\<not> html_contains a pat \<Longrightarrow> hx_find pat (a @ pat @ r) = Some r"
proof (induction a)
  case Nil
  from pat(1) obtain p ps where "pat = p # ps" by (cases pat) auto
  then show ?case by (simp add: hx_prefix_def)
next
  case (Cons x a')
  have nc: "\<not> html_contains a' pat"
  proof
    assume "html_contains a' pat"
    then obtain u v where "a' = u @ pat @ v" by (auto simp: html_contains_def)
    then have "x # a' = (x # u) @ pat @ v" by simp
    then have "html_contains (x # a') pat" unfolding html_contains_def by blast
    with Cons(2) show False by simp
  qed
  have IH: "hx_find pat (a' @ pat @ r) = Some r" using Cons(1)[OF nc] .
  have np: "\<not> hx_prefix pat ((x # a') @ pat @ r)"
    by (rule hx_straddle[OF pat _ Cons(2)]) simp
  show ?case using np IH by simp
qed

lemma hx_has_iff: "hx_has pat xs = html_contains xs pat"
proof (induction xs)
  case Nil
  show ?case by (auto simp: hx_has_def html_contains_def split: option.splits)
next
  case (Cons x ys)
  show ?case
  proof (cases "hx_prefix pat (x # ys)")
    case True
    have e: "x # ys = pat @ drop (length pat) (x # ys)"
      using True unfolding hx_prefix_def by (metis append_take_drop_id)
    have "html_contains (x # ys) pat"
      unfolding html_contains_def using e by (metis append_Nil)
    with True show ?thesis by (simp add: hx_has_def)
  next
    case False
    have "html_contains (x # ys) pat = html_contains ys pat"
    proof
      assume "html_contains (x # ys) pat"
      then obtain u v where uv: "x # ys = u @ pat @ v" by (auto simp: html_contains_def)
      show "html_contains ys pat"
      proof (cases u)
        case Nil
        with uv have "hx_prefix pat (x # ys)" by (simp add: hx_prefix_def)
        with False show ?thesis by simp
      next
        case (Cons y u')
        with uv show ?thesis by (auto simp: html_contains_def)
      qed
    next
      assume "html_contains ys pat"
      then obtain a b where "ys = a @ pat @ b" by (auto simp: html_contains_def)
      then have "x # ys = (x # a) @ pat @ b" by simp
      then show "html_contains (x # ys) pat" unfolding html_contains_def by blast
    qed
    with False Cons show ?thesis by (simp add: hx_has_def)
  qed
qed

subsection \<open>Block conditions\<close>

lemma hx_names_eq: "hx_block_names = html_block_names" "hx_raw_names = html_raw_names"
  by (simp_all add: hx_block_names_def html_block_names_def hx_raw_names_def html_raw_names_def)

lemma ascii_length [simp]: "length (ascii s) = length s"
  by (simp add: ascii_def)

lemma hx_name_then_iff:
  "hx_name_then names P xs =
     (\<exists>nm r. xs = nm @ r \<and> html_name_in names nm \<and> P r)"
proof
  assume "hx_name_then names P xs"
  then obtain s where s: "s \<in> set names"
    and m: "map hx_lower (take (length s) xs) = ascii s" and p: "P (drop (length s) xs)"
    unfolding hx_name_then_def by (auto simp: list_ex_iff)
  have "html_name_in names (take (length s) xs)"
    unfolding html_name_in_def using s m by (auto simp: hx_lower_html)
  moreover have "xs = take (length s) xs @ drop (length s) xs" by simp
  ultimately show "\<exists>nm r. xs = nm @ r \<and> html_name_in names nm \<and> P r"
    using p by blast
next
  assume "\<exists>nm r. xs = nm @ r \<and> html_name_in names nm \<and> P r"
  then obtain nm r where xs: "xs = nm @ r" and n: "html_name_in names nm" and p: "P r" by blast
  from n obtain s where s: "s \<in> set names" and m: "map html_lower nm = ascii s"
    unfolding html_name_in_def by blast
  have l: "length nm = length s" using arg_cong[OF m, of length] by simp
  show "hx_name_then names P xs"
    unfolding hx_name_then_def list_ex_iff
    using s m p xs l by (intro bexI[of _ s]) (auto simp: hx_lower_html)
qed

lemma hx_follow1_iff:
  "hx_follow1 r = (r = [] \<or> horizontal (hd r) \<or> hd r = html_ch (CHR ''>''))"
  by (cases r) (simp_all add: hx_follow1_def hx_gt_def hx_ch_html)

lemma hx_follow6_iff:
  "(hx_follow1 r \<or> hx_prefix (ascii ''/>'') r) =
     (r = [] \<or> horizontal (hd r) \<or> hd r = html_ch (CHR ''>'') \<or>
      html_begins r (ascii ''/>''))"
  by (simp add: hx_follow1_iff hx_prefix_iff)

lemma ascii_cons2:
  "ascii ''<!'' = [hx_lt, hx_bang]" "ascii ''</'' = [hx_lt, hx_slash]"
  by (simp_all add: ascii_def hx_lt_def hx_bang_def hx_slash_def hx_ch_def)

lemma hx_c1_iff: "hx_c1 l = html_cond1 l"
proof (cases l)
  case Nil
  then show ?thesis by (simp add: hx_c1_def html_cond1_def)
next
  case (Cons c r)
  show ?thesis
    by (auto simp: Cons hx_c1_def html_cond1_def hx_name_then_iff hx_follow1_iff hx_names_eq)
qed

lemma hx_c2_iff: "hx_c2 l = html_cond2 l"
  by (simp add: hx_c2_def html_cond2_def hx_prefix_iff)

lemma hx_c3_iff: "hx_c3 l = html_cond3 l"
  by (simp add: hx_c3_def html_cond3_def hx_prefix_iff)

lemma hx_c5_iff: "hx_c5 l = html_cond5 l"
  by (simp add: hx_c5_def html_cond5_def hx_prefix_iff)

lemma hx_c4_iff: "hx_c4 l = html_cond4 l"
proof (cases l)
  case Nil
  then show ?thesis by (simp add: hx_c4_def html_cond4_def)
next
  case (Cons c r)
  show ?thesis
  proof (cases r)
    case Nil
    with Cons show ?thesis by (simp add: hx_c4_def html_cond4_def ascii_cons2)
  next
    case (Cons b r')
    show ?thesis
    proof (cases r')
      case Nil
      with Cons \<open>l = c # r\<close> show ?thesis by (simp add: hx_c4_def html_cond4_def ascii_cons2)
    next
      case (Cons d r'')
      with \<open>r = b # r'\<close> \<open>l = c # r\<close> show ?thesis
        by (auto simp: hx_c4_def html_cond4_def ascii_cons2)
    qed
  qed
qed

lemma hx_c6_aux:
  "(c = lt \<and> ((\<exists>nm r'. r = nm @ r' \<and> N nm \<and> F r') \<or>
      (\<exists>r'. r = sl # r' \<and> (\<exists>nm r''. r' = nm @ r'' \<and> N nm \<and> F r'')))) =
   (\<exists>pf nm ra. (pf = [lt] \<or> pf = [lt, sl]) \<and> c # r = pf @ nm @ ra \<and> N nm \<and> F ra)"
proof (rule iffI)
  assume "c = lt \<and> ((\<exists>nm r'. r = nm @ r' \<and> N nm \<and> F r') \<or>
      (\<exists>r'. r = sl # r' \<and> (\<exists>nm r''. r' = nm @ r'' \<and> N nm \<and> F r'')))"
  then have hc: "c = lt" and AB: "(\<exists>nm r'. r = nm @ r' \<and> N nm \<and> F r') \<or>
      (\<exists>r'. r = sl # r' \<and> (\<exists>nm r''. r' = nm @ r'' \<and> N nm \<and> F r''))" by simp_all
  from AB show "\<exists>pf nm ra. (pf = [lt] \<or> pf = [lt, sl]) \<and> c # r = pf @ nm @ ra \<and> N nm \<and> F ra"
  proof
    assume "\<exists>nm r'. r = nm @ r' \<and> N nm \<and> F r'"
    then obtain nm r' where "r = nm @ r'" "N nm" "F r'" by blast
    then show ?thesis by (intro exI[of _ "[lt]"] exI[of _ nm] exI[of _ r']) (simp add: hc)
  next
    assume "\<exists>r'. r = sl # r' \<and> (\<exists>nm r''. r' = nm @ r'' \<and> N nm \<and> F r'')"
    then obtain r' nm r'' where "r = sl # r'" "r' = nm @ r''" "N nm" "F r''" by blast
    then show ?thesis by (intro exI[of _ "[lt, sl]"] exI[of _ nm] exI[of _ r'']) (simp add: hc)
  qed
next
  assume "\<exists>pf nm ra. (pf = [lt] \<or> pf = [lt, sl]) \<and> c # r = pf @ nm @ ra \<and> N nm \<and> F ra"
  then obtain pf nm ra where "(pf = [lt] \<or> pf = [lt, sl])" "c # r = pf @ nm @ ra" "N nm" "F ra" by blast
  then show "c = lt \<and> ((\<exists>nm r'. r = nm @ r' \<and> N nm \<and> F r') \<or>
      (\<exists>r'. r = sl # r' \<and> (\<exists>nm r''. r' = nm @ r'' \<and> N nm \<and> F r'')))"
    by auto
qed

lemma hx_c6_iff: "hx_c6 l = html_cond6 l"
proof (cases l)
  case Nil
  then show ?thesis by (simp add: hx_c6_def html_cond6_def ascii_cons2)
next
  case (Cons c r)
  let ?F = "\<lambda>r'. r' = [] \<or> horizontal (hd r') \<or> hd r' = html_ch (CHR ''>'') \<or>
      html_begins r' (ascii ''/>'')"
  have ff: "hx_follow6 = ?F"
    by (rule ext) (simp add: hx_follow6_def hx_follow6_iff)
  have nt: "\<And>z. hx_name_then hx_block_names hx_follow6 z =
      (\<exists>nm r'. z = nm @ r' \<and> html_name_in html_block_names nm \<and> ?F r')"
    by (simp add: hx_name_then_iff hx_names_eq ff)
  have sl: "(case r of [] \<Rightarrow> False | s # r' \<Rightarrow>
      s = hx_slash \<and> hx_name_then hx_block_names hx_follow6 r') =
      (\<exists>r'. r = hx_slash # r' \<and> hx_name_then hx_block_names hx_follow6 r')"
    by (cases r) auto
  have lhs: "hx_c6 l = (c = hx_lt \<and> (hx_name_then hx_block_names hx_follow6 r \<or>
      (\<exists>r'. r = hx_slash # r' \<and> hx_name_then hx_block_names hx_follow6 r')))"
    by (simp add: Cons hx_c6_def sl)
  show ?thesis
    unfolding lhs
    unfolding Cons html_cond6_def nt
    unfolding ascii_cons2 ascii_hx
    by (rule hx_c6_aux)
qed

lemma hx_end1_here:
  assumes "take (length s) R = nm" "map hx_lower nm = ascii s" "s \<in> set html_raw_names"
    "drop (length s) R = hx_gt # b"
  shows "hx_end1 (hx_lt # hx_slash # R)"
proof -
  have d1: "drop 2 (hx_lt # hx_slash # R) = R" by simp
  have d2: "drop (2 + length s) (hx_lt # hx_slash # R) = drop (length s) R"
    by (metis d1 drop_drop add.commute)
  have p: "hx_prefix (ascii ''</'') (hx_lt # hx_slash # R)"
    by (simp add: hx_prefix_def ascii_cons2)
  have "list_ex (\<lambda>s. map hx_lower (take (length s) (drop 2 (hx_lt # hx_slash # R))) = ascii s \<and>
                    hx_prefix (ascii ''>'') (drop (2 + length s) (hx_lt # hx_slash # R))) hx_raw_names"
    unfolding list_ex_iff
    using assms
    by (intro bexI[of _ s]) (simp_all add: d1 d2 hx_names_eq hx_prefix_def)
  with p show ?thesis by (subst hx_end1.simps(2)) simp
qed

lemma hx_end1_iff:
  "hx_end1 l = (\<exists>a nm b. l = a @ ascii ''</'' @ nm @ ascii ''>'' @ b \<and>
      html_name_in html_raw_names nm)"
proof
  assume "hx_end1 l"
  then show "\<exists>a nm b. l = a @ ascii ''</'' @ nm @ ascii ''>'' @ b \<and>
      html_name_in html_raw_names nm"
  proof (induction l)
    case Nil
    then show ?case by simp
  next
    case (Cons x ys)
    from Cons(2) have "(hx_prefix (ascii ''</'') (x # ys) \<and>
       list_ex (\<lambda>s. map hx_lower (take (length s) (drop 2 (x # ys))) = ascii s \<and>
                    hx_prefix (ascii ''>'') (drop (2 + length s) (x # ys))) hx_raw_names)
      \<or> hx_end1 ys" by simp
    then show ?case
    proof
      assume h: "hx_prefix (ascii ''</'') (x # ys) \<and>
       list_ex (\<lambda>s. map hx_lower (take (length s) (drop 2 (x # ys))) = ascii s \<and>
                    hx_prefix (ascii ''>'') (drop (2 + length s) (x # ys))) hx_raw_names"
      then obtain s where s: "s \<in> set html_raw_names"
        and m: "map hx_lower (take (length s) (drop 2 (x # ys))) = ascii s"
        and g: "hx_prefix (ascii ''>'') (drop (2 + length s) (x # ys))"
        by (auto simp: list_ex_iff hx_names_eq)
      from h have p: "hx_prefix (ascii ''</'') (x # ys)" by simp
      from p obtain R where r0: "x # ys = [hx_lt, hx_slash] @ R"
        unfolding hx_prefix_iff html_begins_def by (auto simp: ascii_cons2)
      have d1: "drop 2 (x # ys) = R" using r0 by simp
      have d2: "drop (2 + length s) (x # ys) = drop (length s) R"
        by (metis d1 drop_drop add.commute)
      have g2: "hx_prefix (ascii ''>'') (drop (length s) R)" using g by (simp only: d2)
      from g2 obtain r1 where r1: "drop (length s) R = [hx_gt] @ r1"
        unfolding hx_prefix_iff html_begins_def by auto
      have "html_name_in html_raw_names (take (length s) R)"
        unfolding html_name_in_def using s m d1 by (auto simp: hx_lower_html)
      moreover have "x # ys = [] @ ascii ''</'' @ take (length s) R @ ascii ''>'' @ r1"
      proof -
        have "R = take (length s) R @ drop (length s) R" by simp
        then show ?thesis using r0 r1 by (simp add: ascii_cons2)
      qed
      ultimately show ?thesis by blast
    next
      assume "hx_end1 ys"
      from Cons(1)[OF this] obtain a nm b where "ys = a @ ascii ''</'' @ nm @ ascii ''>'' @ b"
        "html_name_in html_raw_names nm" by blast
      then show ?thesis by (intro exI[of _ "x # a"] exI[of _ nm] exI[of _ b]) simp
    qed
  qed
next
  assume "\<exists>a nm b. l = a @ ascii ''</'' @ nm @ ascii ''>'' @ b \<and>
      html_name_in html_raw_names nm"
  then obtain a nm b where l: "l = a @ ascii ''</'' @ nm @ ascii ''>'' @ b"
    and n: "html_name_in html_raw_names nm" by blast
  from n obtain s where s: "s \<in> set html_raw_names" and m: "map html_lower nm = ascii s"
    unfolding html_name_in_def by blast
  have len: "length nm = length s" using arg_cong[OF m, of length] by simp
  show "hx_end1 l"
    unfolding l
  proof (induction a)
    case Nil
    have "hx_end1 (hx_lt # hx_slash # (nm @ hx_gt # b))"
      by (rule hx_end1_here[where s=s and R="nm @ hx_gt # b" and nm=nm and b=b]) (simp_all add: len[symmetric] m hx_lower_html s)
    then show ?case by (simp add: ascii_cons2)
  next
    case (Cons y a')
    then show ?case by simp
  qed
qed

lemma html_end_iff: "html_end n l = spec_html_end n l"
  unfolding html_end_def spec_html_end_def
  by (auto split: if_splits simp: hx_end1_iff hx_has_iff html_blank_line_def)

subsection \<open>Attribute values\<close>

lemma hx_chars_html:
  "hx_gt = html_ch (CHR ''>'')" "hx_eq = html_ch (CHR ''='')" "hx_lt = html_ch (CHR ''<'')"
  "hx_slash = html_ch (CHR ''/'')" "hx_sq = html_ch (CHR 0x27)" "hx_dq = html_ch (CHR 0x22)"
  "hx_lf = hd html_lf"
  by (simp_all add: hx_gt_def hx_eq_def hx_lt_def hx_slash_def hx_sq_def hx_dq_def hx_ch_html
      hx_lf_def html_lf_def ascii_def hx_ch_def html_ch_def)

lemma hx_unq_iff:
  "hx_unq c = (\<not> horizontal c \<and> [c] \<noteq> html_lf \<and>
      c \<noteq> html_ch (CHR 0x22) \<and> c \<noteq> html_ch (CHR 0x27) \<and> c \<noteq> html_ch (CHR ''='') \<and>
      c \<noteq> html_ch (CHR ''<'') \<and> c \<noteq> html_ch (CHR ''>'') \<and> c \<noteq> html_ch (CHR 0x60))"
  by (simp add: hx_unq_def hx_chars_html[symmetric] hx_lf_html[symmetric] hx_ch_html)

lemma hx_unq_not_ws: "hx_unq c \<Longrightarrow> \<not> horizontal c \<and> c \<noteq> hx_lf"
  by (simp add: hx_unq_def)

lemma hx_value_sound:
  "hx_value xs = Some r \<Longrightarrow> \<exists>v. xs = v @ r \<and> html_attr_value v"
proof (cases xs)
  case Nil
  then show "hx_value xs = Some r \<Longrightarrow> ?thesis" by (simp add: hx_value_def)
next
  case (Cons c rest)
  assume h: "hx_value xs = Some r"
  show ?thesis
  proof (cases "c = hx_sq \<or> c = hx_dq")
    case True
    from h Cons True obtain r' where w: "dropWhile (\<lambda>d. d \<noteq> c) rest = c # r'" and r: "r = r'"
    proof (cases "dropWhile (\<lambda>d. d \<noteq> c) rest")
      case Nil
      with h Cons True show ?thesis by (simp add: hx_value_def)
    next
      case (Cons y ys)
      have "y = c"
        using hd_dropWhile[of "\<lambda>d. d \<noteq> c" rest] Cons by simp
      with h \<open>xs = c # rest\<close> True Cons that show ?thesis by (simp add: hx_value_def)
    qed
    let ?b = "takeWhile (\<lambda>d. d \<noteq> c) rest"
    have rest: "rest = ?b @ c # r'" using w by (metis takeWhile_dropWhile_id)
    have nb: "c \<notin> set ?b" by (auto dest: set_takeWhileD)
    have "html_attr_value (c # ?b @ [c])"
      using True nb
      by (auto simp: html_attr_value_def html_quoted_def hx_chars_html)
    moreover have "xs = (c # ?b @ [c]) @ r" using Cons rest r by simp
    ultimately show ?thesis by blast
  next
    case False
    from h Cons False have r1: "dropWhile hx_unq xs = r" and lt: "length r < length xs"
      by (auto simp: hx_value_def split: if_splits)
    let ?v = "takeWhile hx_unq xs"
    have "xs = ?v @ r" using r1 by (metis takeWhile_dropWhile_id)
    moreover have "html_attr_value ?v"
    proof -
      have ne: "?v \<noteq> []"
      proof
        assume "?v = []"
        then have "dropWhile hx_unq xs = xs" by (cases xs) (auto split: if_splits)
        with r1 lt show False by simp
      qed
      have "list_all hx_unq ?v" by (rule hx_tw_all)
      with ne show ?thesis
        by (auto simp: html_attr_value_def html_unquoted_def list_all_iff hx_unq_iff)
    qed
    ultimately show ?thesis by blast
  qed
qed

lemma hx_value_complete:
  assumes v: "html_attr_value v"
    and good: "(R = [] \<or> \<not> hx_unq (hd R)) \<or>
      (\<exists>R'. R = hx_slash # R' \<and> (R' = [] \<or> \<not> hx_unq (hd R')))"
  shows "\<exists>R2. hx_value (v @ R) = Some R2 \<and> (R2 = R \<or> R = hx_slash # R2)"
proof (cases "html_unquoted v")
  case True
  then obtain c cs where vc: "v = c # cs" and all: "list_all hx_unq v"
    by (auto simp: html_unquoted_def list_all_iff hx_unq_iff intro: list.exhaust[of v])
  have c: "hx_unq c" using all vc by simp
  have nsq: "\<not> (c = hx_sq \<or> c = hx_dq)" using c by (auto simp: hx_unq_def)
  have dv: "dropWhile hx_unq (v @ R) = dropWhile hx_unq R"
    using all by (induction v) auto
  from good show ?thesis
  proof
    assume g: "R = [] \<or> \<not> hx_unq (hd R)"
    then have "dropWhile hx_unq R = R" by (cases R) auto
    then show ?thesis using vc nsq dv by (intro exI[of _ R]) (simp add: hx_value_def)
  next
    assume "\<exists>R'. R = hx_slash # R' \<and> (R' = [] \<or> \<not> hx_unq (hd R'))"
    then obtain R' where R: "R = hx_slash # R'" and g: "R' = [] \<or> \<not> hx_unq (hd R')" by blast
    have sl: "hx_unq hx_slash"
      by (simp add: hx_unq_def hx_slash_def hx_lt_def hx_gt_def hx_eq_def hx_dq_def hx_sq_def
          hx_lf_def hx_ch_def horizontal_def)
    have "dropWhile hx_unq R' = R'" using g by (cases R') auto
    then show ?thesis using vc nsq dv R sl by (intro exI[of _ R']) (simp add: hx_value_def)
  qed
next
  case False
  with v obtain q b where v: "v = q # b @ [q]" and nb: "q \<notin> set b"
    and q: "q = hx_sq \<or> q = hx_dq"
    by (auto simp: html_attr_value_def html_quoted_def hx_chars_html)
  have dq: "dropWhile (\<lambda>d. d \<noteq> q) (b @ q # R) = q # R"
    using nb by (induction b) auto
  show ?thesis using dq v q by (intro exI[of _ R]) (simp add: hx_value_def)
qed

lemma hx_quote_nws:
  "\<not> horizontal hx_sq" "hx_sq \<noteq> hx_lf" "\<not> horizontal hx_dq" "hx_dq \<noteq> hx_lf"
  by (simp_all add: horizontal_def hx_sq_def hx_dq_def hx_lf_def hx_ch_def)

lemma html_attr_value_hd:
  assumes "html_attr_value v"
  shows "v \<noteq> [] \<and> \<not> horizontal (hd v) \<and> hd v \<noteq> hx_lf"
proof (cases "html_unquoted v")
  case True
  then obtain c cs where vc: "v = c # cs" and "list_all hx_unq v"
    by (auto simp: html_unquoted_def list_all_iff hx_unq_iff intro: list.exhaust[of v])
  then show ?thesis by (auto simp: hx_unq_def)
next
  case False
  with assms obtain q b where "v = q # b @ [q]" "q = hx_sq \<or> q = hx_dq"
    by (auto simp: html_attr_value_def html_quoted_def hx_chars_html)
  then show ?thesis using hx_quote_nws by auto
qed

subsection \<open>Character classes of the tag grammar\<close>

lemma hx_pt [simp]:
  "point hx_lt = 60" "point hx_gt = 62" "point hx_slash = 47" "point hx_eq = 61"
  "point hx_lf = 10" "point hx_bang = 33" "point hx_quest = 63"
  by (simp_all add: hx_lt_def hx_gt_def hx_slash_def hx_eq_def hx_lf_def hx_bang_def
      hx_quest_def hx_ch_def)

lemma hx_ne [simp]:
  "hx_gt \<noteq> hx_slash" "hx_slash \<noteq> hx_gt" "hx_eq \<noteq> hx_gt" "hx_gt \<noteq> hx_eq"
  "hx_eq \<noteq> hx_slash" "hx_slash \<noteq> hx_eq"
  "hx_eq \<noteq> hx_lf" "hx_lf \<noteq> hx_eq" "hx_gt \<noteq> hx_lf" "hx_lf \<noteq> hx_gt"
  "hx_slash \<noteq> hx_lf" "hx_lf \<noteq> hx_slash"
  "\<not> horizontal hx_gt" "\<not> horizontal hx_slash" "\<not> horizontal hx_eq"
  by (simp_all add: horizontal_def point_inject[symmetric])

lemma hx_word_not_special:
  assumes "hx_tagch c \<or> hx_attrch c \<or> hx_attr0 c"
  shows "\<not> horizontal c" "c \<noteq> hx_lf" "c \<noteq> hx_gt" "c \<noteq> hx_slash" "c \<noteq> hx_eq"
  using assms
  by (auto simp: hx_tagch_def hx_attrch_def hx_attr0_def ascii_alnum_def ascii_alpha_def
      ascii_digit_def horizontal_def hx_ch_def point_inject[symmetric])

lemma hx_special_not_word:
  "c = hx_gt \<or> c = hx_slash \<or> c = hx_eq \<or> c = hx_lf \<or> horizontal c \<Longrightarrow>
    \<not> hx_tagch c \<and> \<not> hx_attrch c \<and> \<not> hx_attr0 c"
  using hx_word_not_special by blast


subsection \<open>Attributes\<close>

lemma hx_attr0_iff:
  "hx_attr0 c = (ascii_alpha c \<or> c = html_ch (CHR ''_'') \<or> c = html_ch (CHR '':''))"
  by (simp add: hx_attr0_def hx_ch_html)

lemma hx_attrch_iff:
  "hx_attrch c = (ascii_alnum c \<or> c = html_ch (CHR ''_'') \<or> c = html_ch (CHR ''.'') \<or>
      c = html_ch (CHR '':'') \<or> c = html_ch (CHR ''-''))"
  by (simp add: hx_attrch_def hx_ch_html)

lemma hx_tagch_iff: "hx_tagch c = (ascii_alnum c \<or> c = html_ch (CHR ''-''))"
  by (simp add: hx_tagch_def hx_ch_html)

lemma hx_ows_hd:
  "html_ows w \<Longrightarrow> w \<noteq> [] \<Longrightarrow> horizontal (hd w) \<or> hd w = hx_lf"
proof -
  assume h: "html_ows w" "w \<noteq> []"
  then obtain a b c where w: "w = a @ b @ c" and a: "list_all horizontal a"
    and b: "b = [] \<or> b = html_lf" and c: "list_all horizontal c"
    by (auto simp: html_ows_def)
  show ?thesis
  proof (cases a)
    case (Cons x a')
    with w a show ?thesis by simp
  next
    case Nil
    from b show ?thesis
    proof
      assume b0: "b = []"
      with Nil w h(2) obtain y c' where "c = y # c'" by (cases c) auto
      with b0 Nil w c show ?thesis by simp
    next
      assume bl: "b = html_lf"
      have "hx_lf = hd html_lf" by (simp add: hx_chars_html)
      with bl Nil w show ?thesis by (simp add: hx_lf_html[symmetric])
    qed
  qed
qed

definition hx_fol :: "source \<Rightarrow> bool" where
  "hx_fol R = (\<exists>w c R'. html_ows w \<and> R = w @ c # R' \<and>
      (c = hx_gt \<or> (c = hx_slash \<and> (\<exists>R''. R' = hx_gt # R'')) \<or> (w \<noteq> [] \<and> hx_attr0 c)))"

lemma hx_fol_ows:
  "hx_fol R \<Longrightarrow> \<exists>c R'. hx_ows R = c # R' \<and> (c = hx_gt \<or> c = hx_slash \<or> hx_attr0 c)"
proof -
  assume "hx_fol R"
  then obtain w c R' where w: "html_ows w" and R: "R = w @ c # R'"
    and c: "c = hx_gt \<or> (c = hx_slash \<and> (\<exists>R''. R' = hx_gt # R'')) \<or> (w \<noteq> [] \<and> hx_attr0 c)"
    unfolding hx_fol_def by blast
  have cw: "c = hx_gt \<or> c = hx_slash \<or> hx_attr0 c" using c by auto
  have nws: "\<not> horizontal c \<and> c \<noteq> hx_lf" using cw
  proof (elim disjE)
    assume "c = hx_gt" then show ?thesis by (simp add: horizontal_def point_inject[symmetric])
  next
    assume "c = hx_slash" then show ?thesis by (simp add: horizontal_def point_inject[symmetric])
  next
    assume "hx_attr0 c"
    then show ?thesis using hx_word_not_special(1,2)[of c] by blast
  qed
  have "hx_ows (w @ c # R') = c # R'"
    by (rule hx_ows_exact[OF w]) (use nws in simp)
  then show ?thesis using R cw by blast
qed

lemma hx_fol_head:
  "hx_fol R \<Longrightarrow> \<exists>x R1. R = x # R1 \<and> \<not> hx_attrch x \<and> \<not> hx_tagch x"
proof -
  assume "hx_fol R"
  then obtain w c R' where w: "html_ows w" and R: "R = w @ c # R'"
    and c: "c = hx_gt \<or> (c = hx_slash \<and> (\<exists>R''. R' = hx_gt # R'')) \<or> (w \<noteq> [] \<and> hx_attr0 c)"
    unfolding hx_fol_def by blast
  show ?thesis
  proof (cases w)
    case Nil
    with c have "c = hx_gt \<or> c = hx_slash" by auto
    then show ?thesis using R Nil hx_special_not_word by auto
  next
    case (Cons x w')
    from hx_ows_hd[OF w] Cons have "horizontal x \<or> x = hx_lf" by simp
    then show ?thesis using R Cons hx_special_not_word by auto
  qed
qed

lemma hx_fol_good:
  "hx_fol R \<Longrightarrow> (R = [] \<or> \<not> hx_unq (hd R)) \<or>
      (\<exists>R'. R = hx_slash # R' \<and> (R' = [] \<or> \<not> hx_unq (hd R')))"
proof -
  assume "hx_fol R"
  then obtain w c R' where w: "html_ows w" and R: "R = w @ c # R'"
    and c: "c = hx_gt \<or> (c = hx_slash \<and> (\<exists>R''. R' = hx_gt # R'')) \<or> (w \<noteq> [] \<and> hx_attr0 c)"
    unfolding hx_fol_def by blast
  show ?thesis
  proof (cases w)
    case Nil
    with c show ?thesis
    proof (elim disjE conjE exE)
      assume "c = hx_gt"
      then show ?thesis using R Nil by (auto simp: hx_unq_def)
    next
      fix R'' assume "c = hx_slash" "R' = hx_gt # R''"
      then show ?thesis using R Nil by (auto simp: hx_unq_def)
    next
      assume "w \<noteq> []" with Nil show ?thesis by simp
    qed
  next
    case (Cons x w')
    from hx_ows_hd[OF w] Cons have "horizontal x \<or> x = hx_lf" by simp
    then show ?thesis using R Cons by (auto simp: hx_unq_def)
  qed
qed

lemma hx_dropWhile_attrch:
  "list_all hx_attrch cs \<Longrightarrow> (z = [] \<or> \<not> hx_attrch (hd z)) \<Longrightarrow>
    dropWhile hx_attrch (cs @ z) = z"
  by (induction cs) (auto, cases z, auto)

lemma hx_spec_head:
  "html_attr_spec s \<Longrightarrow> \<exists>x s1. s = x # s1 \<and> \<not> hx_attrch x"
proof -
  assume "html_attr_spec s"
  then obtain w1 w2 v where s: "s = w1 @ ascii ''='' @ w2 @ v" and w1: "html_ows w1"
    unfolding html_attr_spec_def by blast
  show ?thesis
  proof (cases w1)
    case Nil
    with s show ?thesis using hx_special_not_word by auto
  next
    case (Cons x w')
    from hx_ows_hd[OF w1] Cons have "horizontal x \<or> x = hx_lf" by simp
    then show ?thesis using s Cons hx_special_not_word by auto
  qed
qed

lemma hx_attr_val_sound:
  "hx_attr_val r3 = HxNext r \<Longrightarrow> \<exists>s. r3 = s @ r \<and> (s = [] \<or> html_attr_spec s)"
proof -
  assume h: "hx_attr_val r3 = HxNext r"
  obtain w1 where w1: "r3 = w1 @ hx_ows r3" "html_ows w1" using hx_ows_split by blast
  show ?thesis
  proof (cases "hx_ows r3")
    case Nil
    with h show ?thesis by (intro exI[of _ "[]"]) (simp add: hx_attr_val_def)
  next
    case (Cons d r5)
    show ?thesis
    proof (cases "d = hx_eq")
      case True
      with h Cons obtain r6 where v: "hx_value (hx_ows r5) = Some r6" and r: "r = r6"
        by (auto simp: hx_attr_val_def split: option.splits)
      obtain w2 where w2: "r5 = w2 @ hx_ows r5" "html_ows w2" using hx_ows_split by blast
      from hx_value_sound[OF v] obtain val where val: "hx_ows r5 = val @ r6" "html_attr_value val"
        by blast
      have "r3 = (w1 @ ascii ''='' @ w2 @ val) @ r"
        using w1 Cons True w2 val r by simp
      moreover have "html_attr_spec (w1 @ ascii ''='' @ w2 @ val)"
        unfolding html_attr_spec_def using w1(2) w2(2) val(2) by blast
      ultimately show ?thesis by blast
    next
      case False
      with h Cons show ?thesis by (intro exI[of _ "[]"]) (simp add: hx_attr_val_def)
    qed
  qed
qed

lemma hx_attr_step_sound:
  "hx_attr_step xs = HxNext r \<Longrightarrow> \<exists>a. xs = a @ r \<and> html_attribute a"
proof -
  assume h: "hx_attr_step xs = HxNext r"
  obtain w where w: "xs = w @ hx_ows xs" "html_ows w" using hx_ows_split by blast
  show ?thesis
  proof (cases "hx_ows xs")
    case Nil
    with h show ?thesis by (simp add: hx_attr_step_def)
  next
    case (Cons c r2)
    with h have lt: "length (c # r2) < length xs" and c0: "hx_attr0 c"
      and v: "hx_attr_val (dropWhile hx_attrch r2) = HxNext r"
      by (auto simp: hx_attr_step_def split: if_splits)
    from hx_attr_val_sound[OF v] obtain s where s: "dropWhile hx_attrch r2 = s @ r"
      and sp: "s = [] \<or> html_attr_spec s" by blast
    let ?n = "c # takeWhile hx_attrch r2"
    have wne: "w \<noteq> []" using lt w Cons by auto
    have r2: "r2 = takeWhile hx_attrch r2 @ dropWhile hx_attrch r2" by simp
    have "xs = (w @ ?n @ s) @ r" using w Cons r2 s by simp
    moreover have "html_attribute (w @ ?n @ s)"
      unfolding html_attribute_def html_ws_def html_attr_name_def
      using w(2) wne c0 sp
      by (intro exI[of _ w] exI[of _ ?n] exI[of _ s])
         (auto simp: hx_attr0_iff hx_attrch_iff list_all_iff dest: set_takeWhileD)
    ultimately show ?thesis by blast
  qed
qed


lemma hx_attr_val_complete:
  assumes s: "s = [] \<or> html_attr_spec s" and fol: "hx_fol R"
  shows "\<exists>R2. hx_attr_val (s @ R) = HxNext R2 \<and> (R2 = R \<or> R = hx_slash # R2)"
  using s
proof
  assume s0: "s = []"
  from hx_fol_ows[OF fol] obtain c R' where o: "hx_ows R = c # R'"
    and c: "c = hx_gt \<or> c = hx_slash \<or> hx_attr0 c" by blast
  have "c \<noteq> hx_eq" using c hx_word_not_special(5)[of c] by auto
  with s0 o show ?thesis by (intro exI[of _ R]) (simp add: hx_attr_val_def)
next
  assume sp: "html_attr_spec s"
  then obtain w1 w2 v where s: "s = w1 @ ascii ''='' @ w2 @ v" and w1: "html_ows w1"
    and w2: "html_ows w2" and v: "html_attr_value v"
    unfolding html_attr_spec_def by blast
  from html_attr_value_hd[OF v] have vne: "v \<noteq> []" and vh: "\<not> horizontal (hd v)" "hd v \<noteq> hx_lf"
    by simp_all
  have o1: "hx_ows (w1 @ hx_eq # (w2 @ v @ R)) = hx_eq # (w2 @ v @ R)"
    by (rule hx_ows_exact[OF w1]) simp
  have hv: "hd (v @ R) = hd v" using vne by simp
  have o2: "hx_ows (w2 @ (v @ R)) = v @ R"
    by (rule hx_ows_exact[OF w2]) (use vne vh hv in \<open>cases v; auto\<close>)
  from hx_value_complete[OF v hx_fol_good[OF fol]] obtain R2 where
    val: "hx_value (v @ R) = Some R2" and r2: "R2 = R \<or> R = hx_slash # R2" by blast
  have "s @ R = w1 @ hx_eq # (w2 @ v @ R)" using s by simp
  then show ?thesis using o1 o2 val r2 by (intro exI[of _ R2]) (simp add: hx_attr_val_def)
qed

lemma hx_attr_step_complete:
  assumes a: "html_attribute a" and fol: "hx_fol R"
  shows "\<exists>R2. hx_attr_step (a @ R) = HxNext R2 \<and> (R2 = R \<or> R = hx_slash # R2)"
proof -
  from a obtain w n s where aw: "a = w @ n @ s" and ws: "html_ws w" and nm: "html_attr_name n"
    and sp: "s = [] \<or> html_attr_spec s" unfolding html_attribute_def by blast
  from nm obtain c cs where n: "n = c # cs" and c0: "hx_attr0 c" and cs: "list_all hx_attrch cs"
    unfolding html_attr_name_def by (auto simp: hx_attr0_iff hx_attrch_iff list_all_iff)
  from ws have wne: "w \<noteq> []" and wo: "html_ows w" by (simp_all add: html_ws_def)
  have cnws: "\<not> horizontal c \<and> c \<noteq> hx_lf" using c0 hx_word_not_special(1,2)[of c] by blast
  have o: "hx_ows (w @ c # (cs @ s @ R)) = c # (cs @ s @ R)"
    by (rule hx_ows_exact[OF wo]) (use cnws in simp)
  have hz: "\<exists>z. s @ R = z \<and> (z = [] \<or> \<not> hx_attrch (hd z))"
  proof (cases "s = []")
    case True
    from hx_fol_head[OF fol] obtain x R1 where "R = x # R1" "\<not> hx_attrch x" by blast
    with True show ?thesis by auto
  next
    case False
    with sp have "html_attr_spec s" by simp
    from hx_spec_head[OF this] obtain x s1 where "s = x # s1" "\<not> hx_attrch x" by blast
    then show ?thesis by auto
  qed
  have dw: "dropWhile hx_attrch (cs @ s @ R) = s @ R"
    by (rule hx_dropWhile_attrch[OF cs]) (use hz in simp)
  from hx_attr_val_complete[OF sp fol] obtain R2 where
    v: "hx_attr_val (s @ R) = HxNext R2" and r2: "R2 = R \<or> R = hx_slash # R2" by blast
  have "length (c # cs @ s @ R) < length (w @ c # (cs @ s @ R))" using wne by (cases w) auto
  then show ?thesis using aw n o dw v r2 c0
    by (intro exI[of _ R2]) (simp add: hx_attr_step_def)
qed

lemma hx_attrs_sound:
  "hx_attrs xs = Some r \<Longrightarrow> \<exists>as. xs = concat as @ r \<and> list_all html_attribute as"
proof (induction xs rule: hx_attrs.induct)
  case (1 xs)
  show ?case
  proof (cases "hx_attr_step xs")
    case HxStop
    with 1(2) show ?thesis by (intro exI[of _ "[]"]) (simp add: hx_attrs.simps[of xs])
  next
    case HxFail
    with 1(2) show ?thesis by (simp add: hx_attrs.simps[of xs])
  next
    case (HxNext r')
    with 1(2) have r': "hx_attrs r' = Some r" by (simp add: hx_attrs.simps[of xs])
    from 1(1)[OF HxNext r'] obtain as where as: "r' = concat as @ r" "list_all html_attribute as"
      by blast
    from hx_attr_step_sound[OF HxNext] obtain a where a: "xs = a @ r'" "html_attribute a" by blast
    show ?thesis using a as by (intro exI[of _ "a # as"]) simp
  qed
qed

definition hx_closer :: "source \<Rightarrow> source \<Rightarrow> bool" where
  "hx_closer T R0 = (\<exists>w sl. html_ows w \<and> (sl = [] \<or> sl = [hx_slash]) \<and>
      T = w @ sl @ [hx_gt] @ R0)"

lemma hx_closer_fol: "hx_closer T R0 \<Longrightarrow> hx_fol T"
  unfolding hx_closer_def hx_fol_def
  by (elim exE conjE disjE) auto

lemma hx_attrs_stop:
  assumes "hx_fol T" "hx_ows T = c # R'" "c = hx_gt \<or> c = hx_slash"
  shows "hx_attrs T = Some T"
proof -
  have "\<not> hx_attr0 c" using assms(3)
    by (auto simp: hx_attr0_def ascii_alpha_def hx_gt_def hx_slash_def hx_ch_def hx_lf_def
        point_inject[symmetric])
  then have "hx_attr_step T = HxStop" using assms(2) by (simp add: hx_attr_step_def)
  then show ?thesis by (simp add: hx_attrs.simps[of T])
qed

lemma hx_attrs_complete:
  "list_all html_attribute as \<Longrightarrow> hx_closer T R0 \<Longrightarrow>
    \<exists>r1. hx_attrs (concat as @ T) = Some r1 \<and> hx_tail (hx_ows r1) = Some R0"
proof (induction as)
  case Nil
  from Nil(2) obtain w sl where w: "html_ows w" and sl: "sl = [] \<or> sl = [hx_slash]"
    and T: "T = w @ sl @ [hx_gt] @ R0" unfolding hx_closer_def by blast
  have o: "hx_ows T = sl @ hx_gt # R0"
  proof -
    have "hx_ows (w @ (sl @ [hx_gt] @ R0)) = sl @ [hx_gt] @ R0"
      by (rule hx_ows_exact[OF w]) (use sl in auto)
    then show ?thesis using T by simp
  qed
  from sl o have "\<exists>c R'. hx_ows T = c # R' \<and> (c = hx_gt \<or> c = hx_slash)" by auto
  then obtain c R' where "hx_ows T = c # R'" "c = hx_gt \<or> c = hx_slash" by blast
  from hx_attrs_stop[OF hx_closer_fol[OF Nil(2)] this] have a: "hx_attrs T = Some T" .
  have "hx_tail (hx_ows T) = Some R0" using sl o by (auto simp: hx_tail_def)
  then show ?case using a by simp
next
  case (Cons a as')
  let ?R = "concat as' @ T"
  have a: "html_attribute a" and as': "list_all html_attribute as'" using Cons(2) by simp_all
  have fol: "hx_fol ?R"
  proof (cases as')
    case Nil
    then show ?thesis using hx_closer_fol[OF Cons(3)] by simp
  next
    case (Cons a' as'')
    from as' Cons have a': "html_attribute a'" by simp
    then obtain w n s where aw: "a' = w @ n @ s" and ws: "html_ws w" and nm: "html_attr_name n"
      unfolding html_attribute_def by blast
    from nm obtain c cs where n: "n = c # cs" and c0: "hx_attr0 c"
      unfolding html_attr_name_def by (auto simp: hx_attr0_iff)
    from ws have "w \<noteq> []" "html_ows w" by (simp_all add: html_ws_def)
    then show ?thesis using aw n c0 Cons
      unfolding hx_fol_def by (intro exI[of _ w] exI[of _ c] exI[of _ "cs @ s @ concat as'' @ T"]) simp
  qed
  from hx_attr_step_complete[OF a fol] obtain R2 where
    st: "hx_attr_step (a @ ?R) = HxNext R2" and r2: "R2 = ?R \<or> ?R = hx_slash # R2" by blast
  have eq: "concat (a # as') @ T = a @ ?R" by simp
  from r2 show ?case
  proof
    assume "R2 = ?R"
    from Cons(1)[OF as' Cons(3)] obtain r1 where "hx_attrs ?R = Some r1" "hx_tail (hx_ows r1) = Some R0"
      by blast
    then show ?thesis using st \<open>R2 = ?R\<close> eq by (intro exI[of _ r1]) (simp add: hx_attrs.simps[of "a @ ?R"])
  next
    assume sl: "?R = hx_slash # R2"
    have as0: "as' = []"
    proof (rule ccontr)
      assume "as' \<noteq> []"
      then obtain a' as'' where as'e: "as' = a' # as''" by (cases as') auto
      from as' as'e have "html_attribute a'" by simp
      then obtain w n s where aw: "a' = w @ n @ s" and ws: "html_ws w" and nm: "html_attr_name n"
        unfolding html_attribute_def by blast
      from nm obtain c cs where "n = c # cs" and c0: "hx_attr0 c"
        unfolding html_attr_name_def by (auto simp: hx_attr0_iff)
      from ws have wne: "w \<noteq> []" and wo: "html_ows w" by (simp_all add: html_ws_def)
      from hx_ows_hd[OF wo wne] have "horizontal (hd w) \<or> hd w = hx_lf" .
      moreover have "hd (concat as' @ T) = hd w" using as'e aw wne by (cases w) auto
      moreover have "hd (concat as' @ T) = hx_slash" using sl by simp
      ultimately show False
        by (auto simp: horizontal_def hx_slash_def hx_lf_def hx_ch_def point_inject[symmetric])
    qed
    with sl have T: "T = hx_slash # R2" by simp
    from Cons(3) obtain w sl' where w: "html_ows w" and sl': "sl' = [] \<or> sl' = [hx_slash]"
      and Te: "T = w @ sl' @ [hx_gt] @ R0" unfolding hx_closer_def by blast
    have wn: "w = []"
    proof (cases w)
      case (Cons x w')
      from hx_ows_hd[OF w] Cons have "horizontal x \<or> x = hx_lf" by simp
      moreover have "x = hx_slash" using T Te Cons by simp
      ultimately show ?thesis
        by (auto simp: horizontal_def hx_slash_def hx_lf_def hx_ch_def point_inject[symmetric])
    qed simp
    have "sl' = [hx_slash]" using sl' T Te wn
      by (auto simp: hx_gt_def hx_slash_def hx_ch_def point_inject[symmetric])
    with Te wn T have R2: "R2 = hx_gt # R0" by simp
    have o: "hx_ows R2 = R2" by (simp add: R2 hx_ows_def)
    have fol2: "hx_fol R2" unfolding hx_fol_def R2
      by (intro exI[of _ "[]"] exI[of _ hx_gt] exI[of _ R0]) (simp add: html_ows_def)
    have "hx_attrs R2 = Some R2"
      by (rule hx_attrs_stop[OF fol2, of hx_gt R0]) (simp_all add: R2 hx_ows_def)
    moreover have "hx_tail (hx_ows R2) = Some R0" using o R2 by (simp add: hx_tail_def)
    ultimately show ?thesis using st as0 eq
      by (intro exI[of _ R2]) (simp add: hx_attrs.simps[of "a @ T"])
  qed
qed


subsection \<open>Open and closing tags\<close>

lemma hx_tail_sound:
  "hx_tail z = Some r \<Longrightarrow> z = [hx_gt] @ r \<or> z = [hx_slash, hx_gt] @ r"
  by (auto simp: hx_tail_def split: list.splits if_splits)

lemma hx_fol_concat:
  "list_all html_attribute as \<Longrightarrow> hx_closer T R0 \<Longrightarrow> hx_fol (concat as @ T)"
proof (cases as)
  case Nil
  then show "hx_closer T R0 \<Longrightarrow> ?thesis" by (simp add: hx_closer_fol)
next
  case (Cons a' as'')
  assume h: "list_all html_attribute as"
  from h Cons have "html_attribute a'" by simp
  then obtain w n s where aw: "a' = w @ n @ s" and ws: "html_ws w" and nm: "html_attr_name n"
    unfolding html_attribute_def by blast
  from nm obtain c cs where n: "n = c # cs" and c0: "hx_attr0 c"
    unfolding html_attr_name_def by (auto simp: hx_attr0_iff)
  from ws have "w \<noteq> []" "html_ows w" by (simp_all add: html_ws_def)
  then show ?thesis using aw n c0 Cons
    unfolding hx_fol_def
    by (intro exI[of _ w] exI[of _ c] exI[of _ "cs @ s @ concat as'' @ T"]) simp
qed

lemma hx_dropWhile_tagch:
  "list_all hx_tagch cs \<Longrightarrow> (z = [] \<or> \<not> hx_tagch (hd z)) \<Longrightarrow>
    dropWhile hx_tagch (cs @ z) = z \<and> takeWhile hx_tagch (cs @ z) = cs"
proof (induction cs)
  case Nil
  then show ?case by (cases z) auto
next
  case (Cons x cs)
  then show ?case by auto
qed

lemma html_tag_name_cons:
  "html_tag_name nm \<Longrightarrow> \<exists>d cs. nm = d # cs \<and> ascii_alpha d \<and> list_all hx_tagch cs"
  by (auto simp: html_tag_name_def hx_tagch_iff list_all_iff)

lemma hx_open_sound:
  assumes "hx_open xs = Some r"
  shows "\<exists>L nm. xs = L @ r \<and> html_open_named nm L \<and> nm = hx_open_name xs"
proof -
  from assms obtain c d rest where xs: "xs = c # d # rest" and c: "c = hx_lt" and d: "ascii_alpha d"
    by (auto simp: hx_open_def split: list.splits if_splits)
  with assms obtain r1 where r1: "hx_attrs (dropWhile hx_tagch rest) = Some r1"
    and t: "hx_tail (hx_ows r1) = Some r"
    by (auto simp: hx_open_def split: option.splits)
  from hx_attrs_sound[OF r1] obtain as where as: "dropWhile hx_tagch rest = concat as @ r1"
    and al: "list_all html_attribute as" by blast
  obtain w where w: "r1 = w @ hx_ows r1" "html_ows w" using hx_ows_split by blast
  let ?nm = "d # takeWhile hx_tagch rest"
  have nm: "html_tag_name ?nm"
    unfolding html_tag_name_def using d by (auto simp: hx_tagch_iff list_all_iff dest: set_takeWhileD)
  have rest: "rest = takeWhile hx_tagch rest @ dropWhile hx_tagch rest" by simp
  from hx_tail_sound[OF t] show ?thesis
  proof
    assume e: "hx_ows r1 = [hx_gt] @ r"
    have "html_open_named ?nm ([hx_lt] @ ?nm @ concat as @ w @ [] @ [hx_gt])"
      unfolding html_open_named_def using nm al w(2)
      by (intro exI[of _ as] exI[of _ w] exI[of _ "[]"]) simp
    moreover have "xs = ([hx_lt] @ ?nm @ concat as @ w @ [] @ [hx_gt]) @ r"
      using xs c as w e rest by simp
    ultimately show ?thesis using xs by (intro exI[of _ "[hx_lt] @ ?nm @ concat as @ w @ [] @ [hx_gt]"] exI[of _ ?nm])
      (simp add: hx_open_name_def)
  next
    assume e: "hx_ows r1 = [hx_slash, hx_gt] @ r"
    have "html_open_named ?nm ([hx_lt] @ ?nm @ concat as @ w @ [hx_slash] @ [hx_gt])"
      unfolding html_open_named_def using nm al w(2)
      by (intro exI[of _ as] exI[of _ w] exI[of _ "[hx_slash]"]) simp
    moreover have "xs = ([hx_lt] @ ?nm @ concat as @ w @ [hx_slash] @ [hx_gt]) @ r"
      using xs c as w e rest by simp
    ultimately show ?thesis using xs by (intro exI[of _ "[hx_lt] @ ?nm @ concat as @ w @ [hx_slash] @ [hx_gt]"] exI[of _ ?nm])
      (simp add: hx_open_name_def)
  qed
qed

lemma hx_open_complete:
  assumes "html_open_named nm L"
  shows "hx_open (L @ R) = Some R \<and> hx_open_name (L @ R) = nm"
proof -
  from assms obtain as w sl where tn: "html_tag_name nm" and al: "list_all html_attribute as"
    and w: "html_ows w" and sl: "sl = [] \<or> sl = ascii ''/''"
    and L: "L = ascii ''<'' @ nm @ concat as @ w @ sl @ ascii ''>''"
    unfolding html_open_named_def by blast
  from html_tag_name_cons[OF tn] obtain d cs where nm: "nm = d # cs" and d: "ascii_alpha d"
    and cs: "list_all hx_tagch cs" by blast
  let ?T = "w @ sl @ [hx_gt] @ R"
  have cl: "hx_closer ?T R" unfolding hx_closer_def using w sl by (intro exI[of _ w] exI[of _ sl]) auto
  from hx_fol_head[OF hx_fol_concat[OF al cl]] obtain x Z where Z: "concat as @ ?T = x # Z"
    and nt: "\<not> hx_tagch x" by blast
  have dt: "dropWhile hx_tagch (cs @ concat as @ ?T) = concat as @ ?T \<and>
      takeWhile hx_tagch (cs @ concat as @ ?T) = cs"
    by (rule hx_dropWhile_tagch[OF cs]) (use Z nt in simp)
  from hx_attrs_complete[OF al cl] obtain r1 where r1: "hx_attrs (concat as @ ?T) = Some r1"
    and t: "hx_tail (hx_ows r1) = Some R" by blast
  have LR: "L @ R = hx_lt # d # (cs @ concat as @ ?T)" using L nm by simp
  show ?thesis using LR dt r1 t d nm
    by (simp add: hx_open_def hx_open_name_def)
qed

lemma hx_close_sound:
  assumes "hx_close xs = Some r"
  shows "\<exists>L. xs = L @ r \<and> html_closing_tag L"
proof -
  from assms obtain c s d rest where xs: "xs = c # s # d # rest" and c: "c = hx_lt" and s: "s = hx_slash"
    and d: "ascii_alpha d"
    by (auto simp: hx_close_def split: list.splits if_splits)
  with assms have o: "hx_ows (dropWhile hx_tagch rest) = hx_gt # r"
    by (auto simp: hx_close_def split: list.splits if_splits)
  obtain w where w: "dropWhile hx_tagch rest = w @ hx_ows (dropWhile hx_tagch rest)" "html_ows w"
    using hx_ows_split by blast
  let ?nm = "d # takeWhile hx_tagch rest"
  have nm: "html_tag_name ?nm"
    unfolding html_tag_name_def using d by (auto simp: hx_tagch_iff list_all_iff dest: set_takeWhileD)
  have rest: "rest = takeWhile hx_tagch rest @ dropWhile hx_tagch rest" by simp
  have "html_closing_tag (ascii ''</'' @ ?nm @ w @ ascii ''>'')"
    unfolding html_closing_tag_def using nm w(2) by (intro exI[of _ ?nm] exI[of _ w]) simp
  moreover have "xs = (ascii ''</'' @ ?nm @ w @ ascii ''>'') @ r"
    using xs c s w o rest by (simp add: ascii_cons2)
  ultimately show ?thesis by blast
qed

lemma hx_close_complete:
  assumes "html_closing_tag L"
  shows "hx_close (L @ R) = Some R"
proof -
  from assms obtain nm w where tn: "html_tag_name nm" and w: "html_ows w"
    and L: "L = ascii ''</'' @ nm @ w @ ascii ''>''" unfolding html_closing_tag_def by blast
  from html_tag_name_cons[OF tn] obtain d cs where nm: "nm = d # cs" and d: "ascii_alpha d"
    and cs: "list_all hx_tagch cs" by blast
  have hd: "w @ hx_gt # R = [] \<or> \<not> hx_tagch (hd (w @ hx_gt # R))"
  proof (cases w)
    case Nil
    then show ?thesis using hx_special_not_word[of hx_gt] by simp
  next
    case (Cons x w')
    from hx_ows_hd[OF w] Cons have "horizontal x \<or> x = hx_lf" by simp
    then show ?thesis using Cons hx_special_not_word[of x] by auto
  qed
  have dt: "dropWhile hx_tagch (cs @ w @ hx_gt # R) = w @ hx_gt # R"
    using hx_dropWhile_tagch[OF cs hd] by simp
  have o: "hx_ows (w @ hx_gt # R) = hx_gt # R"
    by (rule hx_ows_exact[OF w]) simp
  have LR: "L @ R = hx_lt # hx_slash # d # (cs @ w @ hx_gt # R)"
    using L nm by (simp add: ascii_cons2)
  show ?thesis using LR dt o d by (simp add: hx_close_def)
qed


subsection \<open>Comments, processing instructions, CDATA and declarations\<close>

lemma hx_marker_sound:
  assumes "hx_prefix P xs" "length P = n" "hx_find pat (drop n xs) = Some r" "pat \<noteq> []"
  shows "\<exists>b. xs = P @ b @ pat @ r \<and> \<not> html_contains b pat"
proof -
  from assms(1) obtain Y where Y: "xs = P @ Y" by (auto simp: hx_prefix_iff html_begins_def)
  with assms(2,3) have "hx_find pat Y = Some r" by simp
  from hx_find_sound[OF this assms(4)] obtain b where "Y = b @ pat @ r" "\<not> html_contains b pat" by blast
  with Y show ?thesis by auto
qed

lemma hx_marker_complete:
  assumes "length P = n" "pat \<noteq> []" "last pat \<notin> set (butlast pat)" "\<not> html_contains b pat"
  shows "hx_prefix P (P @ b @ pat @ R) \<and> hx_find pat (drop n (P @ b @ pat @ R)) = Some R"
  using hx_find_exact[OF assms(2,3,4), of R] assms(1) by (simp add: hx_prefix_def)

lemma ascii_ne_Nil: "s \<noteq> [] \<Longrightarrow> ascii s \<noteq> []"
  by (simp add: ascii_def)

lemma hx_pi_sound: "hx_pi xs = Some r \<Longrightarrow> \<exists>L. xs = L @ r \<and> html_pi L"
proof -
  assume h: "hx_pi xs = Some r"
  then have p: "hx_prefix (ascii ''<?'') xs" and f: "hx_find (ascii ''?>'') (drop 2 xs) = Some r"
    by (auto simp: hx_pi_def split: if_splits)
  have lp: "length (ascii ''<?'') = 2" by (simp add: ascii_def)
  from hx_marker_sound[OF p lp f] ascii_ne_Nil[of "''?>''"]
  obtain b where "xs = ascii ''<?'' @ b @ ascii ''?>'' @ r"
    and "\<not> html_contains b (ascii ''?>'')" by auto
  then show ?thesis unfolding html_pi_def by (intro exI[of _ "ascii ''<?'' @ b @ ascii ''?>''"]) auto
qed

lemma hx_pi_complete: "html_pi L \<Longrightarrow> hx_pi (L @ R) = Some R"
proof -
  assume "html_pi L"
  then obtain b where L: "L = ascii ''<?'' @ b @ ascii ''?>''" and nc: "\<not> html_contains b (ascii ''?>'')"
    unfolding html_pi_def by blast
  have lp: "length (ascii ''<?'') = 2" by (simp add: ascii_def)
  have lu: "last (ascii ''?>'') \<notin> set (butlast (ascii ''?>''))" by (simp add: ascii_def)
  from hx_marker_complete[OF lp ascii_ne_Nil lu nc, of R]
  have "hx_prefix (ascii ''<?'') (ascii ''<?'' @ b @ ascii ''?>'' @ R)"
    "hx_find (ascii ''?>'') (drop 2 (ascii ''<?'' @ b @ ascii ''?>'' @ R)) = Some R" by auto
  then show ?thesis using L by (simp add: hx_pi_def)
qed

lemma hx_cdata_sound: "hx_cdata xs = Some r \<Longrightarrow> \<exists>L. xs = L @ r \<and> html_cdata L"
proof -
  assume h: "hx_cdata xs = Some r"
  then have p: "hx_prefix (ascii ''<![CDATA['') xs"
    and f: "hx_find (ascii '']]>'') (drop 9 xs) = Some r"
    by (auto simp: hx_cdata_def split: if_splits)
  have lp: "length (ascii ''<![CDATA['') = 9" by (simp add: ascii_def)
  from hx_marker_sound[OF p lp f] ascii_ne_Nil[of "'']]>''"]
  obtain b where "xs = ascii ''<![CDATA['' @ b @ ascii '']]>'' @ r"
    and "\<not> html_contains b (ascii '']]>'')" by auto
  then show ?thesis unfolding html_cdata_def
    by (intro exI[of _ "ascii ''<![CDATA['' @ b @ ascii '']]>''"]) auto
qed

lemma hx_cdata_complete: "html_cdata L \<Longrightarrow> hx_cdata (L @ R) = Some R"
proof -
  assume "html_cdata L"
  then obtain b where L: "L = ascii ''<![CDATA['' @ b @ ascii '']]>''"
    and nc: "\<not> html_contains b (ascii '']]>'')" unfolding html_cdata_def by blast
  have lp: "length (ascii ''<![CDATA['') = 9" by (simp add: ascii_def)
  have lu: "last (ascii '']]>'') \<notin> set (butlast (ascii '']]>''))" by (simp add: ascii_def)
  from hx_marker_complete[OF lp ascii_ne_Nil lu nc, of R]
  have "hx_prefix (ascii ''<![CDATA['') (ascii ''<![CDATA['' @ b @ ascii '']]>'' @ R)"
    "hx_find (ascii '']]>'') (drop 9 (ascii ''<![CDATA['' @ b @ ascii '']]>'' @ R)) = Some R" by auto
  then show ?thesis using L by (simp add: hx_cdata_def)
qed

lemma hx_comment_sound: "hx_comment xs = Some r \<Longrightarrow> \<exists>L. xs = L @ r \<and> html_comment L"
proof -
  assume h: "hx_comment xs = Some r"
  show ?thesis
  proof (cases "hx_prefix (ascii ''<!-->'') xs")
    case True
    then obtain Y where Y: "xs = ascii ''<!-->'' @ Y" by (auto simp: hx_prefix_iff html_begins_def)
    with h True have "r = Y" by (simp add: hx_comment_def)
    with Y show ?thesis by (intro exI[of _ "ascii ''<!-->''"]) (simp add: html_comment_def)
  next
    case F1: False
    show ?thesis
    proof (cases "hx_prefix (ascii ''<!--->'') xs")
      case True
      then obtain Y where Y: "xs = ascii ''<!--->'' @ Y" by (auto simp: hx_prefix_iff html_begins_def)
      with h True F1 have "r = Y" by (simp add: hx_comment_def)
      with Y show ?thesis by (intro exI[of _ "ascii ''<!--->''"]) (simp add: html_comment_def)
    next
      case F2: False
      show ?thesis
      proof (cases "hx_prefix (ascii ''<!--'') xs")
        case True
        with h F1 F2 have f: "hx_find (ascii ''-->'') (drop 4 xs) = Some r"
          by (simp add: hx_comment_def)
        have lp: "length (ascii ''<!--'') = 4" by (simp add: ascii_def)
        from hx_marker_sound[OF True lp f] ascii_ne_Nil[of "''-->''"] obtain b where
          "xs = ascii ''<!--'' @ b @ ascii ''-->'' @ r" "\<not> html_contains b (ascii ''-->'')" by auto
        then show ?thesis unfolding html_comment_def
          by (intro exI[of _ "ascii ''<!--'' @ b @ ascii ''-->''"]) auto
      next
        case False
        with h F1 F2 show ?thesis by (simp add: hx_comment_def)
      qed
    qed
  qed
qed

lemma hx_comment_complete:
  "html_comment L \<Longrightarrow> \<exists>r2. hx_comment (L @ R) = Some r2 \<and> length R \<le> length r2"
proof -
  assume "html_comment L"
  then consider (a) "L = ascii ''<!-->''" | (b) "L = ascii ''<!--->''"
    | (c) b where "L = ascii ''<!--'' @ b @ ascii ''-->''" "\<not> html_contains b (ascii ''-->'')"
    unfolding html_comment_def by blast
  then show ?thesis
  proof cases
    case a
    then show ?thesis
      by (intro exI[of _ R]) (simp add: hx_comment_def hx_prefix_def ascii_def)
  next
    case b
    then show ?thesis
      by (intro exI[of _ R]) (simp add: hx_comment_def hx_prefix_def ascii_def)
  next
    case (c b)
    have lL: "length L = length b + 7" using c(1) by simp
    show ?thesis
    proof (cases "hx_prefix (ascii ''<!-->'') (L @ R)")
      case True
      then show ?thesis using lL by (intro exI[of _ "drop 5 (L @ R)"]) (simp add: hx_comment_def)
    next
      case F1: False
      show ?thesis
      proof (cases "hx_prefix (ascii ''<!--->'') (L @ R)")
        case True
        then show ?thesis using lL F1 by (intro exI[of _ "drop 6 (L @ R)"]) (simp add: hx_comment_def)
      next
        case F2: False
        have lp: "length (ascii ''<!--'') = 4" by (simp add: ascii_def)
        have lu: "last (ascii ''-->'') \<notin> set (butlast (ascii ''-->''))" by (simp add: ascii_def)
        from hx_marker_complete[OF lp ascii_ne_Nil lu c(2), of R]
        have p: "hx_prefix (ascii ''<!--'') (ascii ''<!--'' @ b @ ascii ''-->'' @ R)"
          and f: "hx_find (ascii ''-->'') (drop 4 (ascii ''<!--'' @ b @ ascii ''-->'' @ R)) = Some R"
          by auto
        have LR: "L @ R = ascii ''<!--'' @ b @ ascii ''-->'' @ R" using c(1) by simp
        show ?thesis using F1 F2 p f LR by (intro exI[of _ R]) (simp add: hx_comment_def)
      qed
    qed
  qed
qed

lemma hx_decl_sound: "hx_decl xs = Some r \<Longrightarrow> \<exists>L. xs = L @ r \<and> html_declaration L"
proof -
  assume h: "hx_decl xs = Some r"
  then obtain c b d rest y where xs: "xs = c # b # d # rest" and c: "c = hx_lt" and b: "b = hx_bang"
    and d: "ascii_alpha d" and w: "dropWhile (\<lambda>e. e \<noteq> hx_gt) rest = y # r"
    by (auto simp: hx_decl_def split: list.splits if_splits)
  have y: "y = hx_gt" using hd_dropWhile[of "\<lambda>e. e \<noteq> hx_gt" rest] w by simp
  let ?b = "takeWhile (\<lambda>e. e \<noteq> hx_gt) rest"
  have rest: "rest = ?b @ hx_gt # r" using w y by (metis takeWhile_dropWhile_id)
  have nb: "hx_gt \<notin> set ?b" by (auto dest: set_takeWhileD)
  have "html_declaration ([hx_lt, hx_bang] @ [d] @ ?b @ [hx_gt])"
    unfolding html_declaration_def using d nb
    by (intro exI[of _ d] exI[of _ ?b]) (simp add: ascii_cons2 hx_chars_html)
  moreover have "xs = ([hx_lt, hx_bang] @ [d] @ ?b @ [hx_gt]) @ r" using xs c b rest by simp
  ultimately show ?thesis by blast
qed

lemma hx_decl_complete: "html_declaration L \<Longrightarrow> hx_decl (L @ R) = Some R"
proof -
  assume "html_declaration L"
  then obtain c b where L: "L = ascii ''<!'' @ [c] @ b @ ascii ''>''" and c: "ascii_alpha c"
    and nb: "html_ch (CHR ''>'') \<notin> set b" unfolding html_declaration_def by blast
  have "dropWhile (\<lambda>e. e \<noteq> hx_gt) (b @ hx_gt # R) = hx_gt # R"
    using nb by (induction b) (auto simp: hx_chars_html)
  then show ?thesis using L c by (simp add: hx_decl_def ascii_cons2)
qed


subsection \<open>Inline lexeme\<close>

lemma hx_not_alpha [simp]:
  "\<not> ascii_alpha hx_slash" "\<not> ascii_alpha hx_quest" "\<not> ascii_alpha hx_bang"
  "\<not> ascii_alpha (scalar_of 91)" "\<not> ascii_alpha (scalar_of 45)"
  by (simp_all add: ascii_alpha_def)

lemma hx_ne2 [simp]:
  "hx_quest \<noteq> hx_slash" "hx_slash \<noteq> hx_quest" "hx_bang \<noteq> hx_slash" "hx_slash \<noteq> hx_bang"
  "hx_bang \<noteq> hx_quest" "hx_quest \<noteq> hx_bang"
  by (simp_all add: point_inject[symmetric])

lemma ascii_heads:
  "ascii ''<?'' = [hx_lt, hx_quest]"
  by (simp add: ascii_def hx_lt_def hx_quest_def hx_ch_def)

lemma hx_lex_alpha:
  "xs = hx_lt # d # t \<Longrightarrow> ascii_alpha d \<Longrightarrow> hx_lexeme_end xs = hx_open xs"
  by (simp add: hx_lexeme_end_def)

lemma hx_lex_slash: "xs = hx_lt # hx_slash # t \<Longrightarrow> hx_lexeme_end xs = hx_close xs"
  by (simp add: hx_lexeme_end_def)

lemma hx_lex_quest: "xs = hx_lt # hx_quest # t \<Longrightarrow> hx_lexeme_end xs = hx_pi xs"
  by (simp add: hx_lexeme_end_def)

lemma hx_lex_bang:
  "xs = hx_lt # hx_bang # t \<Longrightarrow>
    hx_lexeme_end xs =
    (if hx_prefix (ascii ''<![CDATA['') xs then hx_cdata xs
     else if hx_prefix (ascii ''<!--'') xs then hx_comment xs
     else hx_decl xs)"
  by (simp add: hx_lexeme_end_def)

lemma hx_lexeme_end_sound:
  assumes "hx_lexeme_end xs = Some r"
  shows "\<exists>L. xs = L @ r \<and> spec_html_inline L"
proof -
  from assms obtain d t where xs: "xs = hx_lt # d # t"
    by (auto simp: hx_lexeme_end_def split: list.splits if_splits)
  show ?thesis
  proof (cases "ascii_alpha d")
    case True
    with assms xs have "hx_open xs = Some r" by (simp add: hx_lex_alpha)
    from hx_open_sound[OF this] obtain L nm where "xs = L @ r" "html_open_named nm L" by blast
    then show ?thesis by (auto simp: spec_html_inline_def html_open_tag_def intro: exI[of _ L])
  next
    case F1: False
    show ?thesis
    proof (cases "d = hx_slash")
      case True
      with xs have xs': "xs = hx_lt # hx_slash # t" by simp
      with assms have "hx_close xs = Some r" by (simp add: hx_lex_slash)
      from hx_close_sound[OF this] show ?thesis by (auto simp: spec_html_inline_def)
    next
      case F2: False
      show ?thesis
      proof (cases "d = hx_quest")
        case True
        with xs have xs': "xs = hx_lt # hx_quest # t" by simp
        with assms have "hx_pi xs = Some r" by (simp add: hx_lex_quest)
        from hx_pi_sound[OF this] show ?thesis by (auto simp: spec_html_inline_def)
      next
        case F3: False
        show ?thesis
        proof (cases "d = hx_bang")
          case True
          with xs have xs': "xs = hx_lt # hx_bang # t" by simp
          have h: "(if hx_prefix (ascii ''<![CDATA['') xs then hx_cdata xs
              else if hx_prefix (ascii ''<!--'') xs then hx_comment xs else hx_decl xs) = Some r"
            using assms hx_lex_bang[OF xs'] by simp
          show ?thesis
          proof (cases "hx_prefix (ascii ''<![CDATA['') xs")
            case True
            with h have "hx_cdata xs = Some r" by simp
            from hx_cdata_sound[OF this] show ?thesis by (auto simp: spec_html_inline_def)
          next
            case F4: False
            show ?thesis
            proof (cases "hx_prefix (ascii ''<!--'') xs")
              case True
              with h F4 have "hx_comment xs = Some r" by simp
              from hx_comment_sound[OF this] show ?thesis by (auto simp: spec_html_inline_def)
            next
              case False
              with h F4 have "hx_decl xs = Some r" by simp
              from hx_decl_sound[OF this] show ?thesis by (auto simp: spec_html_inline_def)
            qed
          qed
        next
          case False
          with assms xs F1 F2 F3 show ?thesis by (simp add: hx_lexeme_end_def)
        qed
      qed
    qed
  qed
qed

lemma hx_open_named_head:
  "html_open_named nm L \<Longrightarrow> \<exists>d Z. L = hx_lt # d # Z \<and> ascii_alpha d"
  unfolding html_open_named_def
  by (auto dest!: html_tag_name_cons)

lemma hx_closing_head:
  "html_closing_tag L \<Longrightarrow> \<exists>Z. L = hx_lt # hx_slash # Z"
  unfolding html_closing_tag_def by (auto simp: ascii_cons2)

lemma hx_lexeme_end_complete:
  assumes "spec_html_inline L"
  shows "\<exists>r2. hx_lexeme_end (L @ R) = Some r2 \<and> length R \<le> length r2"
  using assms unfolding spec_html_inline_def
proof (elim disjE)
  assume "html_open_tag L"
  then obtain nm where nm: "html_open_named nm L" unfolding html_open_tag_def by blast
  from hx_open_named_head[OF nm] obtain d Z where L: "L = hx_lt # d # Z" and d: "ascii_alpha d" by blast
  from hx_open_complete[OF nm, of R] have o: "hx_open (L @ R) = Some R" by simp
  have "hx_lexeme_end (L @ R) = hx_open (L @ R)"
    by (rule hx_lex_alpha[OF _ d, of _ "Z @ R"]) (simp add: L)
  then show ?thesis using o by (intro exI[of _ R]) simp
next
  assume c: "html_closing_tag L"
  from hx_closing_head[OF c] obtain Z where L: "L = hx_lt # hx_slash # Z" by blast
  from hx_close_complete[OF c, of R] have o: "hx_close (L @ R) = Some R" .
  have "hx_lexeme_end (L @ R) = hx_close (L @ R)"
    by (rule hx_lex_slash[of _ "Z @ R"]) (simp add: L)
  then show ?thesis using o by (intro exI[of _ R]) simp
next
  assume hc: "html_comment L"
  then obtain Y where L: "L = ascii ''<!--'' @ Y"
    unfolding html_comment_def by (auto simp: ascii_def)
  have e: "L @ R = hx_lt # hx_bang # drop 2 (L @ R)"
    using L by (simp add: ascii_def hx_lt_def hx_bang_def hx_ch_def)
  from hx_comment_complete[OF hc, of R] obtain r2 where
    c: "hx_comment (L @ R) = Some r2" "length R \<le> length r2" by blast
  have np: "\<not> hx_prefix (ascii ''<![CDATA['') (L @ R)"
    using L by (simp add: hx_prefix_def ascii_def)
  have p: "hx_prefix (ascii ''<!--'') (L @ R)" using L by (simp add: hx_prefix_def ascii_def)
  have "hx_lexeme_end (L @ R) = hx_comment (L @ R)"
    using hx_lex_bang[OF e] np p by simp
  then show ?thesis using c by auto
next
  assume hp: "html_pi L"
  then obtain b where L: "L = ascii ''<?'' @ b @ ascii ''?>''" unfolding html_pi_def by blast
  from hx_pi_complete[OF hp, of R] have o: "hx_pi (L @ R) = Some R" .
  have "L @ R = hx_lt # hx_quest # (b @ ascii ''?>'' @ R)" using L by (simp add: ascii_heads)
  from hx_lex_quest[OF this] show ?thesis using o by (intro exI[of _ R]) simp
next
  assume hd: "html_declaration L"
  then obtain c b where L: "L = ascii ''<!'' @ [c] @ b @ ascii ''>''" and c: "ascii_alpha c"
    unfolding html_declaration_def by blast
  have e: "L @ R = hx_lt # hx_bang # c # (b @ ascii ''>'' @ R)" using L by (simp add: ascii_cons2)
  have c91: "c \<noteq> scalar_of 91" and c45: "c \<noteq> scalar_of 45" using c by auto
  have np1: "\<not> hx_prefix (ascii ''<![CDATA['') (L @ R)"
    using e c91 by (simp add: hx_prefix_def ascii_def hx_lt_def hx_bang_def hx_ch_def)
  have np2: "\<not> hx_prefix (ascii ''<!--'') (L @ R)"
    using e c45 by (simp add: hx_prefix_def ascii_def hx_lt_def hx_bang_def hx_ch_def)
  from hx_decl_complete[OF hd, of R] have o: "hx_decl (L @ R) = Some R" .
  have "hx_lexeme_end (L @ R) = hx_decl (L @ R)"
    using hx_lex_bang[of "L @ R" "c # (b @ ascii ''>'' @ R)"] e np1 np2 by simp
  then show ?thesis using o by (intro exI[of _ R]) simp
next
  assume hcd: "html_cdata L"
  then obtain b where L: "L = ascii ''<![CDATA['' @ b @ ascii '']]>''" unfolding html_cdata_def by blast
  have e: "L @ R = hx_lt # hx_bang # drop 2 (L @ R)"
    using L by (simp add: ascii_def hx_lt_def hx_bang_def hx_ch_def)
  have p: "hx_prefix (ascii ''<![CDATA['') (L @ R)" using L by (simp add: hx_prefix_def ascii_def)
  from hx_cdata_complete[OF hcd, of R] have o: "hx_cdata (L @ R) = Some R" .
  have "hx_lexeme_end (L @ R) = hx_cdata (L @ R)" using hx_lex_bang[OF e] p by simp
  then show ?thesis using o by (intro exI[of _ R]) simp
qed

theorem html_token_iff:
  "html_token xs = Some (lxm, r) \<longleftrightarrow>
    xs = lxm @ r \<and> spec_html_inline lxm \<and>
    (\<forall>p q. lxm = p @ q \<and> q \<noteq> [] \<longrightarrow> \<not> spec_html_inline p)"
proof
  assume h: "html_token xs = Some (lxm, r)"
  then obtain r' where e: "hx_lexeme_end xs = Some r'"
    and l: "lxm = take (length xs - length r') xs" and r: "r = drop (length xs - length r') xs"
    by (auto simp: html_token_def split: option.splits)
  from hx_lexeme_end_sound[OF e] obtain L where L: "xs = L @ r'" "spec_html_inline L" by blast
  have lm: "lxm = L" and rr: "r = r'" using l r L by simp_all
  have minimal: "\<forall>p q. lxm = p @ q \<and> q \<noteq> [] \<longrightarrow> \<not> spec_html_inline p"
  proof (intro allI impI notI)
    fix p q assume pq: "lxm = p @ q \<and> q \<noteq> []" and sp: "spec_html_inline p"
    from hx_lexeme_end_complete[OF sp, of "q @ r"] obtain r2 where
      c: "hx_lexeme_end (p @ q @ r) = Some r2" "length (q @ r) \<le> length r2" by blast
    have "p @ q @ r = xs" using pq lm L rr by simp
    with c e have "r2 = r'" by simp
    with c rr pq show False by simp
  qed
  show "xs = lxm @ r \<and> spec_html_inline lxm \<and> (\<forall>p q. lxm = p @ q \<and> q \<noteq> [] \<longrightarrow> \<not> spec_html_inline p)"
    using L lm rr minimal by simp
next
  assume h: "xs = lxm @ r \<and> spec_html_inline lxm \<and>
    (\<forall>p q. lxm = p @ q \<and> q \<noteq> [] \<longrightarrow> \<not> spec_html_inline p)"
  then have xs: "xs = lxm @ r" and sp: "spec_html_inline lxm"
    and mn: "\<forall>p q. lxm = p @ q \<and> q \<noteq> [] \<longrightarrow> \<not> spec_html_inline p" by simp_all
  from hx_lexeme_end_complete[OF sp, of r] obtain r2 where c: "hx_lexeme_end xs = Some r2"
    "length r \<le> length r2" using xs by blast
  from hx_lexeme_end_sound[OF c(1)] obtain L where L: "xs = L @ r2" "spec_html_inline L" by blast
  have l1: "length lxm + length r = length L + length r2" using xs L(1) by (metis length_append)
  have le: "length L \<le> length lxm" using l1 c(2) by arith
  from L(1) xs have eq: "lxm @ r = L @ r2" by simp
  from eq have "\<exists>us. (lxm = L @ us \<and> us @ r = r2) \<or> (lxm @ us = L \<and> r = us @ r2)"
    by (simp add: append_eq_append_conv2)
  then obtain us where us: "(lxm = L @ us \<and> us @ r = r2) \<or> (lxm @ us = L \<and> r = us @ r2)" by blast
  have q: "\<exists>q. lxm = L @ q \<and> r2 = q @ r"
  proof (cases "lxm = L @ us \<and> us @ r = r2")
    case True
    then show ?thesis by (intro exI[of _ us]) simp
  next
    case False
    with us have u2: "lxm @ us = L" by blast
    have ln: "length L = length lxm + length us" using u2 by (metis length_append)
    with le have "us = []" by (cases us) auto
    with u2 eq show ?thesis by (intro exI[of _ "[]"]) simp
  qed
  then obtain q where q: "lxm = L @ q" "r2 = q @ r" by blast
  have "q = []"
  proof (rule ccontr)
    assume "q \<noteq> []"
    with mn q(1) L(2) show False by blast
  qed
  with q have lm: "lxm = L" and rr: "r2 = r" by simp_all
  show "html_token xs = Some (lxm, r)"
    using c(1) L lm rr xs by (simp add: html_token_def)
qed

theorem html_token_none:
  "html_token xs = None \<longleftrightarrow> (\<forall>lxm r. xs = lxm @ r \<longrightarrow> \<not> spec_html_inline lxm)"
proof
  assume h: "html_token xs = None"
  show "\<forall>lxm r. xs = lxm @ r \<longrightarrow> \<not> spec_html_inline lxm"
  proof (intro allI impI notI)
    fix lxm r assume xs: "xs = lxm @ r" and sp: "spec_html_inline lxm"
    from hx_lexeme_end_complete[OF sp, of r] obtain r2 where "hx_lexeme_end xs = Some r2"
      using xs by blast
    with h show False by (simp add: html_token_def)
  qed
next
  assume h: "\<forall>lxm r. xs = lxm @ r \<longrightarrow> \<not> spec_html_inline lxm"
  show "html_token xs = None"
  proof (cases "hx_lexeme_end xs")
    case None
    then show ?thesis by (simp add: html_token_def)
  next
    case (Some r)
    from hx_lexeme_end_sound[OF Some] obtain L where "xs = L @ r" "spec_html_inline L" by blast
    with h show ?thesis by blast
  qed
qed


subsection \<open>Block start\<close>

lemma hx_name_raw_iff: "hx_name_raw nm = html_name_in html_raw_names nm"
  by (simp add: hx_name_raw_def html_name_in_def list_ex_iff hx_names_eq hx_lower_html)

lemma hx_c7_iff: "hx_c7 l = html_cond7 l"
proof
  assume "hx_c7 l"
  then consider (op) r where "hx_open l = Some r" "list_all horizontal r"
      "\<not> hx_name_raw (hx_open_name l)"
    | (cl) r where "hx_close l = Some r" "list_all horizontal r"
    unfolding hx_c7_def by (auto split: option.splits)
  then show "html_cond7 l"
  proof cases
    case op
    from hx_open_sound[OF op(1)] obtain L nm where "l = L @ r" "html_open_named nm L"
      "nm = hx_open_name l" by blast
    with op show ?thesis unfolding html_cond7_def
      by (intro exI[of _ L] exI[of _ r]) (auto simp: hx_name_raw_iff intro!: exI[of _ nm])
  next
    case cl
    from hx_close_sound[OF cl(1)] obtain L where "l = L @ r" "html_closing_tag L" by blast
    with cl show ?thesis unfolding html_cond7_def by (intro exI[of _ L] exI[of _ r]) auto
  qed
next
  assume "html_cond7 l"
  then obtain t r where l: "l = t @ r" and r: "list_all horizontal r"
    and tt: "(\<exists>nm. html_open_named nm t \<and> \<not> html_name_in html_raw_names nm) \<or> html_closing_tag t"
    unfolding html_cond7_def by blast
  from tt show "hx_c7 l"
  proof
    assume "\<exists>nm. html_open_named nm t \<and> \<not> html_name_in html_raw_names nm"
    then obtain nm where nm: "html_open_named nm t" "\<not> html_name_in html_raw_names nm" by blast
    from hx_open_complete[OF nm(1), of r] show ?thesis
      using l r nm(2) by (simp add: hx_c7_def hx_name_raw_iff)
  next
    assume "html_closing_tag t"
    from hx_close_complete[OF this, of r] show ?thesis using l r by (simp add: hx_c7_def)
  qed
qed

lemma hx_c_iff:
  "(n = 1 \<and> hx_c1 l \<or> n = 2 \<and> hx_c2 l \<or> n = 3 \<and> hx_c3 l \<or> n = 4 \<and> hx_c4 l \<or>
    n = 5 \<and> hx_c5 l \<or> n = 6 \<and> hx_c6 l \<or> n = 7 \<and> hx_c7 l) = html_cond n l"
  by (simp add: html_cond_def hx_c1_iff hx_c2_iff hx_c3_iff hx_c4_iff hx_c5_iff hx_c6_iff hx_c7_iff)

lemma html_start_some:
  assumes "html_start l = Some n"
  shows "spec_html_start l n"
proof -
  have c: "html_cond m l = (m = 1 \<and> hx_c1 l \<or> m = 2 \<and> hx_c2 l \<or> m = 3 \<and> hx_c3 l \<or> m = 4 \<and> hx_c4 l \<or>
    m = 5 \<and> hx_c5 l \<or> m = 6 \<and> hx_c6 l \<or> m = 7 \<and> hx_c7 l)" for m
    using hx_c_iff by simp
  from assms show ?thesis
    unfolding html_start_def spec_html_start_def c
    by (auto split: if_splits)
qed

lemma html_start_none_all:
  assumes "html_start l = None"
  shows "\<not> spec_html_start l n"
proof -
  have c: "html_cond m l = (m = 1 \<and> hx_c1 l \<or> m = 2 \<and> hx_c2 l \<or> m = 3 \<and> hx_c3 l \<or> m = 4 \<and> hx_c4 l \<or>
    m = 5 \<and> hx_c5 l \<or> m = 6 \<and> hx_c6 l \<or> m = 7 \<and> hx_c7 l)" for m
    using hx_c_iff by simp
  from assms show ?thesis
    unfolding html_start_def spec_html_start_def c
    by (auto split: if_splits)
qed

lemma html_start_complete:
  assumes "spec_html_start l n"
  shows "html_start l = Some n"
proof -
  have c: "html_cond m l = (m = 1 \<and> hx_c1 l \<or> m = 2 \<and> hx_c2 l \<or> m = 3 \<and> hx_c3 l \<or> m = 4 \<and> hx_c4 l \<or>
    m = 5 \<and> hx_c5 l \<or> m = 6 \<and> hx_c6 l \<or> m = 7 \<and> hx_c7 l)" for m
    using hx_c_iff by simp
  from assms have n: "1 \<le> n" "n \<le> 7" and hn: "html_cond n l"
    and lt: "\<And>m. 1 \<le> m \<Longrightarrow> m < n \<Longrightarrow> \<not> html_cond m l"
    unfolding spec_html_start_def by blast+
  have l1: "n \<noteq> 1 \<Longrightarrow> \<not> hx_c1 l" using lt[of 1] c[of 1] n by simp
  have l2: "n \<noteq> 1 \<Longrightarrow> n \<noteq> 2 \<Longrightarrow> \<not> hx_c2 l" using lt[of 2] c[of 2] n by simp
  have l3: "3 < n \<or> n = 3 \<or> n < 3 \<Longrightarrow> n > 3 \<Longrightarrow> \<not> hx_c3 l" using lt[of 3] c[of 3] n by simp
  have l4: "n > 4 \<Longrightarrow> \<not> hx_c4 l" using lt[of 4] c[of 4] n by simp
  have l5: "n > 5 \<Longrightarrow> \<not> hx_c5 l" using lt[of 5] c[of 5] n by simp
  have l6: "n > 6 \<Longrightarrow> \<not> hx_c6 l" using lt[of 6] c[of 6] n by simp
  have l2': "n > 2 \<Longrightarrow> \<not> hx_c2 l" using lt[of 2] c[of 2] n by simp
  have l1': "n > 1 \<Longrightarrow> \<not> hx_c1 l" using lt[of 1] c[of 1] n by simp
  have "n = 1 \<or> n = 2 \<or> n = 3 \<or> n = 4 \<or> n = 5 \<or> n = 6 \<or> n = 7" using n by arith
  then show ?thesis
  proof (elim disjE)
    assume "n = 1" with hn c show ?thesis by (simp add: html_start_def)
  next
    assume "n = 2" with hn c l1' show ?thesis by (simp add: html_start_def)
  next
    assume "n = 3" with hn c l1' l2' show ?thesis by (simp add: html_start_def)
  next
    assume e: "n = 4" have "\<not> hx_c3 l" using lt[of 3] c[of 3] e by simp
    with e hn c l1' l2' show ?thesis by (simp add: html_start_def)
  next
    assume e: "n = 5" have "\<not> hx_c3 l" "\<not> hx_c4 l" using lt[of 3] lt[of 4] c[of 3] c[of 4] e by simp_all
    with e hn c l1' l2' show ?thesis by (simp add: html_start_def)
  next
    assume e: "n = 6" have "\<not> hx_c3 l" "\<not> hx_c4 l" "\<not> hx_c5 l"
      using lt[of 3] lt[of 4] lt[of 5] c[of 3] c[of 4] c[of 5] e by simp_all
    with e hn c l1' l2' show ?thesis by (simp add: html_start_def)
  next
    assume e: "n = 7" have "\<not> hx_c3 l" "\<not> hx_c4 l" "\<not> hx_c5 l" "\<not> hx_c6 l"
      using lt[of 3] lt[of 4] lt[of 5] lt[of 6] c[of 3] c[of 4] c[of 5] c[of 6] e by simp_all
    with e hn c l1' l2' show ?thesis by (simp add: html_start_def)
  qed
qed

theorem html_start_iff: "html_start l = Some n \<longleftrightarrow> spec_html_start l n"
  using html_start_some html_start_complete by blast

theorem html_start_none: "html_start l = None \<longleftrightarrow> (\<forall>n. \<not> spec_html_start l n)"
proof
  assume "html_start l = None"
  then show "\<forall>n. \<not> spec_html_start l n" using html_start_none_all by blast
next
  assume h: "\<forall>n. \<not> spec_html_start l n"
  show "html_start l = None"
  proof (cases "html_start l")
    case None
    then show ?thesis .
  next
    case (Some n)
    with html_start_some h show ?thesis by blast
  qed
qed

theorem html_start_lt: "spec_html_start l n \<Longrightarrow> \<exists>r. l = ascii ''<'' @ r"
proof -
  assume "spec_html_start l n"
  then have "html_cond n l" "1 \<le> n" "n \<le> 7" unfolding spec_html_start_def by blast+
  then show ?thesis
    unfolding html_cond_def html_cond1_def html_cond2_def html_cond3_def html_cond4_def
      html_cond5_def html_cond6_def html_cond7_def html_begins_def
    by (elim disjE conjE exE) (auto simp: ascii_def html_open_named_def html_closing_tag_def)
qed

end
