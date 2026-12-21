theory CM_HTML_Prefix_Agreement
  imports CM_Tape_HTML_Prefix CM_Convert_HTML CM_HTML_Stop_Agreement
begin

lemma ascii_len [simp]: "length (ascii s) = length s"
  by (simp add: ascii_def)

lemma tape_raw_tags_eq: "tape_raw_tags = hx_raw_names"
  by (simp add: tape_raw_tags_def hx_raw_names_def)

lemma tape_block_tags_eq: "tape_block_tags = hx_block_names"
  by (simp add: tape_block_tags_def hx_block_names_def)

lemma hx_const_eq [simp]:
  "hx_lt = scalar_of 60" "hx_gt = scalar_of 62" "hx_bang = scalar_of 33"
  "hx_slash = scalar_of 47"
  by (simp_all add: hx_lt_def hx_gt_def hx_bang_def hx_slash_def hx_ch_def)

lemma tape_follow1_eq: "tape_follow1 r = hx_follow1 r"
  by (simp add: tape_follow1_def hx_follow1_def html_horizontal_agree split: list.splits)

lemma tape_follow6_eq: "tape_follow6 r = hx_follow6 r"
  by (simp add: tape_follow6_def hx_follow6_def hx_prefix_def tape_follow1_eq numeral_2_eq_2)

lemma tape_follow1_fun: "tape_follow1 = hx_follow1"
  by (rule ext) (rule tape_follow1_eq)

lemma tape_follow6_fun: "tape_follow6 = hx_follow6"
  by (rule ext) (rule tape_follow6_eq)

lemma tape_name_then_eq: "tape_name_then names P xs = hx_name_then names P xs"
  by (simp add: tape_name_then_def hx_name_then_def tape_lower_eq list_ex_iff)

lemma name_then_take:
  assumes "\<forall>s\<in>set names. length s + 2 \<le> m" and "\<forall>r. P r = P (take 2 r)"
  shows "tape_name_then names P (take m xs) = tape_name_then names P xs"
proof -
  have "\<And>s. s \<in> set names \<Longrightarrow> P (drop (length s) (take m xs)) = P (drop (length s) xs)"
  proof -
    fix s assume s: "s \<in> set names"
    then have "2 \<le> m - length s" using assms(1) by force
    then have "take 2 (take (m - length s) (drop (length s) xs)) = take 2 (drop (length s) xs)"
      by (simp add: min_def)
    then show "P (drop (length s) (take m xs)) = P (drop (length s) xs)"
      using assms(2) by (metis drop_take)
  qed
  moreover have "\<And>s. s \<in> set names \<Longrightarrow> take (length s) (take m xs) = take (length s) xs"
    using assms(1) by (force simp: min_def)
  ultimately show ?thesis unfolding tape_name_then_def by (metis (no_types, lifting))
qed

lemma follow1_take: "tape_follow1 r = tape_follow1 (take 2 r)"
  by (cases r) (simp_all add: tape_follow1_def split: list.splits)

lemma follow6_take: "tape_follow6 r = tape_follow6 (take 2 r)"
  by (cases r) (simp_all add: tape_follow6_def tape_follow1_def split: list.splits)

lemma raw_len: "\<forall>s\<in>set tape_raw_tags. length s + 2 \<le> 15"
  by (simp add: tape_raw_tags_def)

lemma block_len15: "\<forall>s\<in>set tape_block_tags. length s + 2 \<le> 15"
  by (simp add: tape_block_tags_def)

lemma block_len14: "\<forall>s\<in>set tape_block_tags. length s + 2 \<le> 14"
  by (simp add: tape_block_tags_def)

lemma hp1_agree: "tape_hp1 (take 16 l) = hx_c1 l"
proof (cases l)
  case Nil then show ?thesis by (simp add: tape_hp1_def hx_c1_def)
next
  case (Cons c r)
  have "tape_name_then tape_raw_tags tape_follow1 (take 15 r) =
        tape_name_then tape_raw_tags tape_follow1 r"
    by (rule name_then_take[where m=15, OF raw_len]) (rule allI, rule follow1_take)
  then show ?thesis
    by (simp add: Cons tape_hp1_def hx_c1_def tape_name_then_eq tape_raw_tags_eq tape_follow1_fun)
qed

lemma hp2_agree: "tape_hp2 (take 16 l) = hx_c2 l"
  by (simp add: tape_hp2_def hx_c2_def hx_prefix_def numeral_eq_Suc)

lemma hp3_agree: "tape_hp3 (take 16 l) = hx_c3 l"
  by (simp add: tape_hp3_def hx_c3_def hx_prefix_def numeral_eq_Suc)

lemma hp5_agree: "tape_hp5 (take 16 l) = hx_c5 l"
  by (simp add: tape_hp5_def hx_c5_def hx_prefix_def numeral_eq_Suc)

lemma hp4_agree: "tape_hp4 (take 16 l) = hx_c4 l"
  by (cases l; cases "tl l"; cases "tl (tl l)")
     (simp_all add: tape_hp4_def hx_c4_def)

lemma hp6_agree: "tape_hp6 (take 16 l) = hx_c6 l"
proof (cases l)
  case Nil then show ?thesis by (simp add: tape_hp6_def hx_c6_def)
next
  case (Cons c r)
  have a: "tape_name_then tape_block_tags tape_follow6 (take 15 r) =
        tape_name_then tape_block_tags tape_follow6 r"
    by (rule name_then_take[where m=15, OF block_len15]) (rule allI, rule follow6_take)
  have b: "\<And>r'. tape_name_then tape_block_tags tape_follow6 (take 14 r') =
        tape_name_then tape_block_tags tape_follow6 r'"
    by (rule name_then_take[where m=14, OF block_len14]) (rule allI, rule follow6_take)
  show ?thesis
  proof (cases r)
    case Nil then show ?thesis
      using a by (simp add: Cons tape_hp6_def hx_c6_def tape_name_then_eq tape_block_tags_eq tape_follow6_fun)
  next
    case (Cons s r')
    then show ?thesis
      using a b by (simp add: \<open>l = c # r\<close> tape_hp6_def hx_c6_def tape_name_then_eq tape_block_tags_eq
         tape_follow6_fun)
  qed
qed

definition html_prefix_start :: "source \<Rightarrow> nat option" where
  "html_prefix_start l =
    (if hx_c1 l then Some 1 else if hx_c2 l then Some 2 else if hx_c3 l then Some 3
     else if hx_c4 l then Some 4 else if hx_c5 l then Some 5 else if hx_c6 l then Some 6
     else None)"

lemma html_prefix_agree: "tape_html_prefix (take 16 l) = html_prefix_start l"
  by (simp add: tape_html_prefix_def html_prefix_start_def hp1_agree hp2_agree hp3_agree
      hp4_agree hp5_agree hp6_agree)

lemma html_start_prefix:
  "html_start l = (case html_prefix_start l of Some t \<Rightarrow> Some t
     | None \<Rightarrow> if hx_c7 l then Some 7 else None)"
  by (simp add: html_start_def html_prefix_start_def)

theorem html_prefix_probe_agreement:
  assumes "length (s i) \<le> n"
  shows "observes n (html_prefix_probe i dec) s (html_prefix_start (map dec (s i)))"
proof -
  have "tape_html_prefix (map dec (take 16 (s i))) = html_prefix_start (map dec (s i))"
    using html_prefix_agree[of "map dec (s i)"] by (simp add: take_map)
  then show ?thesis using html_prefix_observes[where s=s and i=i and n=n and dec=dec, OF assms] by simp
qed
section \<open>Raw-text open-tag name\<close>

lemma lower_tagch: "hx_tagch (hx_lower c) = hx_tagch c"
proof (cases "65 \<le> point c \<and> point c \<le> 90")
  case True
  then have v: "point (scalar_of (point c + 32)) = point c + 32"
    by (simp add: point_scalar_of scalar_valid_def)
  have n45: "scalar_of 45 \<noteq> c" "scalar_of 45 \<noteq> scalar_of (point c + 32)"
    using True v by (auto simp: point_inject[symmetric] point_scalar_of scalar_valid_def)
  show ?thesis using True v n45
    by (simp add: hx_tagch_def hx_lower_def hx_ch_def ascii_alnum_def ascii_alpha_def ascii_digit_def)
next
  case False
  then have "hx_lower c = c" by (simp add: hx_lower_def False)
  then show ?thesis by simp
qed

lemma tagch_core:
  assumes inv: "\<forall>c. P (f c) = P c"
  shows "list_all P t \<Longrightarrow> (map f (takeWhile P r) = t) =
     (map f (take (length t) r) = t \<and> (case drop (length t) r of [] \<Rightarrow> True | c # _ \<Rightarrow> \<not> P c))"
proof (induction t arbitrary: r)
  case Nil then show ?case by (cases r) auto
next
  case (Cons a t)
  then have pa: "P a" and pt: "list_all P t" by simp_all
  show ?case
  proof (cases r)
    case Nil then show ?thesis by simp
  next
    case (Cons b r')
    show ?thesis
    proof (cases "P b")
      case True
      then show ?thesis using Cons.IH[OF pt, of r'] Cons by simp
    next
      case False
      then have "f b \<noteq> a" using inv pa by metis
      then show ?thesis using False Cons by simp
    qed
  qed
qed

lemma raw_names_tagch: "\<forall>s\<in>set hx_raw_names. s \<noteq> [] \<and> list_all hx_tagch (ascii s)"
  by (simp add: hx_raw_names_def ascii_def hx_tagch_def ascii_alnum_def ascii_alpha_def
      point_scalar_of scalar_valid_def)

lemma raw_one:
  assumes "s \<in> set hx_raw_names"
  shows "(map hx_lower (d # takeWhile hx_tagch r) = ascii s) =
    (map hx_lower (take (length s) (d # r)) = ascii s \<and>
     (case drop (length s) (d # r) of [] \<Rightarrow> True | c # _ \<Rightarrow> \<not> hx_tagch c))"
proof -
  from assms raw_names_tagch have ne: "s \<noteq> []" and ok0: "list_all hx_tagch (ascii s)" by blast+
  then obtain ch s' where s: "s = ch # s'" by (cases s) auto
  with ok0 have ok: "list_all hx_tagch (ascii s')" by (simp add: ascii_def)
  have core: "(map hx_lower (takeWhile hx_tagch r) = ascii s') =
     (map hx_lower (take (length s') r) = ascii s' \<and>
      (case drop (length s') r of [] \<Rightarrow> True | c # _ \<Rightarrow> \<not> hx_tagch c))"
    using tagch_core[of hx_tagch hx_lower "ascii s'" r, OF lower_tagch[THEN allI] ok] by simp
  show ?thesis using core by (simp add: s ascii_def)
qed

lemma case_take_cons:
  "0 < k \<Longrightarrow> (case take k ys of [] \<Rightarrow> True | c # _ \<Rightarrow> Q c) = (case ys of [] \<Rightarrow> True | c # _ \<Rightarrow> Q c)"
  by (cases k; cases ys) simp_all

lemma open_raw_take: "tape_open_raw (take 10 xs) = tape_open_raw xs"
proof -
  have len: "\<forall>s\<in>set tape_raw_tags. length s \<le> 8" by (simp add: tape_raw_tags_def)
  have each: "\<forall>s\<in>set tape_raw_tags.
     (map tape_html_lower (take (length s) (drop 1 (take 10 xs))) = ascii s \<and>
      (case drop (Suc (length s)) (take 10 xs) of [] \<Rightarrow> True | c # _ \<Rightarrow> \<not> tape_tagch c)) =
     (map tape_html_lower (take (length s) (drop 1 xs)) = ascii s \<and>
      (case drop (Suc (length s)) xs of [] \<Rightarrow> True | c # _ \<Rightarrow> \<not> tape_tagch c))"
  proof
    fix s assume s: "s \<in> set tape_raw_tags"
    with len have l: "length s \<le> 8" by blast
    have a: "drop 1 (take 10 xs) = take 9 (drop 1 xs)" by (simp add: drop_take)
    have b: "take (length s) (take 9 (drop 1 xs)) = take (length s) (drop 1 xs)"
      using l by (simp add: min_def)
    have c: "drop (Suc (length s)) (take 10 xs) = take (10 - Suc (length s)) (drop (Suc (length s)) xs)"
      by (simp add: drop_take)
    have d: "0 < 10 - Suc (length s)" using l by simp
    show "(map tape_html_lower (take (length s) (drop 1 (take 10 xs))) = ascii s \<and>
      (case drop (Suc (length s)) (take 10 xs) of [] \<Rightarrow> True | c # _ \<Rightarrow> \<not> tape_tagch c)) =
     (map tape_html_lower (take (length s) (drop 1 xs)) = ascii s \<and>
      (case drop (Suc (length s)) xs of [] \<Rightarrow> True | c # _ \<Rightarrow> \<not> tape_tagch c))"
      by (simp only: a b c case_take_cons[OF d])
  qed
  then show ?thesis unfolding tape_open_raw_def by blast
qed

lemma tape_tagch_eq: "tape_tagch = hx_tagch"
  by (rule ext) (simp add: tape_tagch_def hx_tagch_def hx_ch_def)

lemma open_raw_agree: "tape_open_raw (take 10 xs) = hx_name_raw (hx_open_name xs)"
proof (cases xs)
  case Nil then show ?thesis
    by (simp add: tape_open_raw_def hx_name_raw_def hx_open_name_def tape_raw_tags_def hx_raw_names_def)
next
  case (Cons c ys)
  show ?thesis
  proof (cases ys)
    case Nil then show ?thesis using Cons
      by (simp add: tape_open_raw_def hx_name_raw_def hx_open_name_def tape_raw_tags_def hx_raw_names_def)
  next
    case (Cons d r)
    have e: "tape_open_raw (c # d # r) = (\<exists>s\<in>set hx_raw_names.
       map hx_lower (take (length s) (d # r)) = ascii s \<and>
       (case drop (length s) (d # r) of [] \<Rightarrow> True | c # _ \<Rightarrow> \<not> hx_tagch c))"
      by (simp add: tape_open_raw_def tape_raw_tags_eq tape_lower_eq tape_tagch_eq cong: list.case_cong)
    have f: "hx_name_raw (hx_open_name (c # d # r)) =
       (\<exists>s\<in>set hx_raw_names. map hx_lower (d # takeWhile hx_tagch r) = ascii s)"
      by (simp add: hx_name_raw_def hx_open_name_def list_ex_iff)
    show ?thesis unfolding \<open>xs = c # ys\<close> Cons open_raw_take[of "c # d # r"] e f
      proof (rule bex_cong)
      show "set hx_raw_names = set hx_raw_names" by simp
    next
      fix s assume "s \<in> set hx_raw_names"
      then show "(map hx_lower (take (length s) (d # r)) = ascii s \<and>
         (case drop (length s) (d # r) of [] \<Rightarrow> True | c # x \<Rightarrow> \<not> hx_tagch c)) =
         (map hx_lower (d # takeWhile hx_tagch r) = ascii s)" by (rule raw_one[symmetric])
    qed
  qed
qed

theorem html_raw_name_probe_agreement:
  assumes "length (s i) \<le> n"
  shows "observes n (html_raw_name_probe i dec) s (hx_name_raw (hx_open_name (map dec (s i))))"
proof -
  have "tape_open_raw (map dec (take 10 (s i))) = hx_name_raw (hx_open_name (map dec (s i)))"
    using open_raw_agree[of "map dec (s i)"] by (simp add: take_map)
  then show ?thesis using html_raw_name_observes[where s=s and i=i and n=n and dec=dec, OF assms] by simp
qed

end