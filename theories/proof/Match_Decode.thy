theory Match_Decode
  imports CommonMark_Convert.Convert_Decode CommonMark_Spec.Spec_Decode
begin

section \<open>Correspondence of the decoding stage with the specification\<close>

subsection \<open>Constants\<close>

lemma md_point_of: "scalar_valid n \<Longrightarrow> point (scalar_of n) = n"
  by (simp add: point_scalar_of)

lemma md_pt_amp [simp]: "point dc_amp = 38"
  by (simp add: dc_amp_def md_point_of scalar_valid_def)
lemma md_pt_hash [simp]: "point dc_hash = 35"
  by (simp add: dc_hash_def md_point_of scalar_valid_def)
lemma md_pt_semi [simp]: "point dc_semi = 59"
  by (simp add: dc_semi_def md_point_of scalar_valid_def)
lemma md_pt_bslash [simp]: "point dc_bslash = 92"
  by (simp add: dc_bslash_def md_point_of scalar_valid_def)
lemma md_pt_120 [simp]: "point (scalar_of 120) = 120"
  by (simp add: md_point_of scalar_valid_def)
lemma md_pt_88 [simp]: "point (scalar_of 88) = 88"
  by (simp add: md_point_of scalar_valid_def)

lemma md_pt_32 [simp]: "point (scalar_of 32) = 32"
  by (simp add: md_point_of scalar_valid_def)
lemma md_pt_9 [simp]: "point (scalar_of 9) = 9"
  by (simp add: md_point_of scalar_valid_def)
lemma md_pt_10 [simp]: "point (scalar_of 10) = 10"
  by (simp add: md_point_of scalar_valid_def)
lemma md_bs_eq: "spec_dec_backslash = dc_bslash"
  by (simp add: spec_dec_backslash_def dc_bslash_def)

lemma md_ascii_amp: "ascii ''&'' = [dc_amp]"
  by (simp add: ascii_def dc_amp_def)
lemma md_ascii_hash_amp: "ascii ''&#'' = [dc_amp, dc_hash]"
  by (simp add: ascii_def dc_amp_def dc_hash_def)
lemma md_ascii_semi: "ascii '';'' = [dc_semi]"
  by (simp add: ascii_def dc_semi_def)
lemma md_ascii_x: "set (ascii ''xX'') = {scalar_of 120, scalar_of 88}"
  by (simp add: ascii_def)

lemma md_semi_not_digit: "\<not> dc_digit_p b dc_semi"
  by (simp add: dc_digit_p_def)
lemma md_semi_not_alnum: "\<not> ascii_alnum dc_semi"
  by (simp add: ascii_alnum_def ascii_alpha_def ascii_digit_def)
lemma md_hash_not_alnum: "\<not> ascii_alnum dc_hash"
  by (simp add: ascii_alnum_def ascii_alpha_def ascii_digit_def)

subsection \<open>Numeric references\<close>

lemma md_digit_iff:
  assumes "b = 10 \<or> b = 16"
  shows "spec_dec_digit_value b c v \<longleftrightarrow> dc_digit_p b c \<and> v = dc_digit_val b c"
  using assms
  by (auto simp: spec_dec_digit_value_def dc_digit_p_def dc_digit_val_def Let_def)

lemma md_digits_iff:
  assumes "b = 10 \<or> b = 16"
  shows "list_all2 (spec_dec_digit_value b) ds vs \<longleftrightarrow>
         list_all (dc_digit_p b) ds \<and> vs = map (dc_digit_val b) ds"
proof (induction ds arbitrary: vs)
  case Nil
  then show ?case by auto
next
  case (Cons c ds)
  show ?case
  proof (cases vs)
    case Nil
    then show ?thesis by simp
  next
    case (Cons v vs')
    have "list_all2 (spec_dec_digit_value b) (c # ds) (v # vs') \<longleftrightarrow>
          (spec_dec_digit_value b c v \<and> list_all2 (spec_dec_digit_value b) ds vs')"
      by (rule list_all2_Cons)
    also have "\<dots> \<longleftrightarrow> (dc_digit_p b c \<and> v = dc_digit_val b c) \<and>
          (list_all (dc_digit_p b) ds \<and> vs' = map (dc_digit_val b) ds)"
      by (simp only: md_digit_iff[OF assms] Cons.IH)
    finally show ?thesis using Cons by auto
  qed
qed

lemma md_numeral_iff:
  assumes "b = 10 \<or> b = 16"
  shows "spec_dec_numeral b ds n \<longleftrightarrow> list_all (dc_digit_p b) ds \<and> n = dc_value b ds"
  by (auto simp: spec_dec_numeral_def md_digits_iff[OF assms] dc_value_def foldl_map)

lemma md_sc_inv: "\<not> scalar_valid n \<Longrightarrow> scalar_of n = scalar_of 65533"
proof -
  assume h: "\<not> scalar_valid n"
  then have "point (scalar_of n) = 65533" by (simp add: point_scalar_of)
  moreover have "point (scalar_of 65533) = 65533"
    by (simp add: md_point_of scalar_valid_def)
  ultimately have "point (scalar_of n) = point (scalar_of 65533)" by simp
  then show ?thesis by (simp only: point_inject)
qed

lemma md_codepoint_iff: "spec_dec_codepoint n c \<longleftrightarrow> c = dc_codepoint n"
  by (cases "scalar_valid n"; cases "n = 0")
     (auto simp: spec_dec_codepoint_def dc_codepoint_def md_sc_inv)

lemma md_tw_all: "list_all P (takeWhile P r)"
  by (induction r) auto

lemma md_drop_takeWhile: "drop (length (takeWhile P r)) r = dropWhile P r"
  by (induction r) auto

lemma md_numeric_sound:
  assumes "dc_numeric b r = Some (d, r')"
  shows "\<exists>ds. r = ds @ dc_semi # r' \<and> ds \<noteq> [] \<and> list_all (dc_digit_p b) ds \<and>
          length ds \<le> (if b = 10 then 7 else 6) \<and> d = [dc_codepoint (dc_value b ds)]"
proof (cases "dropWhile (dc_digit_p b) r")
  case Nil
  with assms show ?thesis by (simp add: dc_numeric_def Let_def md_drop_takeWhile)
next
  case (Cons x r1)
  let ?ds = "takeWhile (dc_digit_p b) r"
  from assms Cons have
    "(if x = dc_semi \<and> 1 \<le> length ?ds \<and> length ?ds \<le> (if b = 10 then 7 else 6)
      then Some ([dc_codepoint (dc_value b ?ds)], r1) else None) = Some (d, r')"
    by (simp add: dc_numeric_def Let_def md_drop_takeWhile)
  then have cond: "x = dc_semi" "1 \<le> length ?ds" "length ?ds \<le> (if b = 10 then 7 else 6)"
    "r1 = r'" "d = [dc_codepoint (dc_value b ?ds)]"
    by (auto split: if_splits)
  have "r = ?ds @ dc_semi # r'"
    using Cons cond(1,4) takeWhile_dropWhile_id[of "dc_digit_p b" r] by simp
  with md_tw_all[of "dc_digit_p b" r] cond show ?thesis
    by (intro exI[of _ ?ds]) auto
qed

lemma md_numeric_complete:
  assumes "ds \<noteq> []" "list_all (dc_digit_p b) ds" "length ds \<le> (if b = 10 then 7 else 6)"
  shows "dc_numeric b (ds @ dc_semi # r) = Some ([dc_codepoint (dc_value b ds)], r)"
proof -
  have tw: "takeWhile (dc_digit_p b) (ds @ dc_semi # r) = ds"
    using assms(2) md_semi_not_digit[of b]
    by (induction ds) auto
  have l: "1 \<le> length ds" using assms(1) by (cases ds) auto
  show ?thesis
    using assms l tw by (auto simp: dc_numeric_def Let_def)
qed

subsection \<open>Named references\<close>

lemma md_named_sound:
  assumes "dc_named r = Some (v, r')"
  shows "\<exists>nm. r = nm @ dc_semi # r' \<and> nm \<noteq> [] \<and> list_all ascii_alnum nm \<and> entity_name nm = Some v"
proof (cases "dropWhile ascii_alnum r")
  case Nil
  with assms show ?thesis by (simp add: dc_named_def Let_def md_drop_takeWhile)
next
  case (Cons x r1)
  let ?nm = "takeWhile ascii_alnum r"
  from assms Cons have
    "(if x = dc_semi \<and> ?nm \<noteq> []
      then (case entity_name ?nm of Some v \<Rightarrow> Some (v, r1) | None \<Rightarrow> None) else None) = Some (v, r')"
    by (simp add: dc_named_def Let_def md_drop_takeWhile)
  then have cond: "x = dc_semi" "?nm \<noteq> []" "entity_name ?nm = Some v" "r1 = r'"
    by (auto split: if_splits option.splits)
  have "r = ?nm @ dc_semi # r'"
    using Cons cond(1,4) takeWhile_dropWhile_id[of ascii_alnum r] by simp
  with md_tw_all[of ascii_alnum r] cond show ?thesis
    by (intro exI[of _ ?nm]) auto
qed

lemma md_named_complete:
  assumes "nm \<noteq> []" "list_all ascii_alnum nm" "entity_name nm = Some v"
  shows "dc_named (nm @ dc_semi # r) = Some (v, r)"
proof -
  have tw: "takeWhile ascii_alnum (nm @ dc_semi # r) = nm"
    using assms(2) md_semi_not_alnum by (induction nm) auto
  show ?thesis using assms tw by (auto simp: dc_named_def Let_def)
qed

subsection \<open>Entity lexemes\<close>

lemma entity_at_sound:
  assumes "entity_at xs = Some (d, r)"
  shows "\<exists>p. xs = p @ r \<and> spec_entity p d"
proof (cases xs)
  case Nil
  with assms show ?thesis by simp
next
  case (Cons c y)
  with assms have c: "c = dc_amp" and a: "dc_after_amp y = Some (d, r)"
    by (auto split: if_splits)
  show ?thesis
  proof (cases y)
    case Nil
    with a show ?thesis by simp
  next
    case (Cons h r1)
    show ?thesis
    proof (cases "h = dc_hash")
      case True
      with a Cons have a2: "(case r1 of x # r' \<Rightarrow>
          if x = scalar_of 120 \<or> x = scalar_of 88 then dc_numeric 16 r' else dc_numeric 10 r1
          | [] \<Rightarrow> None) = Some (d, r)" by simp
      show ?thesis
      proof (cases r1)
        case Nil
        with a2 show ?thesis by simp
      next
        case (Cons x r2)
        show ?thesis
        proof (cases "x = scalar_of 120 \<or> x = scalar_of 88")
          case True
          with a2 Cons have n: "dc_numeric 16 r2 = Some (d, r)" by simp
          from md_numeric_sound[OF n] obtain ds where
            ds: "r2 = ds @ dc_semi # r" "ds \<noteq> []" "list_all (dc_digit_p 16) ds"
              "length ds \<le> 6" "d = [dc_codepoint (dc_value 16 ds)]" by auto
          have e: "spec_entity (ascii ''&#'' @ x # ds @ ascii '';'') [dc_codepoint (dc_value 16 ds)]"
            apply (rule spec_entity_hex[where n = "dc_value 16 ds"])
            using True ds by (auto simp: md_ascii_x md_numeral_iff md_codepoint_iff)
          then have "spec_entity (ascii ''&#'' @ x # ds @ ascii '';'') d" using ds by simp
          then show ?thesis
            using \<open>c = dc_amp\<close> \<open>h = dc_hash\<close> ds Cons \<open>xs = c # y\<close> \<open>y = h # r1\<close>
            by (intro exI[of _ "ascii ''&#'' @ x # ds @ ascii '';''"])
               (auto simp: md_ascii_hash_amp md_ascii_semi)
        next
          case False
          with a2 Cons have n: "dc_numeric 10 r1 = Some (d, r)" by simp
          from md_numeric_sound[OF n] obtain ds where
            ds: "r1 = ds @ dc_semi # r" "ds \<noteq> []" "list_all (dc_digit_p 10) ds"
              "length ds \<le> 7" "d = [dc_codepoint (dc_value 10 ds)]" by auto
          have e: "spec_entity (ascii ''&#'' @ ds @ ascii '';'') [dc_codepoint (dc_value 10 ds)]"
            apply (rule spec_entity_decimal[where n = "dc_value 10 ds"])
            using ds by (auto simp: md_numeral_iff md_codepoint_iff)
          then have "spec_entity (ascii ''&#'' @ ds @ ascii '';'') d" using ds by simp
          then show ?thesis
            using \<open>c = dc_amp\<close> \<open>h = dc_hash\<close> ds \<open>xs = c # y\<close> \<open>y = h # r1\<close>
            by (intro exI[of _ "ascii ''&#'' @ ds @ ascii '';''"])
               (auto simp: md_ascii_hash_amp md_ascii_semi)
        qed
      qed
    next
      case False
      with a Cons have n: "dc_named (h # r1) = Some (d, r)" by simp
      from md_named_sound[OF n] obtain nm where
        nm: "h # r1 = nm @ dc_semi # r" "nm \<noteq> []" "list_all ascii_alnum nm"
          "entity_name nm = Some d" by auto
      have "spec_entity (ascii ''&'' @ nm @ ascii '';'') d"
        by (rule spec_entity_named) (use nm in auto)
      then show ?thesis
        using \<open>c = dc_amp\<close> nm \<open>xs = c # y\<close> \<open>y = h # r1\<close>
        by (intro exI[of _ "ascii ''&'' @ nm @ ascii '';''"])
           (auto simp: md_ascii_amp md_ascii_semi)
    qed
  qed
qed

lemma entity_at_complete:
  assumes "spec_entity p d"
  shows "entity_at (p @ r) = Some (d, r)"
  using assms
proof cases
  case (spec_entity_named nm)
  then obtain h nm' where nm: "nm = h # nm'" by (cases nm) auto
  from spec_entity_named nm have h: "ascii_alnum h" by simp
  then have hh: "h \<noteq> dc_hash" using md_hash_not_alnum by auto
  show ?thesis
    using spec_entity_named nm hh md_named_complete[of nm d r]
    by (simp add: md_ascii_amp md_ascii_semi)
next
  case (spec_entity_decimal ds n c)
  then obtain h ds' where ds: "ds = h # ds'" by (cases ds) auto
  from spec_entity_decimal(2-) have dig: "list_all (dc_digit_p 10) ds" "n = dc_value 10 ds"
    and c: "c = dc_codepoint n"
    by (auto simp: md_numeral_iff md_codepoint_iff)
  from dig ds have "dc_digit_p 10 h" by simp
  then have hx: "h \<noteq> scalar_of 120" "h \<noteq> scalar_of 88"
    by (auto simp: dc_digit_p_def Let_def point_inject[symmetric])
  show ?thesis
    using spec_entity_decimal ds hx md_numeric_complete[of ds 10 r] dig c
    by (simp add: md_ascii_hash_amp md_ascii_semi)
next
  case (spec_entity_hex x ds n c)
  from spec_entity_hex(2-) have dig: "list_all (dc_digit_p 16) ds" "n = dc_value 16 ds"
    and c: "c = dc_codepoint n"
    by (auto simp: md_numeral_iff md_codepoint_iff)
  show ?thesis
    using spec_entity_hex dig c md_numeric_complete[of ds 16 r]
    by (auto simp: md_ascii_hash_amp md_ascii_semi md_ascii_x)
qed

lemma entity_at_head: "entity_at zs = Some (d, r) \<Longrightarrow> \<exists>r0. zs = dc_amp # r0"
  by (cases zs) (auto split: if_splits)

lemma md_entity_at_iff: "spec_dec_entity_at xs \<longleftrightarrow> entity_at xs \<noteq> None"
proof
  assume "spec_dec_entity_at xs"
  then obtain p s d where "xs = p @ s" "spec_entity p d" by (auto simp: spec_dec_entity_at_def)
  then show "entity_at xs \<noteq> None" using entity_at_complete by auto
next
  assume "entity_at xs \<noteq> None"
  then obtain d r where "entity_at xs = Some (d, r)" by auto
  from entity_at_sound[OF this] show "spec_dec_entity_at xs"
    unfolding spec_dec_entity_at_def by blast
qed

subsection \<open>Escapes and entities\<close>

lemma md_special_iff:
  "spec_dec_special c xs \<longleftrightarrow>
    (c = dc_bslash \<and> (\<exists>d r. xs = d # r \<and> ascii_punct d)) \<or> entity_at (c # xs) \<noteq> None"
  by (simp add: spec_dec_special_def spec_dec_backslash_def dc_bslash_def md_entity_at_iff)

lemma md_decode_complete:
  assumes "spec_decode xs ys"
  shows "dc_go acc xs = rev acc @ ys"
  using assms
proof (induction arbitrary: acc rule: spec_decode.induct)
  case spec_decode_nil
  then show ?case by simp
next
  case (spec_decode_escape c xs ys)
  then show ?case by (simp add: spec_dec_backslash_def dc_bslash_def)
next
  case (spec_decode_entity p d xs ys)
  from entity_at_complete[OF spec_decode_entity.hyps(1), of xs]
  have e: "entity_at (p @ xs) = Some (d, xs)" .
  from entity_at_head[OF e] obtain r0 where r0: "p @ xs = dc_amp # r0" by blast
  have ne: "dc_amp \<noteq> dc_bslash" by (simp add: point_inject[symmetric])
  show ?case
    using r0 e ne spec_decode_entity.IH[of "rev d @ acc"]
    by simp
next
  case (spec_decode_plain c xs ys)
  from spec_decode_plain.hyps(1) have ns: "\<not> spec_dec_special c xs" .
  have md: "\<not> ((c = dc_bslash \<and> (\<exists>d r. xs = d # r \<and> ascii_punct d)) \<or> entity_at (c # xs) \<noteq> None)"
    using ns md_special_iff[of c xs] by blast
  have nsa: "\<not> (c = dc_bslash \<and> (\<exists>d r. xs = d # r \<and> ascii_punct d))" "entity_at (c # xs) = None"
    using md by blast+
  note IH = spec_decode_plain.IH[of "c # acc"]
  show ?case
  proof (cases "c = dc_bslash")
    case True
    show ?thesis
    proof (cases xs)
      case Nil
      with True IH show ?thesis by simp
    next
      case (Cons d r)
      with nsa(1) True have "\<not> ascii_punct d" by auto
      with Cons True IH show ?thesis by simp
    qed
  next
    case nb: False
    show ?thesis
    proof (cases "c = dc_amp")
      case True
      with nsa(2) nb IH show ?thesis by simp
    next
      case False
      with nb IH show ?thesis by simp
    qed
  qed
qed

lemma md_decode_exists: "\<exists>ys. spec_decode xs ys"
proof (induction xs rule: length_induct)
  case (1 xs)
  show ?case
  proof (cases xs)
    case Nil
    then show ?thesis by (auto intro: spec_decode_nil)
  next
    case (Cons c r1)
    have IH: "\<And>zs. length zs < length xs \<Longrightarrow> \<exists>ys. spec_decode zs ys" using 1 by blast
    have plain: "\<not> spec_dec_special c r1 \<Longrightarrow> ?thesis"
    proof -
      assume ns: "\<not> spec_dec_special c r1"
      from IH[of r1] Cons obtain ys where "spec_decode r1 ys" by auto
      with ns show ?thesis using Cons by (auto intro: spec_decode_plain)
    qed
    show ?thesis
    proof (cases "entity_at xs")
      case (Some pr)
      obtain d r where pr: "pr = (d, r)" by (cases pr)
      from entity_at_sound[of xs d r] Some pr obtain p where p: "xs = p @ r" "spec_entity p d" by auto
      from entity_at_len[of xs d r] Some pr have "length r < length xs" by simp
      from IH[OF this] obtain ys where "spec_decode r ys" by auto
      with p show ?thesis by (auto intro: spec_decode_entity)
    next
      case None
      show ?thesis
      proof (cases "c = dc_bslash")
        case True
        show ?thesis
        proof (cases r1)
          case Nil
          with True None Cons show ?thesis by (intro plain) (auto simp: md_special_iff)
        next
          case (Cons d r)
          show ?thesis
          proof (cases "ascii_punct d")
            case True
            from IH[of r] \<open>xs = c # r1\<close> Cons obtain ys where "spec_decode r ys" by auto
            from spec_decode_escape[OF True \<open>spec_decode r ys\<close>]
            have "spec_decode (dc_bslash # d # r) (d # ys)" by (simp add: md_bs_eq)
            then show ?thesis using \<open>c = dc_bslash\<close> \<open>xs = c # r1\<close> Cons by auto
          next
            case False
            with \<open>c = dc_bslash\<close> None Cons \<open>xs = c # r1\<close>
            show ?thesis by (intro plain) (auto simp: md_special_iff)
          qed
        qed
      next
        case False
        with None \<open>xs = c # r1\<close> show ?thesis by (intro plain) (auto simp: md_special_iff)
      qed
    qed
  qed
qed

theorem decode_markup_iff: "spec_decode s t \<longleftrightarrow> t = decode_markup s"
proof
  assume "spec_decode s t"
  from md_decode_complete[OF this, of "[]"] show "t = decode_markup s"
    by (simp add: decode_markup_def)
next
  assume t: "t = decode_markup s"
  from md_decode_exists[of s] obtain ys where y: "spec_decode s ys" by blast
  from md_decode_complete[OF y, of "[]"] have "decode_markup s = ys"
    by (simp add: decode_markup_def)
  with y t show "spec_decode s t" by simp
qed

subsection \<open>Label keys\<close>

lemma md_blank_iff: "lk_blank c \<longleftrightarrow> spec_label_blank c"
  by (simp add: lk_blank_def spec_label_blank_def point_inject[symmetric])

lemma md_dropWhile_blank_nil:
  "dropWhile lk_blank xs = [] \<longleftrightarrow> list_all spec_label_blank xs"
  by (simp add: list_all_iff md_blank_iff)

lemma md_lw:
  "lk_words f = (case dropWhile lk_blank f of [] \<Rightarrow> []
     | y # ys \<Rightarrow> takeWhile (\<lambda>c. \<not> lk_blank c) (y # ys) #
                 lk_words (dropWhile (\<lambda>c. \<not> lk_blank c) (y # ys)))"
  by (induction f) auto

lemma md_label_split_words: "spec_label_split f (lk_words f)"
proof (induction f rule: length_induct)
  case (1 f)
  show ?case
  proof (cases "dropWhile lk_blank f")
    case Nil
    then have "list_all spec_label_blank f" by (simp only: md_dropWhile_blank_nil[symmetric])
    moreover have "lk_words f = []" by (subst md_lw) (simp only: Nil list.case)
    ultimately show ?thesis by (simp add: spec_label_split_blank)
  next
    case (Cons y ys)
    let ?nb = "\<lambda>c. \<not> lk_blank c"
    let ?p = "takeWhile lk_blank f"
    let ?w = "takeWhile ?nb (y # ys)"
    let ?r = "dropWhile ?nb (y # ys)"
    have f: "f = ?p @ ?w @ ?r"
      using Cons takeWhile_dropWhile_id[of lk_blank f] takeWhile_dropWhile_id[of ?nb "y # ys"]
      by simp
    have yb: "\<not> lk_blank y" using Cons by (metis dropWhile_eq_Cons_conv)
    have lw: "lk_words f = ?w # lk_words ?r" using Cons by (simp add: md_lw)
    have pb: "list_all spec_label_blank ?p"
      using md_tw_all[of lk_blank f] by (simp add: list_all_iff md_blank_iff)
    have wne: "?w \<noteq> []" using yb by simp
    have wnb: "list_all (\<lambda>c. \<not> spec_label_blank c) ?w"
      using md_tw_all[of ?nb "y # ys"] by (simp only: list_all_iff md_blank_iff)
    have rb: "?r = [] \<or> (\<exists>b r'. ?r = b # r' \<and> spec_label_blank b)"
    proof (cases ?r)
      case Nil
      then show ?thesis by simp
    next
      case (Cons b r')
      then have "lk_blank b" by (metis dropWhile_eq_Cons_conv)
      with Cons show ?thesis by (auto simp: md_blank_iff)
    qed
    have "length ?r < length f"
    proof -
      have "length ?r \<le> length (y # ys)" by (rule length_dropWhile_le)
      moreover have "length f = length ?p + length ?w + length ?r"
        using arg_cong[OF f, of length] by (simp only: length_append)
      moreover have "0 < length ?w" using wne by simp
      ultimately show ?thesis by simp
    qed
    then have "spec_label_split ?r (lk_words ?r)" using 1 by blast
    from spec_label_split_word[OF pb wne wnb rb this] f lw show ?thesis by simp
  qed
qed

lemma md_label_split_unique: "spec_label_split f ws \<Longrightarrow> ws = lk_words f"
proof (induction rule: spec_label_split.induct)
  case (spec_label_split_blank xs)
  then have "dropWhile lk_blank xs = []" by (simp only: md_dropWhile_blank_nil[symmetric])
  then show ?case by (subst md_lw) (simp only: list.case)
next
  case (spec_label_split_word p w r ws)
  from spec_label_split_word(1) have pb: "\<forall>x\<in>set p. lk_blank x"
    by (simp add: list_all_iff md_blank_iff)
  from spec_label_split_word(3) have wb: "\<forall>x\<in>set w. \<not> lk_blank x"
    by (simp add: list_all_iff md_blank_iff)
  from spec_label_split_word(2) obtain y w' where w: "w = y # w'" by (cases w) auto
  with wb have yb: "\<not> lk_blank y" by simp
  have d1: "dropWhile lk_blank (p @ w @ r) = w @ r"
    using pb yb w by simp
  have t1: "takeWhile (\<lambda>c. \<not> lk_blank c) (w @ r) = w"
  proof -
    have "takeWhile (\<lambda>c. \<not> lk_blank c) r = []"
      using spec_label_split_word(4) by (auto simp: md_blank_iff)
    then show ?thesis using wb by simp
  qed
  have d2: "dropWhile (\<lambda>c. \<not> lk_blank c) (w @ r) = r"
  proof -
    have "dropWhile (\<lambda>c. \<not> lk_blank c) r = r"
      using spec_label_split_word(4) by (auto simp: md_blank_iff)
    then show ?thesis using wb by simp
  qed
  show ?case
    using d1 t1 d2 w spec_label_split_word.IH by (simp add: md_lw)
qed

lemma md_join_eq: "spec_label_join ws = lk_join ws"
proof (induction ws rule: spec_label_join.induct)
  case 1
  then show ?case by (simp add: lk_join_def)
next
  case (2 w)
  then show ?case by (simp add: lk_join_def)
next
  case (3 w v ws)
  then show ?case by (simp add: lk_join_def)
qed

theorem label_key_iff: "spec_label raw k \<longleftrightarrow> k = label_key raw"
proof
  assume "spec_label raw k"
  then obtain ws where "spec_label_split (concat (map full_fold raw)) ws" "k = spec_label_join ws"
    by (auto simp: spec_label_def)
  then show "k = label_key raw"
    unfolding label_key_def by (metis md_label_split_unique md_join_eq)
next
  assume "k = label_key raw"
  then show "spec_label raw k"
    unfolding spec_label_def label_key_def
    by (intro exI[of _ "lk_words (concat (map full_fold raw))"])
       (simp add: md_label_split_words md_join_eq)
qed

subsection \<open>Earliest definition\<close>

theorem find_target_iff: "spec_first refs k t \<longleftrightarrow> find_target refs k = Some t"
proof (induction refs)
  case Nil
  then show ?case by (auto elim: spec_first.cases)
next
  case (Cons r refs)
  obtain k' t' where r: "r = (k', t')" by (cases r)
  show ?case
  proof (cases "k' = k")
    case True
    with r show ?thesis by (auto elim: spec_first.cases intro: spec_first_here)
  next
    case False
    with r show ?thesis
      using Cons.IH by (auto elim: spec_first.cases intro: spec_first_later)
  qed
qed

lemma find_target_none_iff: "find_target refs k = None \<longleftrightarrow> (\<forall>t. \<not> spec_first refs k t)"
  by (cases "find_target refs k") (auto simp: find_target_iff)

end
