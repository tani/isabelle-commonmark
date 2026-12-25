theory Entity_Correct
  imports CommonMark_Grammar.Entity CommonMark_Attributes.Decode_Attributes
begin

section \<open>Bounded character-reference lookahead agrees with the decoder\<close>

text \<open>The bounded fragment table of the machine and the local attribute @{const entity_at}
  recognize the same references, and decoding a field by repeated bounded chunks
  produces @{const decode_markup}.\<close>

lemma digit_set: "ref_digit b = dc_digit_p b"
  by (rule ext) (auto simp: ref_digit_def ascii_digit_def dc_digit_p_def Let_def)

lemma numeral_step: "fold (\<lambda>c v. b * v + ref_digit_value c) xs 0 = dc_value b xs"
  by (simp add: dc_value_def foldl_conv_fold ref_digit_value_def dc_digit_val_def Let_def mult.commute)

lemma numeric_match:
  "numeric_body b ds = Some d \<longleftrightarrow> (ds \<noteq> [] \<and> length ds \<le> (if b = 16 then 6 else 7) \<and>
     list_all (dc_digit_p b) ds \<and> d = [dc_codepoint (dc_value b ds)])"
  unfolding numeric_body_def digit_set numeral_step dc_codepoint_def
  by (auto simp: Let_def)

lemma semi_split:
  "dc_semi \<notin> set u \<Longrightarrow> dc_semi \<notin> set v \<Longrightarrow> u @ dc_semi # a = v @ dc_semi # b \<Longrightarrow> u = v \<and> a = b"
proof (induction u arbitrary: v)
  case Nil then show ?case by (cases v) auto
next
  case (Cons c u) then show ?case by (cases v) auto
qed

lemma takeWhile_semi: "dc_semi \<in> set cs \<Longrightarrow> \<exists>r. cs = takeWhile (\<lambda>x. x \<noteq> dc_semi) cs @ dc_semi # r"
proof (induction cs)
  case Nil then show ?case by simp
next
  case (Cons a cs) then show ?case by (cases "a = dc_semi") auto
qed

lemma entity_body:
  assumes "entity_at xs = Some (d, r)"
  obtains w where "xs = dc_amp # w @ dc_semi # r" "dc_semi \<notin> set w" "length w \<le> 31"
    "body_lookup w = Some d"
  using assms
proof (cases rule: entity_at_cases)
  case (1 nm)
  then obtain c cs where nm: "nm = c # cs" by (cases nm) auto
  have alnum: "ascii_alnum c" using 1 nm by simp
  have not_hash: "point c \<noteq> 35"
    using alnum by (auto simp: ascii_alnum_def ascii_alpha_def ascii_digit_def)
  have semi: "dc_semi \<notin> set nm" using 1 dc_semi_not_alnum by (auto simp: list_all_iff)
  show thesis by (rule that[of nm])
    (use 1 semi name_key_width[of nm d] not_hash nm in simp_all)
next
  case (2 ds)
  obtain h t where ds: "ds = h # t" using 2 by (cases ds) auto
  have hd: "dc_digit_p 10 h" using 2 ds by simp
  have plain: "point h \<notin> {88,120}" using hd by (auto simp: dc_digit_p_def Let_def)
  have semi: "dc_semi \<notin> set ds" using 2 dc_semi_not_digit[of 10] by (auto simp: list_all_iff)
  show thesis by (rule that[of "dc_hash # ds"])
    (use 2 ds plain semi in \<open>auto simp: numeric_match\<close>)
next
  case (3 x ds)
  have semi: "dc_semi \<notin> set ds" using 3 dc_semi_not_digit[of 16] by (auto simp: list_all_iff)
  have x: "x \<noteq> dc_semi" using 3(2) by (auto simp: dc_semi_def)
  have x': "point x \<in> {88,120}" using 3(2) by auto
  show thesis by (rule that[of "dc_hash # x # ds"])
    (use 3 semi x x' in \<open>auto simp: numeric_match\<close>)
qed

lemma body_entity:
  assumes "dc_semi \<notin> set w" "body_lookup w = Some d"
  shows "entity_at (dc_amp # w @ dc_semi # r) = Some (d, r)"
proof (cases w)
  case Nil with assms show ?thesis by simp
next
  case (Cons c cs)
  show ?thesis
  proof (cases "point c = 35")
    case False
    with Cons assms have ent: "entity_name w = Some d" by simp
    have all: "list_all ascii_alnum w" using ent by (auto simp: entity_name_def split: if_splits)
    have ne: "w \<noteq> []" using Cons by simp
    show ?thesis using entity_at_named[OF ne all ent] by simp
  next
    case True
    have cc: "c = dc_hash" by (simp add: point_inject[symmetric] True)
    show ?thesis
    proof (cases "cs \<noteq> [] \<and> point (hd cs) \<in> {88,120}")
      case False
      with assms Cons True have num: "numeric_body 10 cs = Some d" by auto
      then have h: "cs \<noteq> []" "length cs \<le> 7" "list_all (dc_digit_p 10) cs"
        "d = [dc_codepoint (dc_value 10 cs)]" by (auto simp: numeric_match)
      show ?thesis using entity_at_decimal[OF h(1) h(3) h(2), of r] h(4) Cons cc by simp
    next
      case h: True
      obtain x ds where cd: "cs = x # ds" using h by (cases cs) auto
      have xx: "x = scalar_of 120 \<or> x = scalar_of 88"
        using h cd by (auto simp: point_inject[symmetric])
      have num: "numeric_body 16 ds = Some d" using assms Cons True h cd by auto
      then have k: "ds \<noteq> []" "length ds \<le> 6" "list_all (dc_digit_p 16) ds"
        "d = [dc_codepoint (dc_value 16 ds)]" by (auto simp: numeric_match)
      show ?thesis using entity_at_hex[OF xx k(1) k(3) k(2), of r] k(4) Cons cc cd by simp
    qed
  qed
qed

theorem fragment_iff:
  "fragment (take 33 xs) = Some (n,d) \<longleftrightarrow>
     (\<exists>r. entity_at xs = Some (d,r) \<and> n = length xs - length r)"
proof
  assume frag: "fragment (take 33 xs) = Some (n,d)"
  obtain c cs where word: "take 33 xs = c # cs"
    using frag by (cases "take 33 xs") auto
  let ?w = "takeWhile (\<lambda>x. x \<noteq> dc_semi) cs"
  from frag[unfolded word] have amp: "point c = 38" and semi: "dc_semi \<in> set cs"
    and val: "body_lookup ?w = Some d" and n: "n = 2 + length ?w"
    by (auto simp: Let_def dc_semi_def split: if_splits option.splits)
  have c: "c = dc_amp" by (simp add: point_inject[symmetric] amp)
  have nosemi: "dc_semi \<notin> set ?w" by (induction cs) auto
  obtain r where h: "cs = ?w @ dc_semi # r" using semi takeWhile_semi by blast
  have xs: "xs = dc_amp # ?w @ dc_semi # (r @ drop 33 xs)"
    using append_take_drop_id[of 33 xs, unfolded word c] by (subst (asm) h) simp
  have ent: "entity_at xs = Some (d, r @ drop 33 xs)"
    using body_entity[OF nosemi val, of "r @ drop 33 xs"] xs by simp
  have lx: "length xs = length (dc_amp # ?w @ dc_semi # (r @ drop 33 xs))" by (rule arg_cong[OF xs])
  have "n = length xs - length (r @ drop 33 xs)" using n lx by (simp only: length_append length_Cons; arith)
  then show "\<exists>r. entity_at xs = Some (d,r) \<and> n = length xs - length r" using ent by blast
next
  assume "\<exists>r. entity_at xs = Some (d,r) \<and> n = length xs - length r"
  then obtain r where ent: "entity_at xs = Some (d,r)" and n: "n = length xs - length r" by blast
  obtain w where xs: "xs = dc_amp # w @ dc_semi # r" and semi: "dc_semi \<notin> set w"
    and len: "length w \<le> 31" and look: "body_lookup w = Some d" by (rule entity_body[OF ent])
  have take: "take 33 xs = dc_amp # w @ dc_semi # take (31 - length w) r"
  proof -
    have k: "32 - length w = Suc (31 - length w)" using len by arith
    show ?thesis using len by (simp add: xs k)
  qed
  have stop: "takeWhile (\<lambda>x. x \<noteq> dc_semi) (w @ dc_semi # t) = w" for t
    using semi by (induction w) auto
  have eq: "n = 2 + length w" using n xs by simp
  have s59: "scalar_of 59 = dc_semi" by (simp add: dc_semi_def)
  show "fragment (take 33 xs) = Some (n,d)"
    using semi by (simp add: take stop look eq Let_def s59 del: take_Cons)
qed

lemma entity_short:
  assumes "entity_at xs = Some (d, r)"
  shows "length d \<le> 2" "length r < length xs"
proof -
  show "length d \<le> 2"
    using assms by (cases rule: entity_at_cases) (auto dest: entity_name_bound)
  show "length r < length xs" by (rule entity_at_len[OF assms])
qed

lemma fragment_short:
  assumes "fragment (take 33 xs) = Some (k,d)"
  shows "length d \<le> 2" "k \<le> length xs"
proof -
  from assms[unfolded fragment_iff] obtain r where ent: "entity_at xs = Some (d,r)" "k = length xs - length r" by blast
  show "length d \<le> 2" by (rule entity_short(1)[OF ent(1)])
  show "k \<le> length xs" using ent(2) by simp
qed

section \<open>Pass correctness on a complete field\<close>

definition translatable :: "'i \<Rightarrow> 'i \<Rightarrow> (scalar \<Rightarrow> 'a) \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow> (scalar \<Rightarrow> 'a) \<Rightarrow> source \<Rightarrow> source \<Rightarrow> bool" where
  "translatable i j raw dec enc xs ys \<longleftrightarrow> (\<forall>s n.
     s i = map raw xs \<longrightarrow> length xs \<le> n \<longrightarrow> length (s j) + length ys \<le> n \<longrightarrow>
     derives n (translate i j dec enc) s [] (s(i := [], j := rev (map enc ys) @ s j)))"

lemma translate_extend:
  assumes dis: "i \<noteq> j" and inv: "\<And>c. dec (raw c) = c" and ne: "p \<noteq> []"
      and chunk: "decode_chunk (take 33 (p @ xs)) = (length p,d)"
      and tail: "translatable i j raw dec enc xs ys"
  shows "translatable i j raw dec enc (p @ xs) (d @ ys)"
  unfolding translatable_def
proof (intro allI impI)
  fix s n
  assume top: "s i = map raw (p @ xs)" and bound: "length (p @ xs) \<le> n"
    and room: "length (s j) + length (d @ ys) \<le> n"
  let ?u = "s(i := map raw xs, j := rev (map enc d) @ s j)"
  have cap: "length (s i) \<le> n" using bound top by simp
  have avail: "length (s j) + length d \<le> n" using room by simp
  have cont: "derives n (translate i j dec enc) ?u [] (?u(i := [], j := rev (map enc ys) @ ?u j))"
    apply (rule tail[unfolded translatable_def, rule_format])
      using dis apply simp
     using bound apply simp
    using room by (simp; linarith)
  have eq: "?u(i := [], j := rev (map enc ys) @ ?u j) =
        s(i := [], j := rev (map enc (d @ ys)) @ s j)"
    using dis by (auto simp: fun_eq_iff)
  show "derives n (translate i j dec enc) s [] (s(i := [], j := rev (map enc (d @ ys)) @ s j))"
    by (rule translate_more[where raw=raw and p=p and xs=xs and d=d, OF dis inv top cap avail ne chunk cont[unfolded eq]])
qed

lemma gap_chunk:
  assumes "\<not> (c = dc_bslash \<and> (\<exists>d r. xs = d # r \<and> ascii_punct d))" "entity_at (c # xs) = None"
  shows "decode_chunk (take 33 (c # xs)) = (1, [c])"
proof -
  have none: "fragment (take 33 (c # xs)) = None"
    by (cases "fragment (take 33 (c # xs))") (use assms(2) in \<open>auto simp only: fragment_iff option.distinct split: prod.splits\<close>)
  have esc: "\<not> (c = scalar_of 92 \<and> take 32 xs \<noteq> [] \<and> ascii_punct (hd (take 32 xs)))"
    using assms(1) by (cases xs) (auto simp: dc_bslash_def)
  have take: "take 33 (c # xs) = c # take 32 xs" by simp
  show ?thesis by (simp only: take decode_chunk_def list.case esc if_False none[unfolded take] option.simps)
qed

lemma all_translatable:
  assumes dis: "i \<noteq> j" and inv: "\<And>c. dec (raw c) = c"
  shows "translatable i j raw dec enc xs (decode_markup xs)"
proof (induction xs rule: length_induct)
  case (1 xs)
  note IH = 1[rule_format]
  show ?case
  proof (cases xs)
    case Nil
    show ?thesis unfolding Nil translatable_def
    proof (intro allI impI)
      fix s n assume top: "s i = map raw []"
      have eq: "s(i := [], j := rev (map enc []) @ s j) = s" using top dis by (auto simp: fun_eq_iff)
      show "derives n (translate i j dec enc) s [] (s(i := [], j := rev (map enc (decode_markup [])) @ s j))"
        unfolding decode_markup_Nil eq translate_def by (rule derives.stop) (simp add: peek_def top)
    qed
  next
    case (Cons c r)
    show ?thesis
    proof (cases "entity_at xs")
      case (Some pr)
      obtain d r' where pr: "pr = (d, r')" by (cases pr)
      have ent: "entity_at xs = Some (d, r')" using Some pr by simp
      obtain u where u: "xs = u @ r'" using entity_at_extent[OF ent] by blast
      have lt: "length r' < length xs" by (rule entity_at_len[OF ent])
      have ne: "u \<noteq> []" using u lt by (cases u) auto
      have frag: "fragment (take 33 xs) = Some (length u, d)"
        unfolding fragment_iff using ent u by (auto simp: u)
      have amp: "c = dc_amp" using entity_at_head[OF ent] Cons by auto
      have chunk: "decode_chunk (take 33 (u @ r')) = (length u, d)"
      proof -
        have amp92: "dc_amp \<noteq> scalar_of 92" by (simp add: dc_amp_def)
        obtain z where z: "take 33 xs = dc_amp # z" using Cons amp by simp
        show ?thesis using frag unfolding u[symmetric] by (simp only: z decode_chunk_def list.case amp92 simp_thms if_False option.simps u[symmetric])
      qed
      have dm: "decode_markup xs = d @ decode_markup r'" using decode_markup_entity ent Cons by simp
      have tr: "translatable i j raw dec enc (u @ r') (d @ decode_markup r')"
        by (rule translate_extend[where raw=raw and dec=dec, OF dis inv ne chunk IH[OF lt]])
      show ?thesis by (subst dm, subst u, rule tr)
    next
      case None
      show ?thesis
      proof (cases "c = dc_bslash \<and> (\<exists>d t. r = d # t \<and> ascii_punct d)")
        case True
        then obtain d t where rr: "r = d # t" "ascii_punct d" and cb: "c = dc_bslash" by blast
        have dm: "decode_markup xs = d # decode_markup t"
          using decode_markup_escape[OF rr(2), of t] Cons rr cb by simp
        have chunk: "decode_chunk (take 33 ([c, d] @ t)) = (length [c, d], [d])"
          using rr cb by (simp add: decode_chunk_def dc_bslash_def)
        have lt: "length t < length xs" using Cons rr by simp
        show ?thesis using translate_extend[where p="[c,d]" and d="[d]" and raw=raw and dec=dec,
              OF dis inv _ chunk IH[OF lt]] dm Cons rr by simp
      next
        case False
        have dm: "decode_markup xs = c # decode_markup r"
          using decode_markup_plain False None Cons by simp
        have chunk: "decode_chunk (take 33 ([c] @ r)) = (length [c], [c])"
          using gap_chunk[OF False] None Cons by simp
        have lt: "length r < length xs" using Cons by simp
        show ?thesis using translate_extend[where p="[c]" and d="[c]" and raw=raw and dec=dec,
              OF dis inv _ chunk IH[OF lt]] dm Cons by simp
      qed
    qed
  qed
qed

theorem translate_derives:
  assumes "i \<noteq> j" "\<And>c. dec (raw c) = c" "s i = map raw xs" "length xs \<le> n"
    "length (s j) + length (decode_markup xs) \<le> n"
  shows "derives n (translate i j dec enc) s [] (s(i := [], j := rev (map enc (decode_markup xs)) @ s j))"
  by (rule all_translatable[where raw=raw and dec=dec and i=i and j=j and xs=xs,
       OF assms(1,2), unfolded translatable_def, rule_format]) (use assms in simp_all)

end
