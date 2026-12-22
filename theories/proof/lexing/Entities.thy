theory Entities
  imports Markdown.Entity Correspondence.Decode
begin

lemma digit_set: "ref_digit b = dc_digit_p b"
  by (rule ext) (auto simp: ref_digit_def ascii_digit_def dc_digit_p_def Let_def)

lemma numeral_step: "fold (\<lambda>c v. b * v + ref_digit_value c) xs 0 = dc_value b xs"
  by (simp add: dc_value_def foldl_conv_fold ref_digit_value_def dc_digit_val_def Let_def mult.commute)

lemma numeric_match:
  assumes base: "b = 10 \<or> b = 16"
  shows "numeric_body b ds = Some d \<longleftrightarrow> (ds \<noteq> [] \<and> length ds \<le> (if b = 16 then 6 else 7) \<and>
     (\<exists>n c. spec_dec_numeral b ds n \<and> spec_dec_codepoint n c \<and> d = [c]))"
  unfolding numeric_body_def digit_set numeral_step md_numeral_iff[OF base] md_codepoint_iff
  by (simp only: Let_def dc_codepoint_def; split if_split; auto)

lemma body_success:
  assumes "body_lookup w = Some d"
  shows "spec_entity (dc_amp # w @ [dc_semi]) d"
proof (cases w)
  case Nil with assms show ?thesis by simp
next
  case (Cons c cs)
  show ?thesis
  proof (cases "point c = 35")
    case False
    with Cons assms have ent: "entity_name w = Some d" by simp
    have all: "list_all ascii_alnum w" using ent by (auto simp: entity_name_def split: if_splits)
    from spec_entity.spec_entity_named[OF _ all ent] Cons show ?thesis
      by (simp add: md_ascii_amp md_ascii_semi)
  next
    case True
    have cc: "c = dc_hash" by (simp add: point_inject[symmetric] True)
    show ?thesis
    proof (cases "cs \<noteq> [] \<and> point (hd cs) \<in> {88,120}")
      case False
      have num: "numeric_body 10 cs = Some d" using assms Cons True False by auto
      from num obtain n z where h: "cs \<noteq> []" "length cs \<le> 7" "spec_dec_numeral 10 cs n"
        "spec_dec_codepoint n z" "d = [z]" by (auto simp: numeric_match)
      show ?thesis using spec_entity.spec_entity_decimal[OF h(1-4)]
        by (simp add: Cons cc md_ascii_hash_amp md_ascii_semi h(5))
    next
      case h: True
      obtain x ds where cd: "cs = x # ds" using h by (cases cs) auto
      have xx: "x \<in> set (ascii ''xX'')" using h by (auto simp: md_ascii_x cd point_inject[symmetric])
      have num: "numeric_body 16 ds = Some d" using assms Cons True h cd by auto
      from num obtain n z where h: "ds \<noteq> []" "length ds \<le> 6" "spec_dec_numeral 16 ds n"
        "spec_dec_codepoint n z" "d = [z]" by (auto simp: numeric_match)
      show ?thesis using spec_entity.spec_entity_hex[OF xx h(1-4)]
        by (simp add: Cons cc cd md_ascii_hash_amp md_ascii_semi h(5))
    qed
  qed
qed

lemma recognized_body:
  assumes "spec_entity p d"
  obtains w where "p = dc_amp # w @ [dc_semi]" "dc_semi \<notin> set w" "length w \<le> 31" "body_lookup w = Some d"
  using assms
proof cases
  case (spec_entity_named nm)
  then obtain c cs where nm: "nm = c # cs" by (cases nm) auto
  have not_hash: "point c \<noteq> 35" using spec_entity_named(3) nm
    by (auto simp: ascii_alnum_def ascii_alpha_def ascii_digit_def)
  have semi: "dc_semi \<notin> set nm" using spec_entity_named md_semi_not_alnum by (auto simp: list_all_iff)
  show ?thesis by (rule that[of nm])
    (use spec_entity_named semi name_key_width[of nm d] in \<open>simp_all add: md_ascii_amp md_ascii_semi nm not_hash\<close>)
next
  case (spec_entity_decimal ds n c)
  have num: "numeric_body 10 ds = Some [c]" using spec_entity_decimal by (auto simp: numeric_match)
  have ok: "list_all (dc_digit_p 10) ds" using spec_entity_decimal by (simp add: md_numeral_iff)
  have plain: "point (hd ds) \<notin> {88,120}" using ok spec_entity_decimal
    by (cases ds) (auto simp: dc_digit_p_def Let_def)
  have semi: "dc_semi \<notin> set ds" using ok md_semi_not_digit[of 10] by (auto simp: list_all_iff)
  show ?thesis by (rule that[of "dc_hash # ds"])
    (use spec_entity_decimal semi plain num in \<open>auto simp: md_ascii_hash_amp md_ascii_semi dc_hash_def dc_semi_def point_inject[symmetric] point_scalar_of scalar_valid_def\<close>)
next
  case (spec_entity_hex x ds n c)
  have num: "numeric_body 16 ds = Some [c]" using spec_entity_hex by (auto simp: numeric_match)
  have ok: "list_all (dc_digit_p 16) ds" using spec_entity_hex by (simp add: md_numeral_iff)
  have semi: "dc_semi \<notin> set ds" using ok md_semi_not_digit[of 16] by (auto simp: list_all_iff)
  show ?thesis by (rule that[of "dc_hash # x # ds"])
    (use spec_entity_hex num semi in \<open>auto simp: md_ascii_hash_amp md_ascii_semi md_ascii_x point_inject[symmetric]\<close>)
qed
lemma fragment_success:
  assumes "fragment (take 33 xs) = Some (n,d)"
  obtains p r where "xs = p @ r" "n = length p" "spec_entity p d"
proof -
  obtain c cs where word: "take 33 xs = c # cs"
    using assms by (cases "take 33 xs") auto
  let ?w = "takeWhile (\<lambda>x. x \<noteq> dc_semi) cs"
  from assms[unfolded word] have amp: "point c = 38" and semi: "dc_semi \<in> set cs"
    and val: "body_lookup ?w = Some d" and n: "n = 2 + length ?w"
    by (auto simp: Let_def dc_semi_def split: if_splits option.splits)
  have c: "c = dc_amp" by (simp add: point_inject[symmetric] amp)
  have split: "\<exists>r. cs = ?w @ dc_semi # r"
    using semi by (induction cs) auto
  then obtain r where h: "cs = ?w @ dc_semi # r" by blast
  have eq: "xs = (dc_amp # ?w @ [dc_semi]) @ r @ drop 33 xs"
    using append_take_drop_id[of 33 xs, unfolded word c] by (subst (asm) h) simp
  show thesis by (rule that[OF eq _ body_success[OF val]]) (simp add: n)
qed

lemma fragment_complete:
  assumes "spec_entity p d"
  shows "fragment (take 33 (p @ xs)) = Some (length p,d)"
proof -
  obtain w where p: "p = dc_amp # w @ [dc_semi]" and semi: "dc_semi \<notin> set w"
     and len: "length w \<le> 31" and lookup: "body_lookup w = Some d"
    by (rule recognized_body[OF assms])
  have short: "length p \<le> 33" by (simp add: p len)
  have take: "take 33 (p @ xs) = p @ take (33 - length p) xs"
    by (simp only: take_append take_all[OF short])
  have stop: "takeWhile (\<lambda>x. x \<noteq> dc_semi) (w @ dc_semi # r) = w" for r
    using semi by (induction w) auto
  have eq: "scalar_of 59 = dc_semi" by (simp add: dc_semi_def)
  show ?thesis by (subst take) (simp add: p eq Let_def stop lookup)
qed

theorem fragment_iff:
  "fragment (take 33 xs) = Some (n,d) \<longleftrightarrow>
     (\<exists>r. entity_at xs = Some (d,r) \<and> n = length xs - length r)"
proof
  assume "fragment (take 33 xs) = Some (n,d)"
  then obtain p r where facts: "xs = p @ r" "n = length p" "spec_entity p d"
    by (rule fragment_success)
  show "\<exists>r. entity_at xs = Some (d,r) \<and> n = length xs - length r"
    by (intro exI[of _ r]) (simp add: facts entity_at_complete)
next
  assume "\<exists>r. entity_at xs = Some (d,r) \<and> n = length xs - length r"
  then obtain p r where "xs = p @ r" "n = length xs - length r" "spec_entity p d"
    using entity_at_sound by blast
  then show "fragment (take 33 xs) = Some (n,d)" by (simp add: fragment_complete del: take_append)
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
  assumes "\<not> spec_dec_special c xs"
  shows "decode_chunk (take 33 (c # xs)) = (1, [c])"
proof -
  have miss: "entity_at (c # xs) = None" using assms unfolding spec_dec_special_def md_entity_at_iff by blast
  have none: "fragment (take 33 (c # xs)) = None"
    by (cases "fragment (take 33 (c # xs))") (auto simp only: fragment_iff miss option.distinct split: prod.splits)
  have esc: "\<not> (c = scalar_of 92 \<and> take 32 xs \<noteq> [] \<and> ascii_punct (hd (take 32 xs)))"
    using assms by (cases xs) (auto simp: spec_dec_special_def spec_dec_backslash_def)
  have take: "take 33 (c # xs) = c # take 32 xs" by simp
  show ?thesis by (simp only: take decode_chunk_def list.case esc if_False none[unfolded take] option.simps)
qed

lemma all_translatable:
  assumes dis: "i \<noteq> j" and inv: "\<And>c. dec (raw c) = c" and d: "spec_decode xs ys"
  shows "translatable i j raw dec enc xs ys"
  using d
proof induction
  case spec_decode_nil
  show ?case unfolding translatable_def
  proof (intro allI impI)
    fix s n assume top: "s i = map raw []"
    have eq: "s(i := [], j := rev (map enc []) @ s j) = s" using top dis by (auto simp: fun_eq_iff)
    show "derives n (translate i j dec enc) s [] (s(i := [], j := rev (map enc []) @ s j))"
      unfolding eq translate_def by (rule derives.stop) (simp add: peek_def top)
  qed
next
  case (spec_decode_escape c xs ys)
  show ?case using translate_extend[where p="[spec_dec_backslash,c]" and d="[c]" and raw=raw and dec=dec,
        OF dis inv _ _ spec_decode_escape.IH] spec_decode_escape.hyps(1)
    by (simp add: decode_chunk_def spec_dec_backslash_def)
next
  case (spec_decode_entity p d xs ys)
  obtain w where p: "p = dc_amp # w @ [dc_semi]" by (rule recognized_body[OF spec_decode_entity.hyps(1)])
  have frag: "fragment (take 33 (p @ xs)) = Some (length p,d)" by (rule fragment_complete[OF spec_decode_entity.hyps(1)])
  have chunk: "decode_chunk (take 33 (p @ xs)) = (length p,d)"
  proof -
    have amp: "dc_amp \<noteq> scalar_of 92" by (simp add: point_inject[symmetric] point_scalar_of scalar_valid_def)
    obtain z where z: "take 33 (p @ xs) = dc_amp # z" by (simp add: p)
    show ?thesis using frag by (simp only: z decode_chunk_def list.case amp simp_thms if_False option.simps)
  qed
  show ?case by (rule translate_extend[where raw=raw and dec=dec, OF dis inv _ chunk spec_decode_entity.IH]) (simp add: p)
next
  case (spec_decode_plain c xs ys)
  have chunk: "decode_chunk (take 33 ([c] @ xs)) = (length [c],[c])"
    using gap_chunk[OF spec_decode_plain.hyps(1)] by simp
  from translate_extend[where raw=raw and dec=dec, OF dis inv _ chunk spec_decode_plain.IH]
  show ?case by simp
qed

theorem translate_derives:
  assumes "i \<noteq> j" "\<And>c. dec (raw c) = c" "s i = map raw xs" "length xs \<le> n"
    "length (s j) + length (decode_markup xs) \<le> n"
  shows "derives n (translate i j dec enc) s [] (s(i := [], j := rev (map enc (decode_markup xs)) @ s j))"
  by (rule all_translatable[where raw=raw and dec=dec and i=i and j=j and xs=xs and ys="decode_markup xs",
       OF assms(1,2) _, unfolded translatable_def, rule_format]) (use assms in \<open>simp_all add: decode_markup_iff\<close>)

end
