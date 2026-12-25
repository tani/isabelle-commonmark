theory Decode_Budget
  imports CommonMark_Grammar.Row_Budget CommonMark_Attributes.Decode_Attributes
begin

section \<open>Lengths of decoded text and normalized keys\<close>

lemma dc_numeric_bound: "dc_numeric b xs = Some (v,rest) \<Longrightarrow> length v \<le> 2"
  by (auto simp: dc_numeric_def Let_def split: list.splits if_splits)

lemma dc_named_bound: "dc_named xs = Some (v,rest) \<Longrightarrow> length v \<le> 2"
  by (auto simp: dc_named_def Let_def split: list.splits if_splits option.splits
      dest: entity_name_bound)

lemma dc_after_bound: "dc_after_amp xs = Some (v,rest) \<Longrightarrow> length v \<le> 2"
  by (cases xs) (auto split: if_splits list.splits dest: dc_named_bound dc_numeric_bound)

lemma entity_at_bound: "entity_at xs = Some (v,rest) \<Longrightarrow> length v \<le> 2"
  by (cases xs) (auto split: if_splits dest: dc_after_bound)

lemma dc_go_bound: "length (dc_go acc xs) \<le> length acc + 2 * length xs"
proof (induction xs arbitrary: acc rule: length_induct)
  case (1 xs)
  note smaller = "1.IH"[rule_format]
  show ?case
  proof (cases xs)
    case Nil then show ?thesis by simp
  next
    case (Cons c cs)
    have one: "length (dc_go (c # acc) cs) \<le> length acc + 2 * length xs"
      using smaller[of cs "c # acc"] by (simp add: Cons)
    have two: "cs = d # r \<Longrightarrow> length (dc_go (d # acc) r) \<le> length acc + 2 * length xs" for d r
      using smaller[of r "d # acc"] by (simp add: Cons)
    have ent: "entity_at (c # cs) = Some (v, r) \<Longrightarrow>
        length (dc_go (rev v @ acc) r) \<le> length acc + 2 * length xs" for v r
    proof -
      assume e: "entity_at (c # cs) = Some (v, r)"
      have lt: "length r < length xs" unfolding Cons by (rule entity_at_len[OF e])
      from smaller[OF lt, of "rev v @ acc"] entity_at_bound[OF e] lt
      show ?thesis by (simp only: length_append length_rev; linarith)
    qed
    show ?thesis
      apply (subst Cons)
      apply (subst dc_go.simps(2))
      using one two ent by (auto simp only: split: if_splits list.splits option.splits)
  qed
qed

theorem decode_markup_bound: "length (decode_markup xs) \<le> 2 * length xs"
  using dc_go_bound[of "[]" xs] by (simp add: decode_markup_def)

lemma folded_length: "length (concat (map full_fold xs)) \<le> 3 * length xs"
  by (induction xs) (simp_all add: add_le_mono full_fold_bound)

definition lk_charge :: "source \<Rightarrow> nat" where
  "lk_charge xs = (case xs of [] \<Rightarrow> 0 | c # _ \<Rightarrow> if lk_blank c then 0 else 1)"

lemma charge_drop: "lk_charge (dropWhile (\<lambda>c. \<not> lk_blank c) xs) = 0"
  by (induction xs) (auto simp: lk_charge_def)

lemma lk_padded_bound:
  "length (concat (map (Cons sp) (lk_words xs))) \<le> length xs + lk_charge xs"
proof (induction xs rule: lk_words.induct)
  case 1 show ?case by (simp add: lk_charge_def)
next
  case (2 c xs)
  show ?case
  proof (cases "lk_blank c")
    case True
    have "lk_charge xs \<le> 1" by (cases xs) (simp_all add: lk_charge_def)
    with "2.IH"(1)[OF True] show ?thesis by (simp add: True; linarith)
  next
    case False
    have split: "length (takeWhile (\<lambda>d. \<not> lk_blank d) xs) +
        length (dropWhile (\<lambda>d. \<not> lk_blank d) xs) = length xs"
      by (metis length_append takeWhile_dropWhile_id)
    from "2.IH"(2)[OF False, unfolded charge_drop] split show ?thesis
      by (simp add: False lk_charge_def; linarith)
  qed
qed

lemma joined_key_bound: "length (lk_join (lk_words xs)) \<le> length xs"
proof -
  have "lk_charge xs \<le> 1" by (cases xs) (simp_all add: lk_charge_def)
  then have lim: "length (concat (map (Cons (scalar_of 32)) (lk_words xs))) \<le> length xs + 1"
    using lk_padded_bound[of "scalar_of 32" xs] by linarith
  show ?thesis
  proof (cases "lk_words xs")
    case Nil then show ?thesis by (simp add: lk_join_def)
  next
    case (Cons w ws) with lim show ?thesis by (simp add: lk_join_def)
  qed
qed

theorem label_key_bound: "length (label_key xs) \<le> 3 * length xs"
  unfolding label_key_def by (rule order_trans[OF joined_key_bound folded_length])

end
