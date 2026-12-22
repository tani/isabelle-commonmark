theory Match_Extent
  imports CommonMark_Spec.Spec_Inline
begin

section \<open>Source consumed by inline derivations\<close>

text \<open>The residual word is a suffix, not just a shorter list. A successful
  link consumes either nothing after the text or a span ending in a closing
  bracket or parenthesis. The delimiter to its right sees punctuation.\<close>

lemma word_tail_trans:
  "(\<exists>p. s = p @ u) \<Longrightarrow> (\<exists>q. u = q @ r) \<Longrightarrow> \<exists>p. s = p @ r"
  by (metis append_assoc)

lemma word_tail_cons:
  "(\<exists>p. s = p @ r) \<Longrightarrow> \<exists>p. c # s = p @ r"
  by (metis append_Cons)

lemma word_tail_drop: "\<exists>p. xs = p @ dropWhile P xs"
  by (metis takeWhile_dropWhile_id)

lemma word_tail_ws: "\<exists>p. xs = p @ ref_ws xs"
proof (rule word_tail_trans[OF word_tail_drop[of _ horizontal]])
  show "\<exists>p. dropWhile horizontal xs = p @ ref_ws xs"
    by (cases "dropWhile horizontal xs") (auto simp: ref_ws_def simp del: dropWhile_eq_Nil_conv intro: word_tail_cons word_tail_drop)
qed

lemma word_tail_dest:
  "ref_dest s = Some (d,r) \<Longrightarrow> \<exists>p. s = p @ r"
  by (auto simp: ref_dest_def simp del: ref_bare.simps split: list.splits if_splits
       dest!: ref_angle_extent ref_bare_extent; metis append_assoc append_Cons append_Nil)

lemma word_tail_title:
  "ref_title s = Some (t,r) \<Longrightarrow> \<exists>p. s = p @ r"
  by (auto simp: ref_title_def split: list.splits if_splits option.splits prod.splits
       dest!: ref_title_extent; metis append_Cons append_assoc append_Nil)

lemma word_tail_inline:
  assumes "ref_inline_tail s = Some (d,t,r)"
  shows "\<exists>p. s = p @ scalar_of 41 # r"
proof -
  have close: "\<exists>p. x = p @ scalar_of 41 # r" if "ref_ws x = e # r" "point e = 41" for x e
  proof -
    have "e = scalar_of 41" using that(2) by (simp add: point_inject[symmetric] point_scalar_of scalar_valid_def)
    then show ?thesis using word_tail_ws[of x] that(1) by simp
  qed
  have dest: "\<exists>p. c # u = p @ v" if "ref_dest (ref_ws u) = Some (a,v)" for c u a v
    by (rule word_tail_cons, rule word_tail_trans[OF word_tail_ws word_tail_dest[OF that]])
  have title: "\<exists>p. u = p @ v" if "ref_title (ref_ws u) = Some (a,v)" for u a v
    by (rule word_tail_trans[OF word_tail_ws word_tail_title[OF that]])
  from assms obtain c u a v where s: "s = c # u" and d: "ref_dest (ref_ws u) = Some (a,v)"
    and endp: "(\<exists>e. ref_ws v = e # r \<and> point e = 41) \<or>
      (\<exists>b w f. ref_title (ref_ws v) = Some (b,w) \<and> ref_ws w = f # r \<and> point f = 41)"
    by (auto simp: ref_inline_tail_def Let_def split: list.splits if_splits option.splits prod.splits)
  show ?thesis unfolding s
  proof (rule word_tail_trans[OF dest[OF d]])
    from endp show "\<exists>p. v = p @ scalar_of 41 # r"
      by (blast intro: close word_tail_trans[OF title])
  qed
qed

lemma word_tail_label:
  "ref_label_scan s = Some (lab,r) \<Longrightarrow> \<exists>p. s = p @ inl_rbr # r"
  by (auto simp: ref_label_scan_def inl_rbr_def split: list.splits if_splits option.splits prod.splits
       dest!: ref_label_extent; metis append_Cons)

lemma word_tail_follow:
  "ref_follow s = Some (lab,r) \<Longrightarrow> \<exists>p. s = p @ inl_rbr # r"
  by (auto simp: ref_follow_def inl_rbr_def point_inject[symmetric] point_scalar_of scalar_valid_def
       split: list.splits if_splits dest: word_tail_label[unfolded inl_rbr_def]
       intro: exI[of _ "[hd s]"])

lemma link_tail_extent:
  "spec_link_tail defs raw after t rest \<Longrightarrow>
    after = rest \<or> (\<exists>p. after = p @ inl_rbr # rest \<or> after = p @ scalar_of 41 # rest)"
  by (cases rule: spec_link_tail.cases)
    (blast dest: word_tail_inline word_tail_label word_tail_follow)+

lemma word_tail_link:
  "spec_link_tail defs raw after t rest \<Longrightarrow> \<exists>p. after = p @ rest"
  by (drule link_tail_extent) (auto; metis append_Nil append_assoc append_Cons)

lemma word_tail_append:
  "(\<exists>p. s = p @ r) \<Longrightarrow> \<exists>p. ys @ s = p @ r"
  by (metis append_assoc)

lemma inl_sequences_extent:
  "inl_items defs nested prev s ps lk rest \<Longrightarrow>
     (\<exists>p. s = p @ rest) \<and> (rest = [] \<or> (nested \<and> hd rest = inl_rbr))"
  "inl_item defs q u qs flag r \<Longrightarrow> \<exists>p. u = p @ r"
proof (induction rule: inl_items_inl_item.inducts)
  case (items_step s nested prev p1 l1 s1 p2 l2 rest)
  then show ?case by (blast intro: word_tail_trans)
next
  case (item_eol s h s1 prev)
  have "\<exists>p. s = p @ inl_lf # s1" using word_tail_drop[of s horizontal] item_eol by simp
  then show ?case by (rule word_tail_trans) (rule word_tail_cons[OF word_tail_drop])
qed (auto simp: inl_code_span_def inl_tick_run_def inl_autolink_def inl_entity_def inl_html_def
       intro: word_tail_cons word_tail_append word_tail_drop dest: word_tail_link)

lemmas inl_items_suffix = inl_sequences_extent(1)[THEN conjunct1]
lemmas inl_items_stop = inl_sequences_extent(1)[THEN conjunct2]
lemmas inl_item_suffix = inl_sequences_extent(2)

end
