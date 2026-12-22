theory Match_Inline_Base
  imports CommonMark_Spec.Spec_Inline CommonMark_Convert.Convert_Inline Match_Emphasis
begin

section \<open>Correspondence of the inline scanner with the relational inline rules\<close>

subsection \<open>Characters\<close>

lemma mi_consts [simp]:
  "inl_tick = cvi_tick" "inl_bslash = cvi_bslash" "inl_amp = cvi_amp" "inl_lt = cvi_lt"
  "inl_gt = cvi_gt" "inl_lbr = cvi_lbr" "inl_rbr = cvi_rbr" "inl_bang = cvi_bang"
  "inl_lf = cvi_lf" "inl_sp = cvi_sp"
  by (simp_all add: inl_tick_def cvi_tick_def inl_bslash_def cvi_bslash_def inl_amp_def
      cvi_amp_def inl_lt_def cvi_lt_def inl_gt_def cvi_gt_def inl_lbr_def cvi_lbr_def
      inl_rbr_def cvi_rbr_def inl_bang_def cvi_bang_def inl_lf_def cvi_lf_def inl_sp_def cvi_sp_def)

lemma mi_star: "emph_star = cvi_star" and mi_under: "emph_under = cvi_under"
  by (simp_all add: emph_star_def cvi_star_def emph_under_def cvi_under_def)

lemma mi_delim: "emph_delim c \<longleftrightarrow> c = cvi_star \<or> c = cvi_under"
  by (simp add: emph_delim_def mi_star mi_under)

subsection \<open>The character before a lexeme\<close>

text \<open>Flanking inspects the preceding character only through its class.\<close>

definition mi_pe :: "scalar option \<Rightarrow> scalar option \<Rightarrow> bool" where
  "mi_pe a b = (emph_space a = emph_space b \<and> emph_punct a = emph_punct b)"

lemma mi_pe_refl [simp]: "mi_pe a a"
  by (simp add: mi_pe_def)

lemma mi_flank_pe:
  "mi_pe a b \<Longrightarrow> spec_flank a d n co cc \<longleftrightarrow> spec_flank b d n co cc"
  by (simp add: mi_pe_def spec_flank_def emph_can_open_def emph_can_close_def
      emph_left_flanking_def emph_right_flanking_def)

lemma mi_prev_last:
  assumes "s = u @ s1" "u \<noteq> []"
  shows "inl_prev prev s s1 = Some (last u)"
proof -
  from assms have "length s1 < length s" by (cases u) simp_all
  then show ?thesis using assms
    by (simp add: inl_prev_def nth_append last_conv_nth)
qed

lemma mi_pe_space: "mi_pe (Some a) (Some b) \<longleftrightarrow> (unicode_space a = unicode_space b \<and>
    (ascii_punct a \<or> unicode_punct a) = (ascii_punct b \<or> unicode_punct b))"
  by (simp add: mi_pe_def emph_space_def emph_punct_def)

subsection \<open>Lexemes\<close>

fun mi_conv :: "spec_piece \<Rightarrow> piece" where
  "mi_conv (Atom a) = Node a"
| "mi_conv (Run d n co cc) = Delims d n co cc"

fun mi_valid :: "spec_piece \<Rightarrow> bool" where
  "mi_valid (Atom a) = True"
| "mi_valid (Run d n co cc) = (0 < n)"

lemma mi_spec_conv [simp]: "ec_spec (mi_conv x) = x"
  by (cases x) simp_all

lemma mi_map_spec_conv [simp]: "map ec_spec (map mi_conv xs) = xs"
  by (induction xs) simp_all

lemma mi_positive: "list_all ec_positive (map mi_conv xs) \<longleftrightarrow> list_all mi_valid xs"
  by (induction xs) (simp_all, case_tac a, simp_all)

lemma mi_cons_eq: "cvi_cons x r = inl_cons x r"
  by (cases x; cases r) (auto simp: cvi_cons_def inl_cons_def split: inline.splits)

lemma mi_merge_eq:
  "cvi_merge x = inl_norm x \<and> cvi_merges xs = inl_norms xs"
  by (rule cvi_merge_cvi_merges.induct[of "\<lambda>x. cvi_merge x = inl_norm x"
       "\<lambda>xs. cvi_merges xs = inl_norms xs"]) (simp_all add: mi_cons_eq)

lemma mi_item_valid:
  "inl_items refs nest prev s ps lk rest \<Longrightarrow> list_all mi_valid ps"
  "inl_item refs prev s ps lk rest \<Longrightarrow> list_all mi_valid ps"
  by (induction rule: inl_items_inl_item.inducts) auto

end
