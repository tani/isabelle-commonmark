theory HTML_Tag_Correct
  imports CommonMark_Grammar.HTML_Tag CommonMark_Attributes.Tag_Attributes
begin

section \<open>Tag-state postconditions\<close>

abbreviation tag_rest :: "tag_state \<Rightarrow> source \<Rightarrow> source option" where
  "tag_rest \<equiv> leftover tag_edge"

lemma tag_classes:
  "tape_tagch = hx_tagch" "attr_head = hx_attr0" "attr_more = hx_attrch" "unquoted = hx_unq"
  by (rule ext; auto simp: tape_tagch_def attr_head_def attr_more_def unquoted_def hx_tagch_def hx_attr0_def
       hx_attrch_def hx_unq_def hx_lt_def hx_gt_def hx_eq_def hx_sq_def hx_dq_def hx_lf_def hx_ch_def)+

lemma tag_chars:
  "scalar_of 10 = hx_lf" "scalar_of 34 = hx_dq" "scalar_of 39 = hx_sq" "scalar_of 47 = hx_slash"
  "scalar_of 60 = hx_lt" "scalar_of 61 = hx_eq" "scalar_of 62 = hx_gt"
  by (simp_all add: hx_lf_def hx_dq_def hx_sq_def hx_lt_def hx_gt_def hx_eq_def hx_slash_def hx_ch_def)

fun on_edge :: "tag_state edge \<Rightarrow> source \<Rightarrow> source option" where
  "on_edge FailEdge xs = None"
| "on_edge LastEdge xs = Some xs"
| "on_edge (NextEdge q) xs = tag_rest q xs"

lemma tag_Cons: "tag_rest q (x # xs) = on_edge (tag_edge q x) xs"
  by (cases "tag_edge q x") (simp_all add: leftover_Cons)

lemma tag_run:
  assumes "\<And>x. tag_edge q x = (if p x then NextEdge q else tag_edge r x)"
  shows "tag_rest q xs = tag_rest r (dropWhile p xs)"
  by (induction xs) (auto simp: tag_Cons assms)

lemma tag_derives:
  "tag_rest (MoreName close) xs = tag_rest (GapState (if close then CloseGap else OpenGap) False False)
       (dropWhile hx_tagch xs)"
  "tag_rest MoreAttr xs = tag_rest (GapState AttrGap False False) (dropWhile hx_attrch xs)"
  "tag_rest BareValue xs = tag_rest (GapState OpenGap False False) (dropWhile hx_unq xs)"
  by (rule tag_run; simp add: tag_classes)+

fun dispatch_gap :: "gap_kind \<Rightarrow> bool \<Rightarrow> source \<Rightarrow> source option" where
  "dispatch_gap k sep [] = None"
| "dispatch_gap k sep (c # r) = on_edge (nonblank_edge k sep c) r"

lemma gap_after_lf:
  "tag_rest (GapState k True True) xs = dispatch_gap k True (dropWhile horizontal xs)"
  by (induction xs) (auto simp: tag_Cons gap_edge_def)

lemma gap_before_lf:
  "tag_rest (GapState k False sep) xs =
   dispatch_gap k (sep \<or> length (hx_ows xs) < length xs) (hx_ows xs)"
proof (induction xs arbitrary: sep)
  case Nil then show ?case by (simp add: hx_ows_def)
next
  case (Cons c cs)
  show ?case
  proof (cases "horizontal c")
    case True
    then have ws: "hx_ows (c # cs) = hx_ows cs" by (simp add: hx_ows_def)
    have len: "length (hx_ows cs) < length (c # cs)" using hx_ows_length[of cs] by simp
    show ?thesis by (subst tag_Cons) (simp add: gap_edge_def True ws Cons.IH less_Suc_eq_le hx_ows_length)
  next
    case False
    then show ?thesis by (cases "c = hx_lf")
      (simp_all add: tag_Cons gap_edge_def tag_chars hx_ows_def gap_after_lf less_Suc_eq_le length_dropWhile_le)
  qed
qed

lemma tag_gap:
  "tag_rest (GapState k False False) xs =
    dispatch_gap k (length (hx_ows xs) < length xs) (hx_ows xs)"
  by (simp only: gap_before_lf simp_thms)

lemma tag_tail:
  "on_edge (tag_end_edge c) xs = hx_tail (c # xs)"
  by (cases xs; auto simp: tag_end_edge_def hx_tail_def tag_chars tag_Cons)

lemma tag_close_agrees: "tag_rest (TagStart True) xs = hx_close xs"
  by (auto simp: hx_close_def tag_Cons tag_chars tag_derives tag_gap split: list.splits if_splits)

subsection \<open>Attribute bodies\<close>

abbreviation again :: "source \<Rightarrow> source option" where
  "again \<equiv> tag_rest (GapState OpenGap False False)"

lemma tag_quoted:
  "tag_rest (QuotedValue dq) xs =
    (case dropWhile (\<lambda>c. c \<noteq> (if dq then hx_dq else hx_sq)) xs of [] \<Rightarrow> None | _ # r \<Rightarrow> again r)"
  by (induction xs) (auto simp: tag_Cons tag_chars)

lemma tag_quote_distinct: "hx_sq \<noteq> hx_dq" by (simp add: hx_sq_def hx_dq_def)

lemma tag_value:
  "dispatch_gap ValueGap sep xs = (case hx_value xs of None \<Rightarrow> None | Some z \<Rightarrow> again z)"
proof (cases xs)
  case Nil then show ?thesis by (simp add: hx_value_def)
next
  case (Cons c cs)
  show ?thesis
  proof (cases "c = hx_sq \<or> c = hx_dq")
    case True
    have q: "(if c = hx_dq then hx_dq else hx_sq) = c" using True by auto
    have either: "c = hx_dq \<or> c = hx_sq" using True by auto
    show ?thesis unfolding Cons
      by (simp only: dispatch_gap.simps nonblank_edge.simps value_edge_def tag_chars either True
          if_True hx_value_def list.case on_edge.simps tag_quoted q;
          cases "dropWhile (\<lambda>d. d \<noteq> c) cs"; simp only: list.case option.case)
  next
    case False
    then show ?thesis using Cons
      by (cases "hx_unq c")
         (auto simp: hx_value_def value_edge_def tag_chars tag_classes tag_derives less_Suc_eq_le length_dropWhile_le)
  qed
qed

lemma tag_attr_val:
  "tag_rest (GapState AttrGap False False) xs =
    (case hx_attr_val xs of HxNext r \<Rightarrow> again r | _ \<Rightarrow> None)"
proof (cases "hx_ows xs")
  case Nil then show ?thesis by (simp add: hx_attr_val_def tag_gap)
next
  case (Cons c r)
  show ?thesis
  proof (cases "c = hx_eq")
    case True
    have val: "tag_rest (GapState ValueGap False False) r = (case hx_value (hx_ows r) of
      None \<Rightarrow> None | Some z \<Rightarrow> again z)" by (subst tag_gap) (rule tag_value)
    show ?thesis by (subst tag_gap) (simp add: True Cons val hx_attr_val_def tag_chars split: option.splits)
  next
    case False
    show ?thesis using False Cons by (simp add: hx_attr_val_def tag_gap tag_chars)
  qed
qed

definition tag_continue :: "source \<Rightarrow> source option" where
  "tag_continue xs = (case hx_attrs xs of None \<Rightarrow> None | Some r \<Rightarrow> hx_tail (hx_ows r))"

lemma tag_continue_step:
  "tag_continue xs = (case hx_attr_step xs of HxStop \<Rightarrow> hx_tail (hx_ows xs)
    | HxFail \<Rightarrow> None | HxNext z \<Rightarrow> tag_continue z)"
  unfolding tag_continue_def by (cases "hx_attr_step xs") (simp_all add: hx_attrs.simps[of xs])

lemma tag_again_step:
  "again xs = (case hx_attr_step xs of HxStop \<Rightarrow> hx_tail (hx_ows xs)
    | HxFail \<Rightarrow> None | HxNext z \<Rightarrow> again z)"
proof (cases "hx_ows xs")
  case Nil then show ?thesis by (simp add: tag_gap hx_attr_step_def hx_tail_def)
next
  case (Cons c r)
  let ?z = "dropWhile hx_attrch r"
  show ?thesis
  proof (cases "length (c # r) < length xs \<and> hx_attr0 c")
    case False
    then show ?thesis by (simp only: tag_gap Cons dispatch_gap.simps nonblank_edge.simps field_edge_def
        tag_classes if_False tag_tail hx_attr_step_def list.case hx_step.case)
  next
    case True
    have step: "again xs = tag_rest MoreAttr r" by (simp only: tag_gap Cons dispatch_gap.simps
        nonblank_edge.simps field_edge_def tag_classes True simp_thms if_True on_edge.simps)
    have ne: "hx_attr_val ?z \<noteq> HxStop" by (simp add: hx_attr_val_def split: list.splits option.splits)
    show ?thesis by (simp only: step tag_derives tag_attr_val hx_attr_step_def Cons list.case True if_True;
        cases "hx_attr_val ?z"; use ne in simp)
  qed
qed

lemma tag_again: "again xs = tag_continue xs"
proof (induction xs rule: length_induct)
  case (1 xs)
  show ?case
  proof (cases "hx_attr_step xs")
    case (HxNext z)
    have ih: "again z = tag_continue z" by (rule 1[rule_format, OF hx_attr_step_length[OF HxNext]])
    show ?thesis by (simp only: tag_again_step[of xs] tag_continue_step[of xs] HxNext hx_step.case ih)
  qed (simp_all only: tag_again_step[of xs] tag_continue_step[of xs] hx_step.case)
qed

lemma tag_open_agrees: "tag_rest (TagStart False) xs = hx_open xs"
  by (auto simp: hx_open_def tag_Cons tag_chars tag_derives tag_again tag_continue_def split: list.splits if_splits)

theorem tag_scan_derives:
  assumes dis: "distinct [i,j,u]" and inv: "\<And>q. get (put q) = q" and pos: "0 < n"
    and reg: "s u = []" "s j = []" and cap: "length xs \<le> n"
    and raw: "s i = map enc xs" and dec: "\<And>c. dec (enc c) = c"
  shows "derives n (tag_scan i j u put get dec close) s []
    (case (if close then hx_close xs else hx_open xs) of None \<Rightarrow> s
      | Some z \<Rightarrow> s(i := map enc z, j := rev (map enc (take (length xs - length z) xs))))"
proof -
  have eq: "tag_rest (TagStart close) xs = (if close then hx_close xs else hx_open xs)"
    by (cases close) (simp_all add: tag_close_agrees tag_open_agrees)
  show ?thesis unfolding tag_scan_def
    using automaton_encoded[where s=s and step=tag_edge and q="TagStart close" and enc=enc and dec=dec
        and put=put and get=get, OF dis inv pos reg cap raw dec]
    by (subst (asm) recognized_slice) (simp only: eq; cases "if close then hx_close xs else hx_open xs"; simp)
qed

end
