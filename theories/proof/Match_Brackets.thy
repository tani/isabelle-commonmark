theory Match_Brackets
  imports Match_Extent Match_Reference CommonMark_Convert.Convert_Inline
begin

section \<open>Nested bracket control and link activation\<close>

text \<open>The flag of a derivation acts on every pending opener. A link
  deactivates links all the way out through any enclosing images, but it
  never deactivates images. Repeated deactivation is idempotent.\<close>

definition deactivate :: "bool \<Rightarrow> cvi_bracket list \<Rightarrow> cvi_bracket list" where
  "deactivate lk st = (if lk then map cvi_deact st else st)"

lemma deactivate_empty [simp]: "deactivate lk st = [] \<longleftrightarrow> st = []"
  by (simp add: deactivate_def)

lemma deactivate_nil [simp]: "deactivate lk [] = []"
  by (simp add: deactivate_def)

lemma deactivate_false [simp]: "deactivate False st = st"
  by (simp add: deactivate_def)

lemma deactivate_Cons [simp]:
  "deactivate lk (Bracket img True src acc # st) =
    Bracket img (img \<or> \<not> lk) src acc # deactivate lk st"
  by (cases lk) (simp_all add: deactivate_def cvi_deact_def)

lemma deactivate_comp [simp]:
  "deactivate lk2 (deactivate lk1 st) = deactivate (lk1 \<or> lk2) st"
proof -
  have idem: "cvi_deact (cvi_deact b) = cvi_deact b" for b by (cases b) (simp add: cvi_deact_def)
  show ?thesis by (induction st) (simp_all add: deactivate_def idem split: if_splits)
qed

lemma cvi_open_link:
  "cvi_run defs q (inl_lbr # s) acc st =
    cvi_run defs (Some inl_lbr) s [] (Bracket False True s acc # st)"
  by (subst cvi_run.simps) (simp only: cvi_step_def inl_lbr_def cvi_lbr_def
         list.case prod.case if_True refl)

lemma cvi_open_image:
  "cvi_run defs q (inl_bang # inl_lbr # s) acc st =
    cvi_run defs (Some inl_lbr) s [] (Bracket True True s acc # st)"
  by (subst cvi_run.simps) (simp add: cvi_step_def cvi_head_def inl_bang_def cvi_bang_def
        inl_lbr_def cvi_lbr_def point_inject[symmetric] point_scalar_of scalar_valid_def del: cvi_run.simps)

lemma cvi_open_eof:
  "cvi_run defs q [] grp (Bracket img act s acc # st) =
   cvi_run defs q' [] (grp @ rev (cvi_opener img) @ acc) st"
  by (simp add: cvi_unwind_def)

lemma cvi_closer:
  assumes "cvi_close defs after b acc st = (q',r,acc',st')"
  shows "cvi_run defs q (inl_rbr # after) acc (b # st) = cvi_run defs q' r acc' st'"
  using assms by (subst cvi_run.simps)
    (simp add: cvi_step_def inl_rbr_def cvi_rbr_def cvi_bang_def cvi_lbr_def
        point_inject[symmetric] point_scalar_of scalar_valid_def del: cvi_run.simps)

lemma cvi_take_raw [simp]:
  "take (length (raw @ inl_rbr # after) - length after - 1) (raw @ inl_rbr # after) = raw"
  by simp

lemma cvi_link_success:
  assumes tail: "spec_link_tail defs raw after t r"
  shows "cvi_run defs q (inl_rbr # after) (rev ps)
          (Bracket False True (raw @ inl_rbr # after) acc # st) =
         cvi_run defs (Some cvi_rbr) r (Node (Link t (resolve_runs ps)) # acc) (deactivate True st)"
  using read_tail_iff[THEN iffD1, OF tail]
  by (intro cvi_closer) (simp add: cvi_close_def Let_def deactivate_def)

lemma cvi_image_success:
  assumes tail: "spec_link_tail defs raw after t r"
  shows "cvi_run defs q (inl_rbr # after) (rev ps)
          (Bracket True True (raw @ inl_rbr # after) acc # st) =
         cvi_run defs (Some cvi_rbr) r (Node (Image t (resolve_runs ps)) # acc) st"
  using read_tail_iff[THEN iffD1, OF tail]
  by (intro cvi_closer) (simp add: cvi_close_def Let_def)

lemma cvi_pair_fail:
  assumes fail: "(\<not> img \<and> \<not> act) \<or> \<not> (\<exists>t r. spec_link_tail defs raw after t r)"
  shows "cvi_run defs q (inl_rbr # after) grp
          (Bracket img act (raw @ inl_rbr # after) acc # st) =
         cvi_run defs (Some cvi_rbr) after
          (cvi_text [cvi_rbr] # grp @ rev (cvi_opener img) @ acc) st"
proof -
  have "(\<not> img \<and> \<not> act) \<or> read_tail defs raw after = None"
    using fail unfolding read_tail_iff by (cases "read_tail defs raw after") auto
  then show ?thesis by (intro cvi_closer) (auto simp: cvi_close_def Let_def)
qed

text \<open>On a nonbracket step only the reversed group accumulator changes.\<close>

lemma cvi_ordinary:
  assumes lex: "cvi_lex q s = (ps,q',r)" and ne: "s \<noteq> []"
      and link: "\<forall>xs. s \<noteq> inl_lbr # xs" and img: "\<forall>xs. s \<noteq> inl_bang # inl_lbr # xs"
      and close: "st \<noteq> [] \<longrightarrow> hd s \<noteq> inl_rbr"
  shows "cvi_run defs q s acc st = cvi_run defs q' r (rev ps @ acc) st"
proof -
  obtain c xs where eq: "s = c # xs" using ne by (cases s) auto
  have a: "c \<noteq> cvi_lbr" and b: "\<not> (c = cvi_bang \<and> cvi_head xs = Some cvi_lbr)"
    and d: "\<not> (c = cvi_rbr \<and> st \<noteq> [])"
    using link img close by (cases xs; auto simp: eq cvi_head_def inl_lbr_def cvi_lbr_def
        inl_bang_def cvi_bang_def cvi_rbr_def inl_rbr_def)+
  show ?thesis unfolding eq by (subst cvi_run.simps)
    (simp only: cvi_step_def list.case if_not_P[OF a] if_not_P[OF b] if_not_P[OF d]
       lex[unfolded eq] prod.case)
qed

end
