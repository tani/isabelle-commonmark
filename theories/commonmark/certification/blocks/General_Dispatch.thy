theory General_Dispatch
  imports Dispatch_Cases
begin

section \<open>An ordinary opening, a blank, or a lazy line\<close>

lemma bk_new_empty:
  assumes free: "bk_free s"
  shows "bk_new (bk_split s c j) [] BTNone z = bk_split s c j"
    "bk_new (bk_split s c j) [] BTText z = (bk_split s c j)(BkLine:=bk_ink (bc_rest z))"
  by (rule ext; simp add: bk_split_def bk_new_def bk_cfg_def bk_leaf_def bk_base_def bk_free_rows[OF free])+

lemma bk_new_guard:
  "(peek (bk_new s (rev os) t z) BkOpens \<noteq> None \<or>
    (leaf_view t \<noteq> EmptyLine \<and> (leaf_view t = PlainLine \<longrightarrow> \<not> ip))) =
    (os \<noteq> [] \<or> (t\<noteq>BTNone \<and> (t=BTText \<longrightarrow> \<not> ip)))"
proof -
  have e: "(peek (bk_new s (rev os) t z) BkOpens \<noteq> None) = (os\<noteq>[])"
    unfolding peek_def bk_new_def by (auto split: list.splits)
  show ?thesis by (subst e, cases t; simp)
qed

context bk_machine
begin

lemma bk_choose_derives:
  assumes ready: "bk_ready n s (BCfg fs lf rf) j (snd l)"
    and no: "bc_underlined lf (j=length fs) l = None"
    and chain: "bc_chain [] (bc_is_para lf \<and> j=length fs) (bc_is_para lf) l = (os,t,z)"
  shows "derives n (bk_choose (bc_is_para lf) (leaf_view t))
    (bk_new (bk_split s (BCfg fs lf rf) j) (rev os) t z) []
    (bk_cfg s (bc_general (BCfg fs lf rf) j l))"
proof -
  let ?c = "BCfg fs lf rf"
  let ?start = "os \<noteq> [] \<or> (t\<noteq>BTNone \<and> (t=BTText \<longrightarrow> \<not> bc_is_para lf))"
  have eq: "bc_general ?c j l = (if ?start then bc_start ?c j (rev os) t z
     else if bc_blank (snd l) then bc_flag (bc_top_gap (bc_close_to j ?c)) (bc_close_to j ?c)
     else bc_flag False (BCfg fs (case lf of BLPara ls \<Rightarrow> BLPara (bc_rest l # ls) | _ \<Rightarrow> lf) rf))"
    by (simp only: bc_general_def bc_cfg.case Let_def no option.case chain prod.case)
  note a = bk_readyD[OF ready]
  show ?thesis unfolding bk_choose_def eq
    apply (rule derives.inspect, subst bk_new_guard)
    apply (cases ?start)
     apply (simp only: if_True bk_start_derives[OF ready chain])
  proof -
    assume miss: "\<not> ?start"
    have nil: "os=[]" and alt: "t=BTNone \<or> t=BTText" using miss by auto
    note fallback = bk_fallback[OF chain[unfolded nil] alt]
    show "derives n (if ?start then bk_start (leaf_view t) else if leaf_view t = EmptyLine then bk_blank else bk_lazy)
      (bk_new (bk_split s ?c j) (rev os) t z) [] (bk_cfg s (if ?start then bc_start ?c j (rev os) t z
      else if bc_blank (snd l) then bc_flag (bc_top_gap (bc_close_to j ?c)) (bc_close_to j ?c)
      else bc_flag False (BCfg fs (case lf of BLPara ls \<Rightarrow> BLPara (bc_rest l # ls) | _ \<Rightarrow> lf) rf)))"
    proof (cases "t=BTNone")
      case True
      have b: "bc_blank (snd l)" using fallback True by simp
      show ?thesis by (simp only: if_not_P[OF miss], simp add: b nil True bk_new_empty[OF a(1)] bk_blank_derives[OF ready] del: bc_close_to.simps)
    next
      case False
      have plain: "t=BTText" and b: "\<not> bc_blank (snd l)" using alt fallback False by auto
      obtain ls where lf: "lf=BLPara ls" using plain miss by (cases lf; simp add: bc_is_para_def)
      have r: "bk_ready n s (BCfg fs (BLPara ls) rf) j (snd l)" using ready by (simp only: lf)
      show ?thesis by (simp only: if_not_P[OF miss], simp add: b nil plain bk_new_empty[OF a(1)] lf fallback(1) bk_lazy_derives[OF r])
    qed
  qed
qed

lemma bk_chain_derives:
  assumes ready: "bk_ready n s (BCfg fs lf rf) j xs"
    and no: "bc_underlined lf (j=length fs) (col,xs) = None"
  shows "derives n (bk_chain (bk_col col xs) (j=length fs) (bc_is_para lf))
      ((bk_split s (BCfg fs lf rf) j)(BkLine:=bk_ink xs)) [] (bk_cfg s (bc_general (BCfg fs lf rf) j (col,xs)))"
proof -
  note a = bk_readyD[OF ready]
  obtain os t z where e: "bc_chain [] (bc_is_para lf \<and> j=length fs) (bc_is_para lf) (col,xs) = (os,t,z)"
    by (cases "bc_chain [] (bc_is_para lf \<and> j=length fs) (bc_is_para lf) (col,xs)") auto
  have r: "bk_ready n s (BCfg fs lf rf) j (snd (col,xs))" by (simp add: ready)
  show ?thesis unfolding bk_chain_def by (rule bk_opening_derives[where k="bk_choose (bc_is_para lf)", OF a(1,10,12) e bk_choose_derives[OF r no e]])
qed

lemma bk_general_derives:
  assumes ready: "bk_ready n s (BCfg fs lf rf) j xs"
  shows "derives n (bk_general (bk_col col xs) (j=length fs) (bc_is_para lf))
      ((bk_split s (BCfg fs lf rf) j)(BkLine:=bk_ink xs)) [] (bk_cfg s (bc_general (BCfg fs lf rf) j (col,xs)))"
proof -
  let ?k = "\<lambda>x. case x of Some h \<Rightarrow> bk_heading_line h | None \<Rightarrow> bk_chain (bk_col col xs) (j=length fs) (bc_is_para lf)"
  have eq: "bk_general (bk_col col xs) (j=length fs) (bc_is_para lf) =
    (if j=length fs \<and> bc_is_para lf then bk_setext (bk_col col xs) else answer None) ?k"
    by (simp add: bk_general_def answer_def)
  show ?thesis unfolding eq
    apply (rule observes_derives[OF bk_underline_exact[OF ready]])
    apply (cases "bc_underlined lf (j=length fs) (col,xs)")
     apply (simp only: option.map option.case; rule bk_chain_derives[OF ready]; assumption)
    apply (rename_tac v, case_tac v)
    apply (simp only: option.map option.case fst_conv; rule bk_heading_line_derives[OF ready]; simp)
    done
qed

end

end
