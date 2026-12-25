theory Definition_Cut_Title_Correct
  imports CommonMark_Grammar.Definition_Cut_Title Title_Closer_Correct
begin

definition cc_at :: "source \<Rightarrow> source \<Rightarrow> source \<Rightarrow> source \<Rightarrow> source \<Rightarrow> source \<Rightarrow> source \<Rightarrow> cut_store" where
  "cc_at x y g b f d flag = (\<lambda>_. [])(CutSrc := x, CutSaved := y, CutA := g,
       CutB := b, CutC := f, CutD := d, CutFlag := flag)"

lemma cc_rows [simp]:
  "cc_at x y g b f d z CutSrc = x" "cc_at x y g b f d z CutSaved = y"
  "cc_at x y g b f d z CutA = g" "cc_at x y g b f d z CutB = b"
  "cc_at x y g b f d z CutC = f" "cc_at x y g b f d z CutD = d"
  "cc_at x y g b f d z CutFlag = z" "cc_at x y g b f d z CutE = []"
  "cc_at x y g b f d z CutF = []" "cc_at x y g b f d z CutG = []"
  by (simp_all add: cc_at_def)

lemma cc_updates:
  "(cc_at x y g b f d z)(CutSrc := v) = cc_at v y g b f d z"
  "(cc_at x y g b f d z)(CutSaved := v) = cc_at x v g b f d z"
  "(cc_at x y g b f d z)(CutA := v) = cc_at x y v b f d z"
  "(cc_at x y g b f d z)(CutB := v) = cc_at x y g v f d z"
  "(cc_at x y g b f d z)(CutC := v) = cc_at x y g b v d z"
  "(cc_at x y g b f d z)(CutD := v) = cc_at x y g b f v z"
  "(cc_at x y g b f d z)(CutFlag := v) = cc_at x y g b f d v"
  by (rule ext; case_tac xa; simp)+

lemma cc_cut: "cc_at x y [] [] [] [] (if f then [scalar_of 1] else []) = cut_at x y f"
  by (rule ext; case_tac xa; simp add: cut_at_def)

lemma cc_eol:
  assumes pos: "0<n" and cap: "length x + length y \<le> n"
  shows "cuts n cut_eol x y (rd_eol x)"
proof -
  let ?s = "cc_at x y [] [] [] [] []"
  have init: "?s = cut_at x y False" using cc_cut[of x y False] by simp
  have obs: "observes n (eol_probe CutSrc CutD id) ?s (rd_eol x \<noteq> None)"
    by (rule eol_probe_rd[where enc=id]) (use cap in simp_all)
  show ?thesis
  proof (cases "rd_eol x")
    case None
    have rr: "derives n cut_eol ?s [] ?s"
      unfolding cut_eol_def by (rule observes_derives[OF obs]) (simp add: None derives.skip)
    show ?thesis using cuts_none[of x "[]" x n cut_eol y] rr None init by simp
  next
    case (Some r)
    have mv: "derives n (eol_move CutSrc CutSaved id) ?s []
        (cc_at r (rev (ws_eol_pre x) @ y) [] [] [] [] [])"
      using eol_move_rd[where s="?s" and i=CutSrc and j=CutSaved and dec=id and enc=id and n=n, OF _ _ _ _ Some] cap
      by (simp add: cc_updates)
    have put: "derives n (Store CutFlag (scalar_of 1))
        (cc_at r (rev (ws_eol_pre x) @ y) [] [] [] [] []) []
        (cut_at r (rev (ws_eol_pre x) @ y) True)"
      using cut_flag_put[OF pos, of r "rev (ws_eol_pre x) @ y"] cc_cut[of r "rev (ws_eol_pre x) @ y" False] by simp
    have rr: "derives n cut_eol ?s [] (cut_at r (rev (ws_eol_pre x) @ y) True)"
      unfolding cut_eol_def by (rule observes_derives[OF obs]) (use derives_seq0[OF mv put] Some in simp)
    show ?thesis using cuts_some[of x "ws_eol_pre x" r n cut_eol y] rd_eol_split[OF Some] rr Some init by simp
  qed
qed


definition cc_wrap :: "source \<Rightarrow> source \<Rightarrow> qd_store \<Rightarrow> cut_store" where
  "cc_wrap y g s = cc_at (s QdSrc) y g (s QdBody) (s QdFlag) (s QdSpare) []"

lemma cut_title_inj: "inj cut_title_lane"
  by (rule injI; case_tac x; case_tac y; simp)

lemma cc_relocate:
  "derives n p s [] t \<Longrightarrow> derives n (cut_title_code p) (cc_wrap y g s) [] (cc_wrap y g t)"
  apply (rule relocate_shared[where f=cut_title_lane and enc=id and dec=id and s=s and t=t])
  subgoal by (rule cut_title_inj)
  subgoal by simp
  subgoal by assumption
  subgoal for i by (cases i; simp add: cc_wrap_def)
  subgoal for i by (cases i; simp add: cc_wrap_def)
  subgoal for j
  proof -
    assume h: "\<And>i. j \<noteq> cut_title_lane i"
    have "j \<noteq> CutSrc" "j \<noteq> CutB" "j \<noteq> CutC" "j \<noteq> CutD"
      using h[of QdSrc] h[of QdBody] h[of QdFlag] h[of QdSpare] by simp_all
    then show "cc_wrap y g t j = cc_wrap y g s j" by (cases j; simp add: cc_wrap_def)
  qed
  done

lemma cc_title_success:
  assumes "0<n" "length x \<le> n" "rd_title x = Some (t,r)"
  shows "derives n (cut_title_code qd_title_phrase) (cc_at x y g [] [] [] []) []
    (cc_at r y g (rev t) [scalar_of 1] [] [])"
  using cc_relocate[OF qd_title_input_success[OF assms], where y=y and g=g]
  by (simp add: cc_wrap_def qd_input_def qd_blank_def)

lemma cc_title_failure:
  assumes "0<n" "length x \<le> n" "rd_title x = None"
  shows "derives n (cut_title_code qd_title_phrase) (cc_at x y g [] [] [] []) []
    (cc_at x y g [] [] [] [])"
  using cc_relocate[OF qd_title_input_failure[OF assms], where y=y and g=g]
  by (simp add: cc_wrap_def qd_input_def qd_blank_def)

lemma cc_title_restore:
  assumes cap: "length (u#xs) \<le> n" and title: "rd_title (u#xs) = Some (t,r)"
  shows "derives n (cut_title_code (qd_clean_undo u)) (cc_at r y g (rev t) [] [] []) []
      (cc_at (u#xs) y g [] [] [] [])"
proof -
  let ?s = "qd_blank(QdSrc := r, QdBody := rev t)"
  have b: "length (?s QdSrc) + length (?s QdSpare) + length (?s QdBody) + 1 < n"
    using cap by (simp add: cl_title_split[OF title] qd_blank_def add.commute)
  show ?thesis using cc_relocate[OF qd_clean_undo_derives[OF b, where u=u], where y=y and g=g]
    by (simp add: cl_title_split[OF title] cc_wrap_def qd_blank_def)
qed


lemma cc_gap:
  assumes "length x \<le> n"
  shows "derives n (shift_gap CutSrc CutA id) (cut_at x y False) []
    (cc_at (rd_gap_a x) y (rev (ws_gap_pre x)) [] [] [] [])"
proof -
  let ?s = "cc_at x y [] [] [] [] []"
  have r: "derives n (shift_gap CutSrc CutA id) ?s []
    (cc_at (rd_gap_a x) y (rev (ws_gap_pre x)) [] [] [] [])"
    using shift_gap_rd[where s="?s" and i=CutSrc and j=CutA and n=n and dec=id and enc=id and xs=x] assms
    by (simp add: cc_updates)
  show ?thesis using r cc_cut[of x y False] by simp
qed

lemma cc_retry:
  assumes pos: "0<n" and cap: "length x + length y \<le> n"
  shows "\<exists>u r. x=u@r \<and> (rd_eol x=None \<or> rd_eol x=Some r) \<and>
    derives n cut_retry (cc_at (rd_gap_a x) y (rev (ws_gap_pre x)) [] [] [] []) []
      (cut_at r (rev u @ y) (rd_eol x \<noteq> None))"
proof -
  let ?s = "cc_at (rd_gap_a x) y (rev (ws_gap_pre x)) [] [] [] []"
  have undo: "derives n (drain CutA CutSrc) ?s [] (cut_at x y False)"
    using drain_derives[where s="?s" and src=CutA and dst=CutSrc and n=n] cap cc_cut[of x y False]
    by (simp add: cc_updates rd_gap_a_total rd_gap_a_split)
  obtain u r where a: "x=u@r" "rd_eol x=None \<or> rd_eol x=Some r"
    and b: "derives n cut_eol (cut_at x y False) [] (cut_at r (rev u @ y) (rd_eol x \<noteq> None))"
    using cc_eol[OF pos cap] unfolding cuts_def by blast
  show ?thesis using derives_seq0[OF undo b] a unfolding cut_retry_def by blast
qed


lemma cc_record:
  assumes cap: "length r + length t + length g + length y + 2 \<le> n"
  shows "derives n (Discard CutC ;; drain CutA CutD ;; drain CutD CutSaved ;;
      Store CutSaved u ;; drain CutB CutD ;; drain CutD CutSaved ;;
      Store CutSaved c)
    (cc_at r y (rev g) (rev t) [scalar_of 1] [] []) []
    (cc_at r (c # rev t @ u # rev g @ y) [] [] [] [] [])"
proof -
  let ?a = "cc_at r y (rev g) (rev t) [scalar_of 1] [] []"
  let ?b = "cc_at r y (rev g) (rev t) [] [] []"
  let ?c = "cc_at r y [] (rev t) [] g []"
  let ?d = "cc_at r (rev g @ y) [] (rev t) [] [] []"
  let ?e = "cc_at r (u # rev g @ y) [] (rev t) [] [] []"
  let ?f = "cc_at r (u # rev g @ y) [] [] [] t []"
  let ?h = "cc_at r (rev t @ u # rev g @ y) [] [] [] [] []"
  have a: "derives n (Discard CutC) ?a [] ?b"
    using scalar_toss[where s="?a" and i=CutC and a="scalar_of 1" and xs="[]" and n=n] by (simp add: cc_updates)
  have b: "derives n (drain CutA CutD) ?b [] ?c"
    using drain_derives[where s="?b" and src=CutA and dst=CutD and n=n] cap by (simp add: cc_updates)
  have c: "derives n (drain CutD CutSaved) ?c [] ?d"
    using drain_derives[where s="?c" and src=CutD and dst=CutSaved and n=n] cap by (simp add: cc_updates; linarith)
  have d: "derives n (Store CutSaved u) ?d [] ?e"
    using scalar_put[where s="?d" and i=CutSaved and a=u and n=n] cap by (simp add: cc_updates; linarith)
  have e: "derives n (drain CutB CutD) ?e [] ?f"
    using drain_derives[where s="?e" and src=CutB and dst=CutD and n=n] cap by (simp add: cc_updates; linarith)
  have f: "derives n (drain CutD CutSaved) ?f [] ?h"
    using drain_derives[where s="?f" and src=CutD and dst=CutSaved and n=n] cap by (simp add: cc_updates; linarith)
  have h: "derives n (Store CutSaved c) ?h [] (cc_at r (c # rev t @ u # rev g @ y) [] [] [] [] [])"
    using scalar_put[where s="?h" and i=CutSaved and a=c and n=n] cap by (simp add: cc_updates; linarith)
  show ?thesis by (rule derives_seq0[OF a derives_seq0[OF b derives_seq0[OF c derives_seq0[OF d derives_seq0[OF e derives_seq0[OF f h]]]]]])
qed


lemma cc_accept:
  assumes pos: "0<n" and cap: "length x + length y \<le> n" and sep: "rd_sep x"
    and gap: "rd_gap_a x = u#xs" and title: "rd_title (u#xs) = Some (t,r)"
  shows "\<exists>v z. x=v@z \<and> (map_option snd (cl_spec True x)=None \<or> map_option snd (cl_spec True x)=Some z) \<and>
    derives n (cut_accept_title u) (cc_at r y (rev (ws_gap_pre x)) (rev t) [scalar_of 1] [] []) []
      (cut_at z (rev v @ y) (map_option snd (cl_spec True x) \<noteq> None))"
proof -
  let ?g = "ws_gap_pre x"
  let ?s = "cc_at r y (rev ?g) (rev t) [scalar_of 1] [] []"
  have split: "x = ?g @ u # t @ scalar_of (qd_title_close u) # r"
    using rd_gap_a_split[of x] gap cl_title_split[OF title] by simp
  have budget: "length r + length t + length ?g + length y + 2 \<le> n"
    using cap arg_cong[OF split, of length] by (simp only: length_append length_Cons; linarith)
  have len: "length (u#xs) \<le> n" using cap rd_gap_a_length[of x] gap by simp
  have obs: "observes n (eol_probe CutSrc CutD id) ?s (rd_eol r \<noteq> None)"
    by (rule eol_probe_rd[where enc=id]) (use budget in simp_all)
  show ?thesis
  proof (cases "rd_eol r")
    case None
    obtain v z where a: "x=v@z" "rd_eol x=None \<or> rd_eol x=Some z"
      and b: "derives n cut_retry (cc_at (rd_gap_a x) y (rev ?g) [] [] [] []) []
        (cut_at z (rev v @ y) (rd_eol x \<noteq> None))"
      using cc_retry[OF pos cap] by blast
    have pop: "derives n (Discard CutC) ?s [] (cc_at r y (rev ?g) (rev t) [] [] [])"
      using scalar_toss[where s="?s" and i=CutC and a="scalar_of 1" and xs="[]" and n=n] by (simp add: cc_updates)
    have rr: "derives n (cut_accept_title u) ?s [] (cut_at z (rev v @ y) (rd_eol x \<noteq> None))"
      unfolding cut_accept_title_def
      apply (rule observes_derives[OF obs])
      using derives_seq0[OF pop derives_seq0[OF cc_title_restore[OF len title, where y=y and g="rev ?g"] b[unfolded gap]]]
      by (simp add: None)
    have spec: "map_option snd (cl_spec True x) = rd_eol x"
      by (cases "rd_eol x"; simp add: cl_spec_def cl_no_title_def cl_term_def sep gap title None)
    show ?thesis by (rule exI[of _ v], rule exI[of _ z], rule conjI[OF a(1)], simp only: spec, rule conjI[OF a(2) rr])
  next
    case (Some z)
    let ?c = "scalar_of (qd_title_close u)"
    let ?saved = "?c # rev t @ u # rev ?g @ y"
    let ?q = "cc_at r ?saved [] [] [] [] []"
    have eolcap: "length r + length ?saved \<le> n" using budget by simp
    have mv: "derives n (eol_move CutSrc CutSaved id) ?q []
      (cc_at z (rev (ws_eol_pre r) @ ?saved) [] [] [] [] [])"
      using eol_move_rd[where s="?q" and i=CutSrc and j=CutSaved and dec=id and enc=id and n=n, OF _ _ _ _ Some] eolcap
      by (simp add: cc_updates)
    have put: "derives n (Store CutFlag (scalar_of 1))
      (cc_at z (rev (ws_eol_pre r) @ ?saved) [] [] [] [] []) []
      (cut_at z (rev (ws_eol_pre r) @ ?saved) True)"
      using cut_flag_put[OF pos, of z "rev (ws_eol_pre r) @ ?saved"] cc_cut[of z "rev (ws_eol_pre r) @ ?saved" False] by simp
    have rr: "derives n (cut_accept_title u) ?s [] (cut_at z (rev (ws_eol_pre r) @ ?saved) True)"
      unfolding cut_accept_title_def
      apply (rule observes_derives[OF obs])
      using derives_seq0[OF cc_record[OF budget, where u=u and c="?c"] derives_seq0[OF mv put]] Some by simp
    have eq: "x = (?g @ u # t @ [?c] @ ws_eol_pre r) @ z"
      using split rd_eol_split[OF Some] by simp
    show ?thesis using rr eq
      by (intro exI[of _ "?g @ u # t @ [?c] @ ws_eol_pre r"] exI[of _ z])
        (simp add: cl_spec_def sep gap title cl_term_def Some)
  qed
qed


lemma cc_after:
  assumes pos: "0<n" and cap: "length x + length y \<le> n" and sep: "rd_sep x"
  shows "\<exists>v z. x=v@z \<and> (map_option snd (cl_spec True x)=None \<or> map_option snd (cl_spec True x)=Some z) \<and>
    derives n cut_after_gap (cc_at (rd_gap_a x) y (rev (ws_gap_pre x)) [] [] [] []) []
      (cut_at z (rev v @ y) (map_option snd (cl_spec True x) \<noteq> None))"
proof -
  let ?g = "rev (ws_gap_pre x)"
  let ?s = "cc_at (rd_gap_a x) y ?g [] [] [] []"
  obtain v z where a: "x=v@z" "rd_eol x=None \<or> rd_eol x=Some z"
    and b: "derives n cut_retry ?s [] (cut_at z (rev v @ y) (rd_eol x \<noteq> None))"
    using cc_retry[OF pos cap] by blast
  show ?thesis
  proof (cases "rd_gap_a x")
    case Nil
    have spec: "map_option snd (cl_spec True x) = rd_eol x"
      by (cases "rd_eol x"; simp add: cl_spec_def cl_no_title_def cl_term_def sep Nil rd_title_def)
    have rr: "derives n cut_after_gap ?s [] (cut_at z (rev v @ y) (rd_eol x \<noteq> None))"
      unfolding cut_after_gap_def by (rule derives.inspect) (use b in \<open>simp add: peek_def Nil\<close>)
    show ?thesis by (rule exI[of _ v], rule exI[of _ z], rule conjI[OF a(1)], simp only: spec, rule conjI[OF a(2) rr])
  next
    case (Cons u xs)
    have len: "length (u#xs) \<le> n" using cap rd_gap_a_length[of x] Cons by simp
    show ?thesis
    proof (cases "rd_title (u#xs)")
      case None
      have spec: "map_option snd (cl_spec True x) = rd_eol x"
        by (cases "rd_eol x"; simp add: cl_spec_def cl_no_title_def cl_term_def sep Cons None)
      have rr: "derives n cut_after_gap ?s [] (cut_at z (rev v @ y) (rd_eol x \<noteq> None))"
        unfolding cut_after_gap_def
        apply (rule derives.inspect)
        apply (simp only: peek_def cc_rows Cons list.case option.case)
        apply (rule derives_seq0[OF cc_title_failure[OF pos len None]], rule derives.inspect)
        using b by (simp add: peek_def Cons)
      show ?thesis by (rule exI[of _ v], rule exI[of _ z], rule conjI[OF a(1)], simp only: spec, rule conjI[OF a(2) rr])
    next
      case (Some p)
      obtain t r where title: "rd_title (u#xs)=Some (t,r)" using Some by (cases p) simp
      obtain v z where a: "x=v@z" "map_option snd (cl_spec True x)=None \<or> map_option snd (cl_spec True x)=Some z"
        and b: "derives n (cut_accept_title u) (cc_at r y ?g (rev t) [scalar_of 1] [] []) []
          (cut_at z (rev v @ y) (map_option snd (cl_spec True x) \<noteq> None))"
        using cc_accept[OF pos cap sep Cons title] by blast
      have rr: "derives n cut_after_gap ?s []
        (cut_at z (rev v @ y) (map_option snd (cl_spec True x) \<noteq> None))"
        unfolding cut_after_gap_def
        apply (rule derives.inspect)
        apply (simp only: peek_def cc_rows Cons list.case option.case)
        apply (rule derives_seq0[OF cc_title_success[OF pos len title]], rule derives.inspect)
        using b by (simp add: peek_def)
      show ?thesis using a rr by blast
    qed
  qed
qed


theorem cut_closer_derives:
  assumes pos: "0<n" and cap: "length xs + length ys \<le> n"
  shows "cuts n cut_closer xs ys (map_option snd (cl_spec True xs))"
proof -
  have sep: "(case peek (cut_at xs ys False) CutSrc of None \<Rightarrow> False | Some c \<Rightarrow> horizontal c \<or> point c = 10) = rd_sep xs"
    by (cases xs; simp add: peek_def rd_sep_def)
  show ?thesis
  proof (cases "rd_sep xs")
    case False
    have spec: "map_option snd (cl_spec True xs) = rd_eol xs"
      by (cases "rd_eol xs"; simp add: cl_spec_def cl_no_title_def cl_term_def False)
    obtain u r where a: "xs=u@r" "rd_eol xs=None \<or> rd_eol xs=Some r"
      and b: "derives n cut_eol (cut_at xs ys False) [] (cut_at r (rev u @ ys) (rd_eol xs \<noteq> None))"
      using cc_eol[OF pos cap] unfolding cuts_def by blast
    have rr: "derives n cut_closer (cut_at xs ys False) [] (cut_at r (rev u @ ys) (rd_eol xs \<noteq> None))"
      unfolding cut_closer_def by (rule derives.inspect) (simp only: sep False if_False b)
    show ?thesis unfolding cuts_def spec by (rule exI[of _ u], rule exI[of _ r], rule conjI[OF a(1)], rule conjI[OF a(2) rr])
  next
    case True
    obtain u r where a: "xs=u@r" "map_option snd (cl_spec True xs)=None \<or> map_option snd (cl_spec True xs)=Some r"
      and b: "derives n cut_after_gap (cc_at (rd_gap_a xs) ys (rev (ws_gap_pre xs)) [] [] [] []) []
        (cut_at r (rev u @ ys) (map_option snd (cl_spec True xs) \<noteq> None))"
      using cc_after[OF pos cap True] by blast
    have gap: "derives n (shift_gap CutSrc CutA id) (cut_at xs ys False) []
      (cc_at (rd_gap_a xs) ys (rev (ws_gap_pre xs)) [] [] [] [])"
      by (rule cc_gap) (use cap in simp)
    have rr: "derives n cut_closer (cut_at xs ys False) []
      (cut_at r (rev u @ ys) (map_option snd (cl_spec True xs) \<noteq> None))"
      unfolding cut_closer_def
      apply (rule derives.inspect)
      apply (simp only: sep True if_True)
      by (rule derives_seq0[OF gap b])
    show ?thesis unfolding cuts_def by (rule exI[of _ u], rule exI[of _ r], rule conjI[OF a(1)], rule conjI[OF a(2) rr])
  qed
qed

end