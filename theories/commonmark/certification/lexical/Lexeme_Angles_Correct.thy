theory Lexeme_Angles_Correct
  imports CommonMark_Grammar.Lexeme_Angles Lexer_Contract Autolink_Correct CommonMark_HTML.HTML_Token_Correct
begin

lemma lx_url_body_derives:
  assumes src: "s LA = map LChar xs" and cap: "length xs + length (s LB) \<le> n"
    and out: "length xs + length (s LOut) \<le> n"
  shows "derives n lx_url_body s []
    (s(LA := [], LB := rev (map LChar xs) @ s LB,
       LOut := rev (map (\<lambda>c. LPiece (DoneCell (Normal (UrlChar c)))) xs) @ s LOut))"
  using assms
proof (induction xs arbitrary: s)
  case Nil
  have eq: "s(LA := [], LB := rev (map LChar []) @ s LB,
       LOut := rev (map (\<lambda>c. LPiece (DoneCell (Normal (UrlChar c)))) []) @ s LOut) = s"
    using Nil.prems by (auto simp: fun_eq_iff)
  show ?case unfolding eq lx_url_body_def
    by (rule derives.stop) (simp add: peek_def Nil.prems)
next
  case (Cons c xs)
  let ?t = "s(LA := map LChar xs, LB := LChar c # s LB,
       LOut := LPiece (DoneCell (Normal (UrlChar c))) # s LOut)"
  have a: "derives n (Discard LA) s [] (s(LA := map LChar xs))"
    by (rule scalar_toss[where a="LChar c"]) (simp add: Cons.prems)
  have b: "derives n (Store LB (LChar c)) (s(LA := map LChar xs)) []
    (s(LA := map LChar xs, LB := LChar c # s LB))"
    using scalar_put[where s="s(LA := map LChar xs)" and i=LB and a="LChar c" and n=n] Cons.prems by simp
  have d: "derives n (Store LOut (LPiece (DoneCell (Normal (UrlChar c)))))
    (s(LA := map LChar xs, LB := LChar c # s LB)) [] ?t"
    using scalar_put[where s="s(LA := map LChar xs, LB := LChar c # s LB)" and i=LOut
      and a="LPiece (DoneCell (Normal (UrlChar c)))" and n=n] Cons.prems by simp
  have step: "derives n (Predict (\<lambda>v. case v LA of None \<Rightarrow> Silent | Some x \<Rightarrow>
      Discard LA ;; Store LB x ;; Store LOut (LPiece (DoneCell (Normal (UrlChar (lchar x))))))) s [] ?t"
    by (rule derives.inspect) (use derives_seq0[OF a derives_seq0[OF b d]] Cons.prems in \<open>simp add: peek_def\<close>)
  have tail: "derives n lx_url_body ?t []
    (?t(LA := [], LB := rev (map LChar xs) @ ?t LB,
       LOut := rev (map (\<lambda>c. LPiece (DoneCell (Normal (UrlChar c)))) xs) @ ?t LOut))"
    by (rule Cons.IH) (use Cons.prems in simp_all)
  have eq: "?t(LA := [], LB := rev (map LChar xs) @ ?t LB,
       LOut := rev (map (\<lambda>c. LPiece (DoneCell (Normal (UrlChar c)))) xs) @ ?t LOut) =
    s(LA := [], LB := rev (map LChar (c # xs)) @ s LB,
       LOut := rev (map (\<lambda>c. LPiece (DoneCell (Normal (UrlChar c)))) (c # xs)) @ s LOut)"
    by (auto simp: fun_eq_iff)
  show ?case unfolding lx_url_body_def
    apply (rule derives_more0[where t="?t"])
       apply (use Cons.prems in \<open>simp add: peek_def\<close>)
      apply (rule step)
     apply (rule tail[unfolded lx_url_body_def eq])
    apply (use Cons.prems in \<open>simp add: peek_def\<close>)
    done
qed

fun lx_email_pick :: "lx_lane \<Rightarrow> email_lane option" where
  "lx_email_pick LSrc = Some EmSrc" | "lx_email_pick LA = Some EmAux"
| "lx_email_pick LB = Some EmBody" | "lx_email_pick LC = Some EmDone"
| "lx_email_pick LD = Some EmFlag" | "lx_email_pick _ = None"

lemma lx_email_pick_inv: "lx_email_pick j = Some i \<longleftrightarrow> j = lx_email_lane i"
  by (cases j; cases i; simp)

lemma lx_al_failure:
  assumes "length xs \<le> n" "cvi_autolink xs = None"
  shows "derives n (relocate lx_email_lane LChar lchar al_scan) (lx_at xs q []) [] (lx_at xs q [])"
proof -
  have run: "derives n al_scan (em_store xs) [] (em_store xs)"
    by (rule al_scan_failure[OF assms])
  have h: "derives n (relocate lx_email_lane LChar lchar al_scan) (lx_at xs q []) []
      (place lx_email_pick LChar (lx_at xs q []) (em_store xs))"
  proof (rule relocate_at[where pick=lx_email_pick and s="em_store xs", OF lx_email_pick_inv])
    fix x show "lchar (LChar x) = x" by simp
    fix i show "lx_at xs q [] (lx_email_lane i) = map LChar (em_store xs i)"
      by (cases i) simp_all
    show "derives n al_scan (em_store xs) [] (em_store xs)" by (rule run)
  qed
  have eq: "place lx_email_pick LChar (lx_at xs q []) (em_store xs) = lx_at xs q []"
    by (rule ext; case_tac x; simp add: place_def lx_at_def em_store_def)
  show ?thesis using h unfolding eq .
qed

lemma lx_al_success:
  assumes "length xs \<le> n" "cvi_autolink xs = Some (d,b,r)"
  shows "derives n (relocate lx_email_lane LChar lchar al_scan) (lx_at xs q []) []
    ((lx_at r q [])(LB := rev (map LChar b), LD := [LChar (al_tag (d=b))]))"
proof -
  have run: "derives n al_scan (em_store xs) [] (al_done (d=b) b r)"
    using al_scan_cvi_lex[OF assms] by simp
  have h: "derives n (relocate lx_email_lane LChar lchar al_scan) (lx_at xs q []) []
      (place lx_email_pick LChar (lx_at xs q []) (al_done (d=b) b r))"
  proof (rule relocate_at[where pick=lx_email_pick and s="em_store xs", OF lx_email_pick_inv])
    fix x show "lchar (LChar x) = x" by simp
    fix i show "lx_at xs q [] (lx_email_lane i) = map LChar (em_store xs i)"
      by (cases i) simp_all
    show "derives n al_scan (em_store xs) [] (al_done (d=b) b r)" by (rule run)
  qed
  have eq: "place lx_email_pick LChar (lx_at xs q []) (al_done (d=b) b r) =
    (lx_at r q [])(LB := rev (map LChar b), LD := [LChar (al_tag (d=b))])"
    by (rule ext; case_tac x; simp add: place_def lx_at_def al_done_def em_store_def rev_map)
  show ?thesis using h unfolding eq .
qed

lemma lx_html_scan:
  assumes "length xs \<le> n" "0 < n"
  shows "derives n (html_token_phrase LSrc LA LB LTag ltag LSpec lspec lchar) (lx_at xs q []) []
    (case html_token xs of None \<Rightarrow> lx_at xs q []
      | Some (l,r) \<Rightarrow> (lx_at r q [])(LA := rev (map LChar l)))"
proof -
  have h: "derives n (html_token_phrase LSrc LA LB LTag ltag LSpec lspec lchar) (lx_at xs q []) []
    (case html_token xs of None \<Rightarrow> lx_at xs q []
      | Some (l,r) \<Rightarrow> (lx_at xs q [])(LSrc := map LChar r, LA := rev (map LChar l)))"
    by (rule html_token_phrase_agreement[where enc=LChar]) (use assms in simp_all)
  have eq: "(lx_at xs q [])(LSrc := map LChar r, LA := rev (map LChar l)) =
    (lx_at r q [])(LA := rev (map LChar l))" for l r
    by (simp add: lx_at_def fun_upd_twist)
  show ?thesis using h by (simp only: eq)
qed

lemma lx_paints_raw:
  "paints rs (map (\<lambda>c. Dual (Verbatim c) (Glyph c)) s) [RawInline s]"
proof -
  have p: "(pack (map (Direct \<circ> Verbatim) s) :: unit symbol list) =
      normal_word (map (\<lambda>c. Dual (Verbatim c) (Glyph c)) s)"
    by (induction s) simp_all
  have e: "expands rs (map (Direct \<circ> Verbatim) s) (map Verbatim s)"
    by (induction s) (simp_all add: expands.direct expands.nil)
  have plain: "plain_word (map (\<lambda>c. Dual (Verbatim c) (Glyph c)) s) = map Glyph s"
    by (induction s) simp_all
  show ?thesis using p e plain by (auto simp: paints_def intro!: exI[where x="map (Direct \<circ> Verbatim) s"])
qed

lemma lx_html_finish_derives:
  assumes ne: "l \<noteq> []" and cap: "length l \<le> n" and pos: "0 < n"
  shows "derives n lx_html_finish ((lx_at r q [])(LA := rev (map LChar l))) []
    (lx_at r (Some (last l)) (finished (map (\<lambda>c. Dual (Verbatim c) (Glyph c)) l)))"
proof -
  let ?w = "finished (map (\<lambda>c. Dual (Verbatim c) (Glyph c)) l)"
  let ?s = "(lx_at r q [])(LA := rev (map LChar l))"
  let ?a = "?s(LPrev := [])"
  let ?b = "?a(LPrev := [LChar (last l)])"
  let ?c = "?b(LA := [], LB := map LChar l)"
  have top: "peek ?s LA = Some (LChar (last l))"
    using ne by (cases "rev l") (auto simp: peek_def rev_map hd_rev)
  have clear: "derives n (clear_stack LPrev) ?s [] ?a" by (rule clear_stack_derives)
  have put: "derives n (Store LPrev (LChar (last l))) ?a [] ?b"
    using scalar_put[where s="?a" and i=LPrev and a="LChar (last l)" and n=n] pos by simp
  have drain: "derives n (drain LA LB) ?b [] ?c"
    using drain_derives[where src=LA and dst=LB and s="?b" and n=n] cap by (simp add: rev_map)
  have route: "derives n (route LB LOut (\<lambda>y. [LPiece (DoneCell (Dual (Verbatim (lchar y)) (Glyph (lchar y))))])) ?c []
    (?c(LB := [], LOut := rev (map LPiece ?w)))"
    using route_derives[where src=LB and dst=LOut and s="?c" and n=n and
      f="\<lambda>y. [LPiece (DoneCell (Dual (Verbatim (lchar y)) (Glyph (lchar y))))]"] cap
    by (simp add: comp_def)
  have eq: "?c(LB := [], LOut := rev (map LPiece ?w)) = lx_at r (Some (last l)) ?w"
    by (rule ext; case_tac x; simp add: lx_at_def)
  have seq: "derives n (clear_stack LPrev ;; Store LPrev (LChar (last l)) ;; drain LA LB ;;
      route LB LOut (\<lambda>y. [LPiece (DoneCell (Dual (Verbatim (lchar y)) (Glyph (lchar y))))])) ?s []
      (lx_at r (Some (last l)) ?w)"
    unfolding eq[symmetric] by (rule derives_seq0[OF clear derives_seq0[OF put derives_seq0[OF drain route]]])
  show ?thesis unfolding lx_html_finish_def
    by (rule derives.inspect) (simp only: top option.simps seq)
qed

lemma lx_autolink_finish_derives:
  assumes cap: "2 * length b + 12 \<le> n"
  shows "derives n (lx_autolink_finish uri)
    ((lx_at r q [])(LB := rev (map LChar b), LD := [LChar (al_tag uri)])) []
    (lx_at r (Some em_gt) (finished (link_inks (al_destination uri b) None (map literal b))))"
proof -
  let ?m = "\<lambda>e. LPiece (DoneCell (Normal e))"
  let ?lit = "\<lambda>x. LPiece (DoneCell (literal x))"
  let ?prefix = "if uri then [] else ascii ''mailto:''"
  let ?s = "(lx_at r q [])(LB := rev (map LChar b), LD := [LChar (al_tag uri)])"
  let ?a = "?s(LPrev := [])"
  let ?z = "?a(LPrev := [LChar em_gt])"
  let ?c = "?z(LD := [])"
  let ?d = "?c(LB := [], LA := map LChar b)"
  let ?e = "?d(LOut := [?m (Mark LinkOpen)])"
  let ?f = "?e(LOut := rev (map (\<lambda>x. ?m (UrlChar x)) ?prefix) @ [?m (Mark LinkOpen)])"
  let ?g = "?f(LA := [], LB := rev (map LChar b), LOut :=
      rev (map (\<lambda>x. ?m (UrlChar x)) b) @ ?f LOut)"
  let ?h = "?g(LOut := ?m (Mark AttrClose) # ?g LOut)"
  let ?i = "?h(LOut := ?m (Mark TagEnd) # ?h LOut)"
  let ?j = "?i(LB := [], LA := map LChar b)"
  let ?k = "?j(LA := [], LOut := rev (map ?lit b) @ ?j LOut)"
  let ?v = "?k(LOut := ?m (Mark AnchorClose) # ?k LOut)"
  have pre: "length ?prefix \<le> 7" by (cases uri) (simp_all add: ascii_def)
  have a: "derives n (clear_stack LPrev) ?s [] ?a" by (rule clear_stack_derives)
  have z: "derives n (Store LPrev (LChar em_gt)) ?a [] ?z"
    using scalar_put[where s="?a" and i=LPrev and a="LChar em_gt" and n=n] cap by simp
  have c: "derives n (clear_stack LD) ?z [] ?c" by (rule clear_stack_derives)
  have d: "derives n (drain LB LA) ?c [] ?d"
    using drain_derives[where s="?c" and src=LB and dst=LA and n=n] cap by simp
  have e: "derives n (Store LOut (?m (Mark LinkOpen))) ?d [] ?e"
    using scalar_put[where s="?d" and i=LOut and a="?m (Mark LinkOpen)" and n=n] cap by simp
  have f: "derives n (if uri then Silent else pushes LOut (map (\<lambda>x. ?m (UrlChar x)) (ascii ''mailto:''))) ?e [] ?f"
  proof (cases uri)
    case True then show ?thesis by (simp add: derives.skip)
  next
    case False
    show ?thesis using pushes_derives[where s="?e" and dst=LOut and xs="map (\<lambda>x. ?m (UrlChar x)) (ascii ''mailto:'')" and n=n] cap pre False by simp
  qed
  have g: "derives n lx_url_body ?f [] ?g"
    using lx_url_body_derives[where s="?f" and xs=b and n=n] cap pre by simp
  have h: "derives n (Store LOut (?m (Mark AttrClose))) ?g [] ?h"
    using scalar_put[where s="?g" and i=LOut and a="?m (Mark AttrClose)" and n=n] cap pre by simp
  have i: "derives n (Store LOut (?m (Mark TagEnd))) ?h [] ?i"
    using scalar_put[where s="?h" and i=LOut and a="?m (Mark TagEnd)" and n=n] cap pre by simp
  have j: "derives n (drain LB LA) ?i [] ?j"
    using drain_derives[where s="?i" and src=LB and dst=LA and n=n] cap by simp
  have k: "derives n (route LA LOut (\<lambda>x. [LPiece (DoneCell (literal (lchar x)))])) ?j [] ?k"
    using route_derives[where s="?j" and src=LA and dst=LOut and n=n and
      f="\<lambda>x. [LPiece (DoneCell (literal (lchar x)))]"] cap pre by (simp add: comp_def)
  have v: "derives n (Store LOut (?m (Mark AnchorClose))) ?k [] ?v"
    using scalar_put[where s="?k" and i=LOut and a="?m (Mark AnchorClose)" and n=n] cap pre by simp
  have out_eq: "?v LOut = lx_at r (Some em_gt) (finished (link_inks (al_destination uri b) None (map literal b))) LOut"
    by (simp add: link_inks_def normal_inks_def al_destination_def comp_def)
  have eq: "?v = lx_at r (Some em_gt) (finished (link_inks (al_destination uri b) None (map literal b)))"
    by (rule ext; case_tac x; simp only: fun_upd_apply lx_lane.distinct if_True if_False lx_rows lx_prev.simps; use out_eq in simp)
  show ?thesis unfolding lx_autolink_finish_def eq[symmetric]
    by (rule derives_seq0[OF a derives_seq0[OF z derives_seq0[OF c derives_seq0[OF d derives_seq0[OF e
      derives_seq0[OF f derives_seq0[OF g derives_seq0[OF h derives_seq0[OF i derives_seq0[OF j derives_seq0[OF k v]]]]]]]]]]])
qed

lemma lx_angle_literal_derives:
  assumes "0 < n"
  shows "derives n lx_angle_literal (lx_at (al_lt # xs) q []) []
    (lx_at xs (Some al_lt) (finished [literal al_lt]))"
proof -
  let ?s = "lx_at (al_lt # xs) None []"
  let ?t = "?s(LSrc := map LChar xs)"
  let ?u = "?t(LPrev := [LChar al_lt])"
  have a: "derives n (Discard LSrc) ?s [] ?t" by (rule scalar_toss[where a="LChar al_lt"]) simp
  have b: "derives n (Store LPrev (LChar al_lt)) ?t [] ?u"
    using scalar_put[where s="?t" and i=LPrev and a="LChar al_lt" and n=n] assms by simp
  have c: "derives n (Store LOut (LPiece (DoneCell (literal al_lt)))) ?u []
    (?u(LOut := [LPiece (DoneCell (literal al_lt))]))"
    using scalar_put[where s="?u" and i=LOut and a="LPiece (DoneCell (literal al_lt))" and n=n] assms by simp
  have eq: "?u(LOut := [LPiece (DoneCell (literal al_lt))]) = lx_at xs (Some al_lt) (finished [literal al_lt])"
    by (rule ext; case_tac x; simp add: lx_at_def)
  show ?thesis unfolding lx_angle_literal_def eq[symmetric]
    by (rule derives_seq0[OF lx_clear derives_seq0[OF a derives_seq0[OF b c]]])
qed

lemma lx_angles_autolink:
  assumes cap: "32 * length s \<le> n" and hit: "cvi_autolink s = Some (d,b,r)"
  shows "lx_correct lx_angles n rs q s"
proof -
  have small: "length s \<le> n" using cap by arith
  have lex: "cvi_lex q s = ([Node (Link (Target d None) [Text b])], Some em_gt, r)"
    and de: "d = al_destination (d=b) b"
    and span: "s = al_lt # (b @ em_gt # r)"
    using al_scan_cvi_lex[OF small hit] by blast+
  let ?w = "finished (link_inks d None (map literal b))"
  have cells: "pieces_on rs [Node (Link (Target d None) [Text b])] ?w"
    by (rule pieces_on.node[OF paints_link[OF paints_literal] pieces_on.nil, simplified])
  have room: "2 * length b + 12 \<le> n" using cap span by simp
  have len_d: "length d \<le> 7 + length b"
    using arg_cong[OF de, where f=length] by (cases "d=b") (simp_all add: al_destination_def ascii_def)
  have bound: "length ?w \<le> 32 * (length s - length r)"
    using span len_d by (simp add: link_inks_def normal_inks_def)
  have finish: "derives n (lx_autolink_finish (d=b))
    ((lx_at r q [])(LB := rev (map LChar b), LD := [LChar (al_tag (d=b))])) []
    (lx_at r (Some em_gt) ?w)"
    using lx_autolink_finish_derives[OF room, where uri="d=b" and r=r and q=q] de by simp
  have cont: "derives n (Predict (\<lambda>v. case v LD of Some x \<Rightarrow> lx_autolink_finish (lchar x = em_yes)
      | None \<Rightarrow> html_token_phrase LSrc LA LB LTag ltag LSpec lspec lchar ;; lx_html_finish))
    ((lx_at r q [])(LB := rev (map LChar b), LD := [LChar (al_tag (d=b))])) []
    (lx_at r (Some em_gt) ?w)"
    by (rule derives.inspect) (simp only: peek_update list.case option.simps lchar.simps al_tag_uri finish)
  have run: "derives n lx_angles (lx_at s q []) [] (lx_at r (Some em_gt) ?w)"
    unfolding lx_angles_def by (rule derives_seq0[OF lx_al_success[OF small hit] cont])
  show ?thesis using lex cells bound run by (auto simp: lx_correct_def)
qed

lemma lx_angles_html:
  assumes cap: "32 * length (cvi_lt # xs) \<le> n" and room: "32 \<le> n"
    and no: "cvi_autolink (cvi_lt # xs) = None"
  shows "lx_correct lx_angles n rs q (cvi_lt # xs)"
proof -
  let ?s = "cvi_lt # xs"
  have small: "length ?s \<le> n" using cap by arith
  have pos: "0 < n" using room by simp
  have first: "derives n (relocate lx_email_lane LChar lchar al_scan) (lx_at ?s q []) [] (lx_at ?s q [])"
    by (rule lx_al_failure[OF small no])
  show ?thesis
  proof (cases "html_token ?s")
    case None
    have lex: "cvi_lex q ?s = ([cvi_text [cvi_lt]], Some cvi_lt, xs)"
      using cvi_lex_html_branch[OF no, of q] None by simp
    let ?w = "finished [literal cvi_lt]"
    have cells: "pieces_on rs [cvi_text [cvi_lt]] ?w"
      using pieces_on.node[OF paints_literal[of rs "[cvi_lt]"] pieces_on.nil] by (simp add: cvi_text_def)
    have fin: "derives n lx_html_finish (lx_at ?s q []) [] (lx_at xs (Some cvi_lt) ?w)"
      unfolding lx_html_finish_def
      by (rule derives.inspect) (use lx_angle_literal_derives[OF pos, of xs q] in \<open>simp add: peek_def al_brackets\<close>)
    have scan: "derives n (html_token_phrase LSrc LA LB LTag ltag LSpec lspec lchar)
       (lx_at ?s q []) [] (lx_at ?s q [])"
      using lx_html_scan[OF small pos, of q] None by simp
    have dispatch: "derives n (Predict (\<lambda>v. case v LD of Some x \<Rightarrow> lx_autolink_finish (lchar x = em_yes)
      | None \<Rightarrow> html_token_phrase LSrc LA LB LTag ltag LSpec lspec lchar ;; lx_html_finish))
      (lx_at ?s q []) [] (lx_at xs (Some cvi_lt) ?w)"
      by (rule derives.inspect) (use derives_seq0[OF scan fin] in \<open>simp add: peek_def\<close>)
    have run: "derives n lx_angles (lx_at ?s q []) [] (lx_at xs (Some cvi_lt) ?w)"
      unfolding lx_angles_def by (rule derives_seq0[OF first dispatch])
    show ?thesis using lex cells run by (auto simp: lx_correct_def)
  next
    case (Some t)
    obtain l r where hit: "html_token ?s = Some (l,r)" using Some by (cases t) auto
    have shape: "?s = l @ r" "l \<noteq> []" "length r < length ?s"
      by (rule html_token_consumes[OF hit])+
    have lex: "cvi_lex q ?s = ([Node (RawInline l)], Some (last l), r)"
      using cvi_lex_html_branch[OF no, of q] hit by simp
    let ?w = "finished (map (\<lambda>c. Dual (Verbatim c) (Glyph c)) l)"
    have cells: "pieces_on rs [Node (RawInline l)] ?w"
      using pieces_on.node[OF lx_paints_raw[of rs l] pieces_on.nil] by simp
    have bound: "length ?w \<le> 32 * (length ?s - length r)" using shape by simp
    have lcap: "length l \<le> n" using small shape by simp
    have scan: "derives n (html_token_phrase LSrc LA LB LTag ltag LSpec lspec lchar)
      (lx_at ?s q []) [] ((lx_at r q [])(LA := rev (map LChar l)))"
      using lx_html_scan[OF small pos, of q] hit by simp
    have fin: "derives n lx_html_finish ((lx_at r q [])(LA := rev (map LChar l))) []
      (lx_at r (Some (last l)) ?w)"
      by (rule lx_html_finish_derives[OF shape(2) lcap pos])
    have dispatch: "derives n (Predict (\<lambda>v. case v LD of Some x \<Rightarrow> lx_autolink_finish (lchar x = em_yes)
      | None \<Rightarrow> html_token_phrase LSrc LA LB LTag ltag LSpec lspec lchar ;; lx_html_finish))
      (lx_at ?s q []) [] (lx_at r (Some (last l)) ?w)"
      by (rule derives.inspect) (use derives_seq0[OF scan fin] in \<open>simp add: peek_def\<close>)
    have run: "derives n lx_angles (lx_at ?s q []) [] (lx_at r (Some (last l)) ?w)"
      unfolding lx_angles_def by (rule derives_seq0[OF first dispatch])
    show ?thesis using lex cells bound run by (auto simp: lx_correct_def)
  qed
qed

theorem lx_angles_correct:
  assumes "32 * length (c # xs) \<le> n" "32 \<le> n" "c = cvi_lt"
  shows "lx_correct lx_angles n rs q (c # xs)"
proof (cases "cvi_autolink (c # xs)")
  case None
  then show ?thesis using assms by (simp add: lx_angles_html)
next
  case (Some t)
  obtain d b r where "cvi_autolink (c # xs) = Some (d,b,r)" using Some by (cases t) auto
  then show ?thesis by (rule lx_angles_autolink[OF assms(1)])
qed

end
