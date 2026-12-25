theory Leaf_Extract_Correct
  imports CommonMark_Grammar.Leaf_Extract Leaf_Classification_Correct Two_Sided_Trimming_Correct CommonMark_Cuts.Block_Budget
begin

section \<open>The payload of the first admissible leaf\<close>

fun leaf_payload :: "bc_term \<Rightarrow> bc_ln \<Rightarrow> source" where
  "leaf_payload BTNone l = []"
| "leaf_payload BTText l = bc_rest l"
| "leaf_payload (BTAtx m b) l = b"
| "leaf_payload (BTFence c n a info) l = info"
| "leaf_payload (BTHtml t) l = snd l"
| "leaf_payload BTThematic l = []"
| "leaf_payload BTIndent l = snd (bc_skip 4 l)"

fun leaf_run :: "bc_term \<Rightarrow> source" where
  "leaf_run (BTFence c n a info) = replicate n c"
| "leaf_run t = []"

lemma final_atx:
  assumes "final_leaf ip l = BTAtx m b"
  shows "bc_ind l \<le> 3" "bc_atx (bc_rest l) = Some (m,b)"
  using assms by (auto simp: final_leaf_def bc_term_def Let_def split: if_splits option.splits prod.splits)

lemma final_fence:
  assumes "final_leaf ip l = BTFence c n a info"
  shows "bc_ind l \<le> 3" "bc_fence_open (bc_rest l) = Some (c,n,info)" "a = bc_ind l"
  using assms by (auto simp: final_leaf_def bc_term_def Let_def split: if_splits option.splits prod.splits)

lemma final_html:
  assumes "final_leaf ip l = BTHtml t"
  shows "1 \<le> t" "t \<le> 7"
proof -
  obtain r where r: "html_start r = Some t"
    using assms by (auto simp: final_leaf_def bc_term_def Let_def split: if_splits option.splits prod.splits)
  then show "1 \<le> t" "t \<le> 7" by (auto simp: html_start_def split: if_splits)
qed

lemma atx_exact:
  assumes "bc_atx r = Some (m,b)"
  shows "1 \<le> m" "m \<le> 6" "m = length (takeWhile (\<lambda>x. point x = 35) r)"
    "b = bc_atx_body (drop m r)" "m \<le> length r"
proof -
  define k where "k = length (takeWhile (\<lambda>x. point x = 35) r)"
  have kl: "k \<le> length r" unfolding k_def by (rule length_takeWhile_le)
  have a: "1 \<le> k \<and> k \<le> 6 \<and> m = k \<and> b = bc_atx_body (drop k r)"
    using assms by (auto simp: bc_atx_def Let_def k_def split: if_splits)
  then have ok: "1 \<le> k \<and> k \<le> 6" and mk: "m = k" "b = bc_atx_body (drop k r)" by simp_all
  show "m \<le> length r" using kl mk(1) by simp
  show "1 \<le> m" "m \<le> 6" using ok mk(1) by simp_all
  show "m = length (takeWhile (\<lambda>x. point x = 35) r)" using mk(1) by (simp add: k_def)
  show "b = bc_atx_body (drop m r)" using mk by simp
qed

lemma takeWhile_eq_replicate: "takeWhile (\<lambda>x. x = c) r = replicate (length (takeWhile (\<lambda>x. x = c) r)) c"
  by (induction r) simp_all

lemma dropWhile_eq_drop_takeWhile:
  "dropWhile (\<lambda>x. x = c) r = drop (length (takeWhile (\<lambda>x. x = c) r)) r"
  by (induction r) simp_all

lemma fence_exact:
  assumes "bc_fence_open r = Some (c,n,info)"
  shows "3 \<le> n" "n = length (takeWhile (\<lambda>x. x = c) r)" "info = bc_trim (drop n r)"
    "n \<le> length r" "takeWhile (\<lambda>x. x = c) r = replicate n c"
proof -
  obtain z zs where r: "r = z # zs" using assms by (cases r) (auto simp: bc_fence_open_def)
  have ok: "point z = 96 \<or> point z = 126" "c = z"
    "3 \<le> length (takeWhile (\<lambda>x. x = z) r)"
    "n = length (takeWhile (\<lambda>x. x = z) r)" "info = bc_trim (drop n r)"
    using assms unfolding r bc_fence_open_def by (auto simp: Let_def split: if_splits)
  then show "3 \<le> n" "n = length (takeWhile (\<lambda>x. x = c) r)" "info = bc_trim (drop n r)" by auto
  show "n \<le> length r" using ok(4) by (simp add: length_takeWhile_le)
  show "takeWhile (\<lambda>x. x = c) r = replicate n c"
    using takeWhile_eq_replicate[of c r] ok(4) ok(2) by simp
qed

lemma point_small: "m \<le> 6 \<Longrightarrow> point (scalar_of m) = m"
  by (simp add: point_scalar_of scalar_valid_def)

section \<open>Running the extraction\<close>

context
  fixes i j u :: 'i and s :: "('i,'a) store" and enc :: "scalar \<Rightarrow> 'a" and dec :: "'a \<Rightarrow> scalar"
    and n :: nat and xs :: source and col :: nat
  assumes dis: "distinct [i,j,u]" and ej: "s j = []" and eu: "s u = []"
    and inv: "\<And>x. dec (enc x) = x" and src: "s i = map enc xs" and room: "indent_weight xs \<le> n"
begin

lemma cap: "length xs \<le> n" using indent_weight_length[of xs] room by simp

lemma ij: "i \<noteq> j" and iu: "i \<noteq> u" and ju: "j \<noteq> u" using dis by auto

lemma lead_run:
  "derives n (toss_while i (\<lambda>x. horizontal (dec x))) s [] (s(i := map enc (dropWhile horizontal xs)))"
  using toss_while_derives[of n i "\<lambda>x. horizontal (dec x)" s]
  by (simp only: src dropWhile_map comp_def inv)

lemma extract_empty: "derives n (extract_leaf i j u enc dec col EmptyLine) s [] (s(i := []))"
  unfolding extract_leaf_def by (simp add: clear_stack_derives)

lemma extract_thematic: "derives n (extract_leaf i j u enc dec col ThematicLine) s [] (s(i := []))"
  unfolding extract_leaf_def by (simp add: clear_stack_derives)

lemma extract_plain:
  "derives n (extract_leaf i j u enc dec col PlainLine) s [] (s(i := map enc (dropWhile horizontal xs)))"
  unfolding extract_leaf_def by (simp add: lead_run)

lemma extract_html: "derives n (extract_leaf i j u enc dec col (HtmlLine t)) s [] s"
  unfolding extract_leaf_def by (simp add: derives.skip)

lemma extract_indent:
  "derives n (extract_leaf i j u enc dec col IndentLine) s []
     (s(i := map enc (snd (bc_skip 4 (col,xs)))))"
  unfolding extract_leaf_def
  using skip_indent_bc_mod_derives[where s=s and i=i and enc=enc and dec=dec and xs=xs and n=n
    and col=col and amount=4, OF inv src room] by simp

lemma extract_atx:
  assumes "bc_atx (dropWhile horizontal xs) = Some (m,b)"
  shows "derives n (extract_leaf i j u enc dec col (AtxLine (scalar_of m))) s [] (s(i := map enc b))"
proof -
  let ?r = "dropWhile horizontal xs"
  note ex = atx_exact[OF assms]
  have rlen: "length ?r \<le> n" using cap length_dropWhile_le[of horizontal xs] by simp
  have toss: "derives n (toss_while i (\<lambda>x. horizontal (dec x))) s [] (s(i := map enc ?r))" by (rule lead_run)
  have sz: "m \<le> length ((s(i := map enc ?r)) i)" using ex(5) by simp
  have disc: "derives n (discard i m) (s(i := map enc ?r)) [] (s(i := map enc (drop m ?r)))"
    using discard_take[where s="s(i := map enc ?r)" and i=i and k=m and n=n, OF sz]
    by (simp only: fun_upd_same fun_upd_upd drop_map)
  have atx: "derives n (atx_phrase i j (\<lambda>x. horizontal (dec x)) (\<lambda>x. point (dec x) = 35)) (s(i := map enc (drop m ?r))) []
      (s(i := map enc b))"
    using atx_phrase_bc_runs[where s="s(i := map enc (drop m ?r))" and i=i and j=j and enc=enc and dec=dec
      and xs="drop m ?r" and n=n, OF ij _ _ _ inv] ej ij rlen ex(4)
    by (simp only: fun_upd_same fun_upd_other fun_upd_upd) simp
  show ?thesis unfolding extract_leaf_def
    by (simp only: point_small[OF ex(2)] leaf_tag.case derives_seq0[OF toss derives_seq0[OF disc atx]])
qed

lemma extract_fence:
  assumes "bc_fence_open (dropWhile horizontal xs) = Some (c,m,info)"
  shows "derives n (extract_leaf i j u enc dec col (FenceLine c a)) s []
    (s(i := map enc info, u := rev (map enc (replicate m c))))"
proof -
  let ?r = "dropWhile horizontal xs"
  note ex = fence_exact[OF assms]
  have rlen: "length ?r \<le> n" using cap length_dropWhile_le[of horizontal xs] by simp
  have toss: "derives n (toss_while i (\<lambda>x. horizontal (dec x))) s [] (s(i := map enc ?r))" by (rule lead_run)
  have scan: "derives n (scan_while i u (\<lambda>x. dec x = c)) (s(i := map enc ?r)) []
      (s(i := map enc (drop m ?r), u := rev (map enc (replicate m c))))"
  proof -
    have "(s(i := map enc ?r)) u = []" using eu iu by simp
    then have raw: "derives n (scan_while i u (\<lambda>x. dec x = c)) (s(i := map enc ?r)) []
        ((s(i := map enc ?r))(i := dropWhile (\<lambda>x. dec x = c) (map enc ?r),
          u := rev (takeWhile (\<lambda>x. dec x = c) (map enc ?r)) @ (s(i := map enc ?r)) u))"
      using scan_while_derives[of i u "s(i := map enc ?r)" n "\<lambda>x. dec x = c"] iu rlen by simp
    have p: "(\<lambda>x. dec x = c) = (\<lambda>x. x = c) \<circ> dec" by (simp add: comp_def)
    have d1: "dropWhile (\<lambda>x. dec x = c) (map enc ?r) = map enc (drop m ?r)"
    proof -
      have "dropWhile (\<lambda>x. dec x = c) (map enc ?r) = map enc (dropWhile (\<lambda>x. x = c) ?r)"
        by (simp add: dropWhile_map comp_def inv)
      moreover have "dropWhile (\<lambda>x. x = c) ?r = drop m ?r"
        using dropWhile_eq_drop_takeWhile[of c ?r] ex(2) by simp
      ultimately show ?thesis by simp
    qed
    have t1: "takeWhile (\<lambda>x. dec x = c) (map enc ?r) = map enc (replicate m c)"
      by (simp add: takeWhile_map comp_def inv ex(5)[symmetric])
    show ?thesis using raw eu iu by (simp add: d1 t1)
  qed
  have trim: "derives n (trim_phrase i j (\<lambda>x. horizontal (dec x)))
      (s(i := map enc (drop m ?r), u := rev (map enc (replicate m c)))) []
      (s(i := map enc info, u := rev (map enc (replicate m c))))"
  proof -
    let ?t = "s(i := map enc (drop m ?r), u := rev (map enc (replicate m c)))"
    have len: "length (drop m ?r) \<le> n" using rlen by simp
    have tj: "?t j = []" using ej ij ju by simp
    have ti: "?t i = map enc (drop m ?r)" using iu by simp
    have e: "?t(i := map enc info) = s(i := map enc info, u := rev (map enc (replicate m c)))"
      using iu by (auto simp: fun_eq_iff)
    show ?thesis
      using trim_phrase_bc_runs[where s="?t" and i=i and j=j and enc=enc and dec=dec and xs="drop m ?r"
        and n=n, OF ij tj ti len inv] ex(3) e by simp
  qed
  show ?thesis unfolding extract_leaf_def
    by (simp only: leaf_tag.case derives_seq0[OF toss derives_seq0[OF scan trim]])
qed

end

theorem extract_leaf_derives:
  assumes dis: "distinct [i,j,u]" and ej: "s j = []" and eu: "s u = []"
    and inv: "\<And>x. dec (enc x) = x" and src: "s i = map enc xs" and room: "indent_weight xs \<le> n"
  shows "derives n (extract_leaf i j u enc dec col (leaf_view (final_leaf ip (col,xs)))) s []
    (s(i := map enc (leaf_payload (final_leaf ip (col,xs)) (col,xs)),
       u := rev (map enc (leaf_run (final_leaf ip (col,xs))))))"
proof -
  have e: "\<And>X. s(i := X, u := []) = s(i := X)" using eu iu dis by (auto simp: fun_eq_iff)
  have sa: "s(i := map enc xs) = s" using src by (simp add: fun_upd_idem)
  have e2: "s(u := []) = s" using eu by (simp add: fun_upd_idem)
  note c = extract_empty[OF assms] extract_thematic[OF assms] extract_plain[OF assms]
    extract_indent[OF assms]
  show ?thesis
  proof (cases "final_leaf ip (col,xs)")
    case BTNone
    then show ?thesis using c(1) e by simp
  next
    case BTText
    then show ?thesis using c(3) e by (simp add: bc_rest_def)
  next
    case (BTAtx m b)
    note f = final_atx[OF BTAtx]
    have f2: "bc_atx (dropWhile horizontal xs) = Some (m,b)" using f(2) by (simp add: bc_rest_def)
    show ?thesis using extract_atx[OF assms f2, of col] e BTAtx by simp
  next
    case (BTFence c m a info)
    note f = final_fence[OF BTFence]
    have f2: "bc_fence_open (dropWhile horizontal xs) = Some (c,m,info)" using f(2) by (simp add: bc_rest_def)
    show ?thesis using extract_fence[OF assms f2, of col "scalar_of a"] BTFence by simp
  next
    case (BTHtml t)
    then show ?thesis using extract_html[OF assms, of col "scalar_of t"] e sa e2 by simp
  next
    case BTThematic
    then show ?thesis using c(2) e by simp
  next
    case BTIndent
    then show ?thesis using c(4) e by simp
  qed
qed

section \<open>Bounds on the finite tag components\<close>

lemma leaf_view_atx_bounds:
  assumes "leaf_view (final_leaf ip l) = AtxLine k"
  shows "1 \<le> point k \<and> point k \<le> 6"
proof (cases "final_leaf ip l")
  case (BTAtx m b)
  then have "bc_atx (bc_rest l) = Some (m,b)" by (rule final_atx(2))
  from atx_exact(1,2)[OF this] show ?thesis using assms BTAtx point_small by auto
qed (use assms in simp_all)

lemma leaf_view_html_bounds:
  assumes "leaf_view (final_leaf ip l) = HtmlLine k"
  shows "1 \<le> point k \<and> point k \<le> 7"
proof (cases "final_leaf ip l")
  case (BTHtml t)
  note h = final_html[OF BTHtml]
  have "point (scalar_of t) = t" using h by (simp add: point_scalar_of scalar_valid_def)
  moreover have "k = scalar_of t" using assms BTHtml by simp
  ultimately show ?thesis using h by simp
qed (use assms in simp_all)

lemma leaf_view_fence_bounds:
  assumes "leaf_view (final_leaf ip (col,xs)) = FenceLine c a"
  shows "point c = 96 \<or> point c = 126" "point a \<le> 3"
proof -
  obtain n info a' where f: "final_leaf ip (col,xs) = BTFence c n a' info" and a: "a = scalar_of a'"
    using assms by (cases "final_leaf ip (col,xs)") simp_all
  note g = final_fence[OF f]
  have "bc_fence_open (bc_rest (col,xs)) = Some (c,n,info)" by (rule g(2))
  then obtain z zs where "bc_rest (col,xs) = z # zs" "c = z" "point z = 96 \<or> point z = 126"
    unfolding bc_fence_open_def by (cases "bc_rest (col,xs)") (auto simp: Let_def split: if_splits)
  then show "point c = 96 \<or> point c = 126" by simp
  have "a' \<le> 3" using g(1,3) by simp
  then show "point a \<le> 3" unfolding a by (simp add: point_scalar_of scalar_valid_def)
qed

end
