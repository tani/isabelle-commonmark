theory Link_Wrap_Correct
  imports CommonMark_Grammar.Link_Wrap CommonMark_Lexical.Inline_Ink
begin

lemma plain_word_length: "length (plain_word w) \<le> length w"
proof (induction w)
  case Nil then show ?case by simp
next
  case (Cons a w) then show ?case by (cases a) simp_all
qed

lemma title_events_length: "length (title_events t) \<le> length (title_text t) + 2"
  by (cases t; auto simp: title_text_def title_events_def split: list.splits)

lemma wrap_direct_length:
  "length (if img then image_inks d t w else link_inks d t w) \<le>
    length d + length (title_text t) + length w + 10"
  using plain_word_length[of w] title_events_length[of t]
  by (cases img; simp add: image_inks_def link_inks_def normal_inks_def alt_inks_def; arith)

lemma wrap_cite_length:
  "length (if img then cite_image_inks k w else cite_link_inks k w) \<le>
    length k + length w + 10"
  using plain_word_length[of w]
  by (cases img; simp add: cite_image_inks_def cite_link_inks_def cite_key_inks_def alt_inks_def; arith)

lemma wrap_body_cells:
  "concat (map (wrap_body_cell False \<circ> (Inr \<circ> DoneCell)) w) = map (Inr \<circ> DoneCell) w"
  "concat (map (wrap_body_cell True \<circ> (Inr \<circ> DoneCell)) w) =
    map (Inr \<circ> DoneCell) (alt_inks w)"
  by (induction w; simp_all add: alt_inks_def; case_tac a; simp_all)+

lemma wrap_body_derives:
  assumes cap: "length w + length out \<le> n"
  shows "derives n (wrap_body img) (wrap_at d t k (finished w) (finished out)) []
    (wrap_at d t k [] (finished ((if img then alt_inks w else w) @ out)))"
proof -
  let ?v = "if img then alt_inks w else w"
  let ?s = "wrap_at d t k (finished w) (finished out)"
  let ?u = "?s(WBody := [], WA := rev (map (Inr \<circ> DoneCell) ?v))"
  have len: "length ?v \<le> length w" using plain_word_length[of w]
    by (cases img; simp add: alt_inks_def)
  have r: "derives n (route WBody WA (wrap_body_cell img)) ?s [] ?u"
    using route_derives[of WBody WA ?s "wrap_body_cell img" n] cap len
    by (cases img; simp add: wrap_body_cells)
  have v: "derives n (drain WA WOut) ?u []
      (?u(WA := [], WOut := map (Inr \<circ> DoneCell) ?v @ map (Inr \<circ> DoneCell) out))"
    using drain_derives[of WA WOut ?u n] cap len by (simp add:)
  have eq: "?u(WA := [], WOut := map (Inr \<circ> DoneCell) ?v @ map (Inr \<circ> DoneCell) out) =
      wrap_at d t k [] (finished (?v @ out))"
    by (auto simp: fun_eq_iff wrap_at_def split: wrap_lane.splits)
  show ?thesis unfolding wrap_body_def using derives_seq0[OF r v] eq by simp
qed

lemma wrap_put_derives:
  assumes "length out < n"
  shows "derives n (wrap_put x) (wrap_at d t k b (finished out)) []
    (wrap_at d t k b (finished (x # out)))"
proof -
  have eq: "(wrap_at d t k b (finished out))(WOut := Inr (DoneCell x) #
      wrap_at d t k b (finished out) WOut) = wrap_at d t k b (finished (x # out))"
    by (auto simp: fun_eq_iff wrap_at_def split: wrap_lane.splits)
  show ?thesis using scalar_put[of "wrap_at d t k b (finished out)" WOut n "Inr (DoneCell x)"]
    assms eq by simp
qed

lemma wrap_url_cells:
  "concat (map (wrap_url_cell \<circ> Inl) xs) = map (Inr \<circ> DoneCell \<circ> Normal \<circ> UrlChar) xs"
  by (induction xs) simp_all

lemma wrap_key_cells:
  "concat (map (wrap_key_cell \<circ> Inl) xs) = map (Inr \<circ> DoneCell \<circ> Citation \<circ> KeyChar) xs"
  by (induction xs) simp_all

lemma wrap_title_cells:
  "concat (map (wrap_title_cell \<circ> Inl) xs) = map (Inr \<circ> DoneCell \<circ> Normal \<circ> Glyph) xs"
  by (induction xs) simp_all

lemma wrap_url_derives:
  assumes "length d + length out \<le> n"
  shows "derives n (route WD WOut wrap_url_cell) (wrap_at (rev d) t k b (finished out)) []
    (wrap_at [] t k b (finished (normal_inks (map UrlChar d) @ out)))"
proof -
  let ?s = "wrap_at (rev d) t k b (finished out)"
  have eq: "?s(WD := [], WOut := rev (concat (map wrap_url_cell (?s WD))) @ ?s WOut) =
    wrap_at [] t k b (finished (normal_inks (map UrlChar d) @ out))"
    by (auto simp: fun_eq_iff wrap_at_def wrap_url_cells normal_inks_def rev_map split: wrap_lane.splits)
  show ?thesis using route_derives[of WD WOut ?s wrap_url_cell n] assms eq
    by (simp add: wrap_url_cells)
qed

lemma wrap_key_derives:
  assumes "length k + length out \<le> n"
  shows "derives n (route WK WOut wrap_key_cell) (wrap_at d t k b (finished out)) []
    (wrap_at d t [] b (finished (map (Citation \<circ> KeyChar) (rev k) @ out)))"
proof -
  let ?s = "wrap_at d t k b (finished out)"
  have eq: "?s(WK := [], WOut := rev (concat (map wrap_key_cell (?s WK))) @ ?s WOut) =
    wrap_at d t [] b (finished (map (Citation \<circ> KeyChar) (rev k) @ out))"
    by (auto simp: fun_eq_iff wrap_at_def wrap_key_cells rev_map split: wrap_lane.splits)
  show ?thesis using route_derives[of WK WOut ?s wrap_key_cell n] assms eq
    by (simp add: wrap_key_cells)
qed

lemma wrap_title_route_derives:
  assumes "length xs + length out \<le> n"
  shows "derives n (route WT WOut wrap_title_cell) (wrap_at d (rev xs) k b (finished out)) []
    (wrap_at d [] k b (finished (normal_inks (map Glyph xs) @ out)))"
proof -
  let ?s = "wrap_at d (rev xs) k b (finished out)"
  have eq: "?s(WT := [], WOut := rev (concat (map wrap_title_cell (?s WT))) @ ?s WOut) =
    wrap_at d [] k b (finished (normal_inks (map Glyph xs) @ out))"
    by (auto simp: fun_eq_iff wrap_at_def wrap_title_cells normal_inks_def rev_map split: wrap_lane.splits)
  show ?thesis using route_derives[of WT WOut ?s wrap_title_cell n] assms eq
    by (simp add: wrap_title_cells)
qed

lemma wrap_title_derives:
  assumes cap: "length (title_text t) + length out + 2 \<le> n"
  shows "derives n wrap_title (wrap_at d (rev (title_text t)) k b (finished out)) []
    (wrap_at d [] k b (finished (normal_inks (title_events t) @ out)))"
proof (cases "title_text t = []")
  case True
  have ev: "title_events t = []" using True by (cases t) (auto simp: title_text_def title_events_def)
  show ?thesis unfolding wrap_title_def
    by (rule derives.inspect) (simp add: True ev peek_def derives.skip normal_inks_def)
next
  case False
  let ?xs = "title_text t"
  let ?a = "Normal (Mark AttrClose) # out"
  let ?b = "normal_inks (map Glyph ?xs) @ ?a"
  have p: "derives n (wrap_put (Normal (Mark AttrClose)))
      (wrap_at d (rev ?xs) k b (finished out)) []
      (wrap_at d (rev ?xs) k b (finished ?a))"
    by (rule wrap_put_derives) (use cap in simp)
  have q: "derives n (route WT WOut wrap_title_cell)
      (wrap_at d (rev ?xs) k b (finished ?a)) []
      (wrap_at d [] k b (finished ?b))"
    by (rule wrap_title_route_derives) (use cap in simp)
  have r: "derives n (wrap_put (Normal (Mark TitleOpen)))
      (wrap_at d [] k b (finished ?b)) []
      (wrap_at d [] k b (finished (Normal (Mark TitleOpen) # ?b)))"
    by (rule wrap_put_derives) (use cap in \<open>simp add: normal_inks_def\<close>)
  have ev: "title_events t = Mark TitleOpen # map Glyph ?xs @ [Mark AttrClose]"
    using False by (cases t) (auto simp: title_text_def title_events_def)
  have test: "peek (wrap_at d (rev ?xs) k b (finished out)) WT \<noteq> None"
    using False by (cases "rev ?xs") (auto simp: peek_def)
  show ?thesis unfolding wrap_title_def
    by (rule derives.inspect) (simp only: if_not_P[OF test], use derives_seq0[OF p derives_seq0[OF q r]] in \<open>simp add: ev normal_inks_def\<close>)
qed

lemma wrap_cite_derives:
  assumes cap: "length key + length w + 10 \<le> n"
  shows "derives n (wrap img True) (wrap_at [] [] key (finished w) []) []
    (wrap_at [] [] [] [] (finished (if img then cite_image_inks key w else cite_link_inks key w)))"
proof (cases img)
  case False
  have a: "derives n (wrap_put (Normal (Mark AnchorClose)))
    (wrap_at [] [] key (finished w) []) []
    (wrap_at [] [] key (finished w) (finished [Normal (Mark AnchorClose)]))"
    using wrap_put_derives[where out="[]" and x="Normal (Mark AnchorClose)" and d="[]" and t="[]" and k=key and b="finished w" and n=n] cap by simp
  have b: "derives n (wrap_body False)
    (wrap_at [] [] key (finished w) (finished [Normal (Mark AnchorClose)])) []
    (wrap_at [] [] key [] (finished (w @ [Normal (Mark AnchorClose)])))"
    using wrap_body_derives[where img=False and out="[Normal (Mark AnchorClose)]" and d="[]" and t="[]" and k=key and w=w and n=n] cap by simp
  have c: "derives n (wrap_put (Normal (Mark TagEnd)))
    (wrap_at [] [] key [] (finished (w @ [Normal (Mark AnchorClose)]))) []
    (wrap_at [] [] key [] (finished (Normal (Mark TagEnd) # w @ [Normal (Mark AnchorClose)])))"
    by (rule wrap_put_derives) (use cap in simp)
  have e: "derives n (wrap_put (Citation RefEnd))
    (wrap_at [] [] key [] (finished (Normal (Mark TagEnd) # w @ [Normal (Mark AnchorClose)]))) []
    (wrap_at [] [] key [] (finished (Citation RefEnd # Normal (Mark TagEnd) # w @ [Normal (Mark AnchorClose)])))"
    by (rule wrap_put_derives) (use cap in simp)
  have f: "derives n (wrap_put (Normal (Mark AttrClose)))
    (wrap_at [] [] key [] (finished (Citation RefEnd # Normal (Mark TagEnd) # w @ [Normal (Mark AnchorClose)]))) []
    (wrap_at [] [] key [] (finished (Normal (Mark AttrClose) # Citation RefEnd # Normal (Mark TagEnd) # w @ [Normal (Mark AnchorClose)])))"
    by (rule wrap_put_derives) (use cap in simp)
  have g: "derives n (wrap_put (Citation KeyEnd))
    (wrap_at [] [] key [] (finished (Normal (Mark AttrClose) # Citation RefEnd # Normal (Mark TagEnd) # w @ [Normal (Mark AnchorClose)]))) []
    (wrap_at [] [] key [] (finished (Citation KeyEnd # Normal (Mark AttrClose) # Citation RefEnd # Normal (Mark TagEnd) # w @ [Normal (Mark AnchorClose)])))"
    by (rule wrap_put_derives) (use cap in simp)
  let ?out = "Citation KeyEnd # Normal (Mark AttrClose) # Citation RefEnd # Normal (Mark TagEnd) # w @ [Normal (Mark AnchorClose)]"
  have h: "derives n (route WK WOut wrap_key_cell) (wrap_at [] [] key [] (finished ?out)) []
    (wrap_at [] [] [] [] (finished (map (Citation \<circ> KeyChar) (rev key) @ ?out)))"
    by (rule wrap_key_derives) (use cap in simp)
  have j: "derives n (wrap_put (Normal (Mark LinkOpen)))
    (wrap_at [] [] [] [] (finished (map (Citation \<circ> KeyChar) (rev key) @ ?out))) []
    (wrap_at [] [] [] [] (finished (Normal (Mark LinkOpen) # map (Citation \<circ> KeyChar) (rev key) @ ?out)))"
    by (rule wrap_put_derives) (use cap in simp)
  show ?thesis using derives_seq0[OF a derives_seq0[OF b derives_seq0[OF c derives_seq0[OF e derives_seq0[OF f derives_seq0[OF g derives_seq0[OF h j]]]]]]] False
    by (simp add: wrap_def cite_link_inks_def cite_key_inks_def)
next
  case True
  let ?v = "alt_inks w"
  have vl: "length ?v \<le> length w" using plain_word_length[of w] by (simp add: alt_inks_def)
  have a: "derives n (wrap_put (Normal (Mark ImageClose))) (wrap_at [] [] key (finished w) []) []
    (wrap_at [] [] key (finished w) (finished [Normal (Mark ImageClose)]))"
    using wrap_put_derives[where out="[]" and x="Normal (Mark ImageClose)" and d="[]" and t="[]" and k=key and b="finished w" and n=n] cap by simp
  have b: "derives n (wrap_put (Citation RefEnd)) (wrap_at [] [] key (finished w) (finished [Normal (Mark ImageClose)])) []
    (wrap_at [] [] key (finished w) (finished [Citation RefEnd, Normal (Mark ImageClose)]))"
    by (rule wrap_put_derives) (use cap in simp)
  have c: "derives n (wrap_put (Normal (Mark AttrClose))) (wrap_at [] [] key (finished w) (finished [Citation RefEnd, Normal (Mark ImageClose)])) []
    (wrap_at [] [] key (finished w) (finished [Normal (Mark AttrClose), Citation RefEnd, Normal (Mark ImageClose)]))"
    by (rule wrap_put_derives) (use cap in simp)
  have e: "derives n (wrap_body True) (wrap_at [] [] key (finished w) (finished [Normal (Mark AttrClose), Citation RefEnd, Normal (Mark ImageClose)])) []
    (wrap_at [] [] key [] (finished (?v @ [Normal (Mark AttrClose), Citation RefEnd, Normal (Mark ImageClose)])))"
    using wrap_body_derives[where img=True and out="[Normal (Mark AttrClose), Citation RefEnd, Normal (Mark ImageClose)]" and d="[]" and t="[]" and k=key and w=w and n=n] cap by simp
  let ?out = "?v @ [Normal (Mark AttrClose), Citation RefEnd, Normal (Mark ImageClose)]"
  have f: "derives n (wrap_put (Normal (Mark AltOpen))) (wrap_at [] [] key [] (finished ?out)) []
    (wrap_at [] [] key [] (finished (Normal (Mark AltOpen) # ?out)))"
    by (rule wrap_put_derives) (use cap vl in simp)
  have g: "derives n (wrap_put (Citation KeyEnd)) (wrap_at [] [] key [] (finished (Normal (Mark AltOpen) # ?out))) []
    (wrap_at [] [] key [] (finished (Citation KeyEnd # Normal (Mark AltOpen) # ?out)))"
    by (rule wrap_put_derives) (use cap vl in simp)
  have h: "derives n (route WK WOut wrap_key_cell) (wrap_at [] [] key [] (finished (Citation KeyEnd # Normal (Mark AltOpen) # ?out))) []
    (wrap_at [] [] [] [] (finished (map (Citation \<circ> KeyChar) (rev key) @ Citation KeyEnd # Normal (Mark AltOpen) # ?out)))"
    by (rule wrap_key_derives) (use cap vl in simp)
  have j: "derives n (wrap_put (Normal (Mark ImageOpen)))
    (wrap_at [] [] [] [] (finished (map (Citation \<circ> KeyChar) (rev key) @ Citation KeyEnd # Normal (Mark AltOpen) # ?out))) []
    (wrap_at [] [] [] [] (finished (Normal (Mark ImageOpen) # map (Citation \<circ> KeyChar) (rev key) @ Citation KeyEnd # Normal (Mark AltOpen) # ?out)))"
    by (rule wrap_put_derives) (use cap vl in simp)
  show ?thesis using derives_seq0[OF a derives_seq0[OF b derives_seq0[OF c derives_seq0[OF e derives_seq0[OF f derives_seq0[OF g derives_seq0[OF h j]]]]]]] True
    by (simp add: wrap_def cite_image_inks_def cite_key_inks_def)
qed

lemma wrap_direct_derives:
  assumes cap: "length d + length (title_text t) + length w + 10 \<le> n"
  shows "derives n (wrap img False) (wrap_at (rev d) (rev (title_text t)) [] (finished w) []) []
    (wrap_at [] [] [] [] (finished (if img then image_inks d t w else link_inks d t w)))"
proof (cases img)
  case False
  let ?dest = "rev d"
  let ?title = "rev (title_text t)"
  have a: "derives n (wrap_put (Normal (Mark AnchorClose))) (wrap_at ?dest ?title [] (finished w) []) []
    (wrap_at ?dest ?title [] (finished w) (finished [Normal (Mark AnchorClose)]))"
    using wrap_put_derives[where out="[]" and x="Normal (Mark AnchorClose)" and d="?dest" and t="?title" and k="[]" and b="finished w" and n=n] cap by simp
  have b: "derives n (wrap_body False) (wrap_at ?dest ?title [] (finished w) (finished [Normal (Mark AnchorClose)])) []
    (wrap_at ?dest ?title [] [] (finished (w @ [Normal (Mark AnchorClose)])))"
    using wrap_body_derives[where img=False and out="[Normal (Mark AnchorClose)]" and d="?dest" and t="?title" and k="[]" and w=w and n=n] cap by simp
  have c: "derives n (wrap_put (Normal (Mark TagEnd))) (wrap_at ?dest ?title [] [] (finished (w @ [Normal (Mark AnchorClose)]))) []
    (wrap_at ?dest ?title [] [] (finished (Normal (Mark TagEnd) # w @ [Normal (Mark AnchorClose)])))"
    by (rule wrap_put_derives) (use cap in simp)
  let ?out = "Normal (Mark TagEnd) # w @ [Normal (Mark AnchorClose)]"
  have e: "derives n wrap_title (wrap_at ?dest ?title [] [] (finished ?out)) []
    (wrap_at ?dest [] [] [] (finished (normal_inks (title_events t) @ ?out)))"
    by (rule wrap_title_derives) (use cap in simp)
  have ev: "length (title_events t) \<le> length (title_text t) + 2" by (rule title_events_length)
  let ?out2 = "normal_inks (title_events t) @ ?out"
  have f: "derives n (wrap_put (Normal (Mark AttrClose))) (wrap_at ?dest [] [] [] (finished ?out2)) []
    (wrap_at ?dest [] [] [] (finished (Normal (Mark AttrClose) # ?out2)))"
    by (rule wrap_put_derives) (use cap ev in \<open>simp add: normal_inks_def\<close>)
  have g: "derives n (route WD WOut wrap_url_cell) (wrap_at ?dest [] [] [] (finished (Normal (Mark AttrClose) # ?out2))) []
    (wrap_at [] [] [] [] (finished (normal_inks (map UrlChar d) @ Normal (Mark AttrClose) # ?out2)))"
    by (rule wrap_url_derives) (use cap ev in \<open>simp add: normal_inks_def\<close>)
  have h: "derives n (wrap_put (Normal (Mark LinkOpen)))
    (wrap_at [] [] [] [] (finished (normal_inks (map UrlChar d) @ Normal (Mark AttrClose) # ?out2))) []
    (wrap_at [] [] [] [] (finished (Normal (Mark LinkOpen) # normal_inks (map UrlChar d) @ Normal (Mark AttrClose) # ?out2)))"
    by (rule wrap_put_derives) (use cap ev in \<open>simp add: normal_inks_def\<close>)
  show ?thesis using derives_seq0[OF a derives_seq0[OF b derives_seq0[OF c derives_seq0[OF e derives_seq0[OF f derives_seq0[OF g h]]]]]] False
    by (simp add: wrap_def link_inks_def normal_inks_def)
next
  case True
  let ?dest = "rev d"
  let ?title = "rev (title_text t)"
  let ?v = "alt_inks w"
  have vl: "length ?v \<le> length w" using plain_word_length[of w] by (simp add: alt_inks_def)
  have ev: "length (title_events t) \<le> length (title_text t) + 2" by (rule title_events_length)
  have a: "derives n (wrap_put (Normal (Mark ImageClose))) (wrap_at ?dest ?title [] (finished w) []) []
    (wrap_at ?dest ?title [] (finished w) (finished [Normal (Mark ImageClose)]))"
    using wrap_put_derives[where out="[]" and x="Normal (Mark ImageClose)" and d="?dest" and t="?title" and k="[]" and b="finished w" and n=n] cap by simp
  have b: "derives n wrap_title (wrap_at ?dest ?title [] (finished w) (finished [Normal (Mark ImageClose)])) []
    (wrap_at ?dest [] [] (finished w) (finished (normal_inks (title_events t) @ [Normal (Mark ImageClose)])))"
    by (rule wrap_title_derives) (use cap in simp)
  let ?out = "normal_inks (title_events t) @ [Normal (Mark ImageClose)]"
  have c: "derives n (wrap_put (Normal (Mark AttrClose))) (wrap_at ?dest [] [] (finished w) (finished ?out)) []
    (wrap_at ?dest [] [] (finished w) (finished (Normal (Mark AttrClose) # ?out)))"
    by (rule wrap_put_derives) (use cap ev in \<open>simp add: normal_inks_def\<close>)
  have e: "derives n (wrap_body True) (wrap_at ?dest [] [] (finished w) (finished (Normal (Mark AttrClose) # ?out))) []
    (wrap_at ?dest [] [] [] (finished (?v @ Normal (Mark AttrClose) # ?out)))"
    using wrap_body_derives[where img=True and out="Normal (Mark AttrClose) # ?out" and d="?dest" and t="[]" and k="[]" and w=w and n=n] cap ev
    by (simp add: normal_inks_def)
  let ?out2 = "?v @ Normal (Mark AttrClose) # ?out"
  have f: "derives n (wrap_put (Normal (Mark AltOpen))) (wrap_at ?dest [] [] [] (finished ?out2)) []
    (wrap_at ?dest [] [] [] (finished (Normal (Mark AltOpen) # ?out2)))"
    by (rule wrap_put_derives) (use cap ev vl in \<open>simp add: normal_inks_def\<close>)
  have g: "derives n (route WD WOut wrap_url_cell) (wrap_at ?dest [] [] [] (finished (Normal (Mark AltOpen) # ?out2))) []
    (wrap_at [] [] [] [] (finished (normal_inks (map UrlChar d) @ Normal (Mark AltOpen) # ?out2)))"
    by (rule wrap_url_derives) (use cap ev vl in \<open>simp add: normal_inks_def\<close>)
  have h: "derives n (wrap_put (Normal (Mark ImageOpen)))
    (wrap_at [] [] [] [] (finished (normal_inks (map UrlChar d) @ Normal (Mark AltOpen) # ?out2))) []
    (wrap_at [] [] [] [] (finished (Normal (Mark ImageOpen) # normal_inks (map UrlChar d) @ Normal (Mark AltOpen) # ?out2)))"
    by (rule wrap_put_derives) (use cap ev vl in \<open>simp add: normal_inks_def\<close>)
  show ?thesis using derives_seq0[OF a derives_seq0[OF b derives_seq0[OF c derives_seq0[OF e derives_seq0[OF f derives_seq0[OF g h]]]]]] True
    by (simp add: wrap_def image_inks_def normal_inks_def)
qed

end