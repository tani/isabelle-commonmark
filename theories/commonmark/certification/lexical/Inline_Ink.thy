theory Inline_Ink
  imports CommonMark_Grammar.Inline_Pieces CommonMark_Attributes.Inline_Attributes
begin

section \<open>Ink and inline event streams\<close>

definition paints :: "references \<Rightarrow> ink list \<Rightarrow> inline list \<Rightarrow> bool" where
  "paints rs w xs \<longleftrightarrow> (\<exists>ps. (pack ps :: unit symbol list) = normal_word w \<and>
     expands rs ps (inline_stream False xs)) \<and> plain_word w = inline_stream True xs"

lemma inline_stream_append [simp]:
  "inline_stream p (xs @ ys) = inline_stream p xs @ inline_stream p ys"
  by (induction xs) simp_all

lemma pack_direct [simp]: "(pack (map Direct es) :: unit symbol list) = map ev es"
  by (induction es) simp_all

lemma paints_nil [simp]: "paints rs [] []"
  by (simp add: paints_def exI[where x="[]"] expands.nil)

lemma paints_append:
  assumes "paints rs w xs" "paints rs v ys"
  shows "paints rs (w @ v) (xs @ ys)"
proof -
  obtain ps qs where h: "pack ps = (normal_word w :: unit symbol list)"
    "expands rs ps (inline_stream False xs)" "pack qs = (normal_word v :: unit symbol list)"
    "expands rs qs (inline_stream False ys)" using assms by (auto simp: paints_def)
  show ?thesis using assms expands_append[OF h(2,4)] h(1,3)
    by (auto simp: paints_def intro!: exI[where x="ps @ qs"])
qed

lemma paints_literal:
  "paints rs (map literal s) [Text s]"
proof -
  have p: "(pack (map (Direct \<circ> Glyph) s) :: unit symbol list) = normal_word (map literal s)"
    by (induction s) simp_all
  have e: "expands rs (map (Direct \<circ> Glyph) s) (map Glyph s)"
    by (induction s) (simp_all add: expands.direct expands.nil)
  have q: "plain_word (map literal s) = map Glyph s" by (induction s) simp_all
  show ?thesis using p e q by (auto simp: paints_def intro!: exI[where x="map (Direct \<circ> Glyph) s"])
qed

lemma paints_replicate:
  "paints rs (replicate n (literal c)) [Text (replicate n c)]"
  using paints_literal[of rs "replicate n c"] by simp

lemma paints_wrapped:
  assumes "paints rs w xs"
  shows "(\<exists>ps. (pack ps :: unit symbol list) = normal_word (Normal a # w @ [Normal b]) \<and>
    expands rs ps (a # inline_stream False xs @ [b])) \<and>
    plain_word (Normal a # w @ [Normal b]) = inline_stream True xs"
proof -
  obtain ps where p: "pack ps = (normal_word w :: unit symbol list)"
    "expands rs ps (inline_stream False xs)" using assms by (auto simp: paints_def)
  have e: "expands rs (Direct a # ps @ [Direct b]) (a # inline_stream False xs @ [b])"
    by (intro expands.direct expands_append p(2) expands.nil)
  show ?thesis using assms p e by (auto simp: paints_def intro!: exI[where x="Direct a # ps @ [Direct b]"])
qed

lemma paints_emphasis:
  "paints rs w xs \<Longrightarrow> paints rs (Normal (Mark EmOpen) # w @ [Normal (Mark EmClose)]) [Emphasis xs]"
  using paints_wrapped[of rs w xs "Mark EmOpen" "Mark EmClose"] by (simp add: paints_def)

lemma paints_strong:
  "paints rs w xs \<Longrightarrow> paints rs (Normal (Mark StrongOpen) # w @ [Normal (Mark StrongClose)]) [Strong xs]"
  using paints_wrapped[of rs w xs "Mark StrongOpen" "Mark StrongClose"] by (simp add: paints_def)
lemma inline_stream_cons_merge:
  "inline_stream p (cvi_cons x xs) = inline_events p x @ inline_stream p xs"
  by (cases x; cases xs; auto simp: cvi_cons_def split: inline.splits)

lemma inline_merge_stream_all:
  "(\<forall>p. inline_events p (cvi_merge x) = inline_events p x) \<and>
   (\<forall>p. inline_stream p (cvi_merges xs) = inline_stream p xs)"
  by (rule cvi_merge_cvi_merges.induct) (simp_all add: inline_stream_cons_merge)

lemmas inline_merge_stream = inline_merge_stream_all[THEN conjunct1, rule_format]
  inline_merge_stream_all[THEN conjunct2, rule_format]

lemma paints_merges:
  "paints rs w xs \<Longrightarrow> paints rs w (cvi_merges xs)"
  by (simp add: paints_def inline_merge_stream)

subsection \<open>Semantic ink wrappers\<close>

definition normal_inks :: "event list \<Rightarrow> ink list" where
  "normal_inks es = map Normal es"

definition alt_inks :: "ink list \<Rightarrow> ink list" where
  "alt_inks w = map (\<lambda>e. Dual e e) (plain_word w)"

definition link_inks :: "source \<Rightarrow> source option \<Rightarrow> ink list \<Rightarrow> ink list" where
  "link_inks d t w = normal_inks ([Mark LinkOpen] @ map UrlChar d @ [Mark AttrClose] @
    title_events t @ [Mark TagEnd]) @ w @ normal_inks [Mark AnchorClose]"

definition image_inks :: "source \<Rightarrow> source option \<Rightarrow> ink list \<Rightarrow> ink list" where
  "image_inks d t w = normal_inks ([Mark ImageOpen] @ map UrlChar d @ [Mark AltOpen]) @
    alt_inks w @ normal_inks ([Mark AttrClose] @ title_events t @ [Mark ImageClose])"

definition cite_key_inks :: "source \<Rightarrow> ink list" where
  "cite_key_inks k = map (Citation \<circ> KeyChar) (rev k) @ [Citation KeyEnd]"

definition cite_link_inks :: "source \<Rightarrow> ink list \<Rightarrow> ink list" where
  "cite_link_inks k w = [Normal (Mark LinkOpen)] @ cite_key_inks k @
    [Normal (Mark AttrClose), Citation RefEnd, Normal (Mark TagEnd)] @ w @
    [Normal (Mark AnchorClose)]"

definition cite_image_inks :: "source \<Rightarrow> ink list \<Rightarrow> ink list" where
  "cite_image_inks k w = [Normal (Mark ImageOpen)] @ cite_key_inks k @
    [Normal (Mark AltOpen)] @ alt_inks w @
    [Normal (Mark AttrClose), Citation RefEnd, Normal (Mark ImageClose)]"

lemma normal_inks_projections [simp]:
  "normal_word (normal_inks es) = map ev es"
  "plain_word (normal_inks es) = []"
  by (induction es; simp_all add: normal_inks_def)+

lemma dual_inks_projections [simp]:
  "normal_word (map (\<lambda>e. Dual e e) es) = map ev es"
  "plain_word (map (\<lambda>e. Dual e e) es) = es"
  by (induction es; simp_all)+

lemma alt_inks_projections [simp]:
  "normal_word (alt_inks w) = map ev (plain_word w)"
  "plain_word (alt_inks w) = plain_word w"
  by (simp_all only: alt_inks_def dual_inks_projections)

lemma cite_key_inks_projections [simp]:
  "normal_word (cite_key_inks k) = map (sym \<circ> KeyChar) (rev k) @ [sym KeyEnd]"
  "plain_word (cite_key_inks k) = []"
  unfolding cite_key_inks_def by (induction "rev k") (simp_all add: comp_def)

lemma pack_direct_map [simp]:
  "(pack (map (Direct \<circ> f) xs) :: unit symbol list) = map (ev \<circ> f) xs"
  by (induction xs) simp_all

lemma paints_link:
  assumes "paints rs w xs"
  shows "paints rs (link_inks d t w) [Link (Target d t) xs]"
proof -
  let ?pre = "[Mark LinkOpen] @ map UrlChar d @ [Mark AttrClose] @ title_events t @ [Mark TagEnd]"
  let ?post = "[Mark AnchorClose]"
  obtain ps where p: "pack ps = (normal_word w :: unit symbol list)"
    "expands rs ps (inline_stream False xs)" using assms by (auto simp: paints_def)
  have e: "expands rs (map Direct ?pre @ ps @ map Direct ?post)
      (?pre @ inline_stream False xs @ ?post)"
    by (intro expands_append expands_direct p(2))
  show ?thesis using assms p e
    by (auto simp: paints_def link_inks_def intro!: exI[where x="map Direct ?pre @ ps @ map Direct ?post"])
qed

lemma paints_image:
  assumes "paints rs w xs"
  shows "paints rs (image_inks d t w) [Image (Target d t) xs]"
proof -
  let ?es = "[Mark ImageOpen] @ map UrlChar d @ [Mark AltOpen] @ plain_word w @
    [Mark AttrClose] @ title_events t @ [Mark ImageClose]"
  have p: "(pack (map Direct ?es) :: unit symbol list) = normal_word (image_inks d t w)"
    by (simp add: image_inks_def)
  have e: "expands rs (map Direct ?es) ?es" by (rule expands_direct)
  show ?thesis using assms p e
    by (auto simp: paints_def image_inks_def intro!: exI[where x="map Direct ?es"])
qed

lemma paints_cite_link:
  assumes body: "paints rs w xs"
    and found: "ref_seek k rs = Some (ref_payload (Target d t) @ tail)"
  shows "paints rs (cite_link_inks k w) [Link (Target d t) xs]"
proof -
  obtain ps where p: "pack ps = (normal_word w :: unit symbol list)"
    "expands rs ps (inline_stream False xs)" using body by (auto simp: paints_def)
  let ?post = "Direct (Mark TagEnd) # ps @ [Direct (Mark AnchorClose)]"
  have post: "expands rs ?post (Mark TagEnd # inline_stream False xs @ [Mark AnchorClose])"
    by (intro expands.direct expands_append p(2) expands.nil)
  have e: "expands rs (Direct (Mark LinkOpen) # Cite k [Mark AttrClose] # ?post)
    (Mark LinkOpen # map UrlChar d @ [Mark AttrClose] @ title_events t @
      Mark TagEnd # inline_stream False xs @ [Mark AnchorClose])"
    by (intro expands.direct expands.cite[OF found post])
  have pk: "(pack (Direct (Mark LinkOpen) # Cite k [Mark AttrClose] # ?post) :: unit symbol list) =
    normal_word (cite_link_inks k w)"
    using p(1) by (simp add: cite_link_inks_def rev_map)
  show ?thesis using body pk e
    by (auto simp: paints_def cite_link_inks_def intro!: exI[where x="Direct (Mark LinkOpen) # Cite k [Mark AttrClose] # ?post"])
qed

lemma paints_cite_image:
  assumes body: "paints rs w xs"
    and found: "ref_seek k rs = Some (ref_payload (Target d t) @ tail)"
  shows "paints rs (cite_image_inks k w) [Image (Target d t) xs]"
proof -
  let ?gap = "[Mark AltOpen] @ plain_word w @ [Mark AttrClose]"
  let ?ps = "[Direct (Mark ImageOpen), Cite k ?gap, Direct (Mark ImageClose)]"
  have e: "expands rs ?ps (Mark ImageOpen # map UrlChar d @ ?gap @ title_events t @ [Mark ImageClose])"
    by (intro expands.direct expands.cite[OF found] expands.nil)
  have pk: "(pack ?ps :: unit symbol list) = normal_word (cite_image_inks k w)"
    by (simp add: cite_image_inks_def rev_map)
  show ?thesis using body pk e
    by (auto simp: paints_def cite_image_inks_def intro!: exI[where x="?ps"])
qed

lemma paints_replicate_words:
  "paints rs w xs \<Longrightarrow> paints rs (concat (replicate n w)) (concat (replicate n xs))"
  by (induction n) (simp_all add: paints_append)

lemma title_events_empty [simp]:
  "title_events None = []" "title_events (Some []) = []"
  by (simp_all add: title_events_def)

lemma link_inks_projections:
  "normal_word (link_inks d t w) = map ev ([Mark LinkOpen] @ map UrlChar d @
    [Mark AttrClose] @ title_events t @ [Mark TagEnd]) @ normal_word w @ [ev (Mark AnchorClose)]"
  "plain_word (link_inks d t w) = plain_word w"
  by (simp_all add: link_inks_def)

lemma image_inks_projections:
  "normal_word (image_inks d t w) = map ev ([Mark ImageOpen] @ map UrlChar d @ [Mark AltOpen] @
    plain_word w @ [Mark AttrClose] @ title_events t @ [Mark ImageClose])"
  "plain_word (image_inks d t w) = plain_word w"
  by (simp_all add: image_inks_def)

lemma cite_link_inks_projections:
  "normal_word (cite_link_inks k w) = [ev (Mark LinkOpen)] @
    map (sym \<circ> KeyChar) (rev k) @ [sym KeyEnd, ev (Mark AttrClose), sym RefEnd, ev (Mark TagEnd)] @
    normal_word w @ [ev (Mark AnchorClose)]"
  "plain_word (cite_link_inks k w) = plain_word w"
  by (simp_all add: cite_link_inks_def)

lemma cite_image_inks_projections:
  "normal_word (cite_image_inks k w) = [ev (Mark ImageOpen)] @
    map (sym \<circ> KeyChar) (rev k) @ [sym KeyEnd, ev (Mark AltOpen)] @ map ev (plain_word w) @
    [ev (Mark AttrClose), sym RefEnd, ev (Mark ImageClose)]"
  "plain_word (cite_image_inks k w) = plain_word w"
  by (simp_all add: cite_image_inks_def)

end
