theory Leaf_Tag_Apply_Correct
  imports CommonMark_Grammar.Leaf_Tag_Apply CommonMark_Frames.Block_Bank_Representation
begin

lemma bk_apply_fence_derives:
  assumes kind: "s BkKind = []" and run: "s BkRun = []" and info: "s BkInfo = []"
    and scratch: "s BkA = []" and tag: "s BkTag = rev (bk_ink (replicate m c))"
    and line: "s BkLine = bk_ink xs" and cap: "length xs \<le> n" "m \<le> n" "0 < n"
  shows "derives n (bk_apply_term (FenceLine c a)) s []
    (s(BkTag := [], BkRun := bk_ink (replicate m c), BkLine := [],
       BkInfo := bk_ink xs, BkKind := [BkLeaf (FenceLine c a)]))"
proof -
  define u where "u = s(BkTag := [], BkRun := bk_ink (replicate m c))"
  have first: "derives n (drain BkTag BkRun) s [] u"
    using drain_derives[where src=BkTag and dst=BkRun and s=s and n=n] run tag cap
    by (simp add: u_def)
  have second: "derives n (commit_pending BkLine BkA BkInfo) u []
      (u(BkLine := [], BkInfo := bk_ink xs))"
    using commit_pending_derives[where pending=BkLine and scratch=BkA and dst=BkInfo and s=u and n=n] scratch info line cap
    by (simp add: u_def)
  define v where "v = u(BkLine := [], BkInfo := bk_ink xs)"
  have third: "derives n (Store BkKind (BkLeaf (FenceLine c a))) v []
      (v(BkKind := [BkLeaf (FenceLine c a)]))"
    using scalar_put[where s=v and i=BkKind and n=n and a="BkLeaf (FenceLine c a)"] kind cap
    by (simp add: v_def u_def)
  show ?thesis unfolding bk_apply_term_def leaf_tag.case
    using derives_seq0[OF first derives_seq0[OF second[folded v_def] third]]
    by (simp add: u_def v_def)
qed

lemma bk_add_line_derives:
  assumes kind: "s BkKind = []" and body: "s BkBody = []"
    and line: "s BkLine = bk_ink xs" and cap: "length xs + 1 \<le> n"
  shows "derives n (add_leaf_line BkLine BkBody BkChar ;; Store BkKind (BkLeaf tag)) s []
    (s(BkLine := [], BkBody := bk_ink (scalar_of 10 # rev xs), BkKind := [BkLeaf tag]))"
proof -
  define u where "u = s(BkLine := [], BkBody := bk_ink (scalar_of 10 # rev xs))"
  have first: "derives n (add_leaf_line BkLine BkBody BkChar) s [] u"
    using add_leaf_line_derives[where src=BkLine and dst=BkBody and s=s and l=xs and enc=BkChar and n=n]
      body line cap by (simp add: u_def)
  have second: "derives n (Store BkKind (BkLeaf tag)) u [] (u(BkKind := [BkLeaf tag]))"
    using scalar_put[where s=u and i=BkKind and a="BkLeaf tag" and n=n] kind cap
    by (simp add: u_def)
  show ?thesis using derives_seq0[OF first second] by (simp add: u_def)
qed

lemma bk_apply_text_derives:
  assumes cap: "length (bc_rest l) + 1 \<le> n"
  shows "derives n (bk_apply_term PlainLine)
    ((bk_cfg s (BCfg (f#fs) BLNone rf))(BkLine := bk_ink (bc_rest l), BkTag := [])) []
    ((bk_cfg s (bc_term_eff BTText l (BCfg (f#fs) BLNone rf)))(BkLine := [], BkTag := []))"
proof -
  define u where "u = (bk_cfg s (BCfg (f#fs) BLNone rf))(BkLine := bk_ink (bc_rest l), BkTag := [])"
  have run: "derives n (add_leaf_line BkLine BkBody BkChar ;; Store BkKind (BkLeaf PlainLine)) u []
      (u(BkLine := [], BkBody := bk_ink (scalar_of 10 # rev (bc_rest l)), BkKind := [BkLeaf PlainLine]))"
    by (rule bk_add_line_derives) (use cap in \<open>simp_all add: u_def bk_cfg_def bk_leaf_def bk_base_def\<close>)
  have eq: "u(BkLine := [], BkBody := bk_ink (scalar_of 10 # rev (bc_rest l)), BkKind := [BkLeaf PlainLine]) =
      (bk_cfg s (bc_term_eff BTText l (BCfg (f#fs) BLNone rf)))(BkLine := [], BkTag := [])"
    by (rule ext) (simp add: u_def bk_cfg_def bk_leaf_def bk_base_def bc_term_eff_def bc_lines_def bc_lf_def)
  show ?thesis using run[unfolded eq] by (simp only: bk_apply_term_def leaf_tag.case u_def)
qed

lemma bk_apply_fence_cfg:
  assumes clean: "bk_clean s" and cap: "length info \<le> n" "m \<le> n" "0 < n"
  shows "derives n (bk_apply_term (FenceLine c (scalar_of a)))
    ((bk_cfg s (BCfg (f#fs) BLNone rf))(BkLine := bk_ink info, BkTag := bk_ink (rev (replicate m c)))) []
    ((bk_cfg s (bc_term_eff (BTFence c m a info) l (BCfg (f#fs) BLNone rf)))(BkLine := [], BkTag := []))"
proof -
  define u where "u = (bk_cfg s (BCfg (f#fs) BLNone rf))(BkLine := bk_ink info, BkTag := bk_ink (rev (replicate m c)))"
  have run: "derives n (bk_apply_term (FenceLine c (scalar_of a))) u []
    (u(BkTag := [], BkRun := bk_ink (replicate m c), BkLine := [], BkInfo := bk_ink info,
        BkKind := [BkLeaf (FenceLine c (scalar_of a))]))"
    by (rule bk_apply_fence_derives) (use cap clean in \<open>simp_all add: u_def bk_cfg_def bk_leaf_def bk_base_def bk_clean_def rev_map\<close>)
  have eq: "u(BkTag := [], BkRun := bk_ink (replicate m c), BkLine := [], BkInfo := bk_ink info,
        BkKind := [BkLeaf (FenceLine c (scalar_of a))]) =
    (bk_cfg s (bc_term_eff (BTFence c m a info) l (BCfg (f#fs) BLNone rf)))(BkLine := [], BkTag := [])"
    by (rule ext) (simp add: u_def bk_cfg_def bk_leaf_def bk_base_def bc_term_eff_def bc_lines_def)
  show ?thesis using run[unfolded eq] by (simp only: u_def)
qed

lemma bk_wrap_line_derives:
  assumes line: "s BkLine = bk_ink xs"
    and room: "length (s BkTree) + length xs + 2 \<le> n"
  shows "derives n (Store BkTree p ;; route BkLine BkTree (\<lambda>x. [g (bk_char x)]) ;; Store BkTree q) s []
      (s(BkLine := [], BkTree := q # rev (map g xs) @ p # s BkTree))"
proof -
  define u where "u = s(BkTree := p # s BkTree)"
  have a: "derives n (Store BkTree p) s [] u"
    using scalar_put[where s=s and i=BkTree and a=p and n=n] room by (simp add: u_def)
  define v where "v = s(BkLine := [], BkTree := rev (map g xs) @ p # s BkTree)"
  have b: "derives n (route BkLine BkTree (\<lambda>x. [g (bk_char x)])) u [] v"
    using route_derives[where src=BkLine and dst=BkTree and s=u and n=n and f="\<lambda>x. [g (bk_char x)]"]
      room line by (simp add: u_def v_def concat_singletons comp_def rev_map)
  have c: "derives n (Store BkTree q) v [] (v(BkTree := q # v BkTree))"
    by (rule derives.put) (use room in \<open>simp add: v_def\<close>)
  have eq: "v(BkTree := q # v BkTree) = s(BkLine := [], BkTree := q # rev (map g xs) @ p # s BkTree)"
    by (rule ext) (simp add: v_def)
  show ?thesis using derives_seq0[OF a derives_seq0[OF b c]] unfolding eq .
qed

lemma bk_heading_nonlist:
  assumes nonlist: "\<not> list_top (stack_tag f # [])"
    and line: "s BkLine = bk_ink xs" and frames: "s BkFrames = bk_sums (f#fs)"
    and cap: "length (s BkTree) + length xs + 2 \<le> n" "length (f#fs) \<le> n"
  shows "derives n (bk_heading h) s []
    (s(BkLine := [], BkTree := bk_ink [] @ map BkBeam (rev (beams (Heading (point h) xs))) @ s BkTree,
       BkFrames := bk_sums (bc_add (Heading (point h) xs) f # fs)))"
proof -
  define u where "u = s(BkLine := [], BkTree := BkBeam (BHeadEnd h) #
       rev (map (BkBeam \<circ> BSource) xs) @ BkBeam (BHeadStart h) # s BkTree)"
  have a: "derives n (Store BkTree (BkBeam (BHeadStart h)) ;;
      route BkLine BkTree (\<lambda>x. [BkBeam (BSource (bk_char x))]) ;;
      Store BkTree (BkBeam (BHeadEnd h))) s [] u"
    using bk_wrap_line_derives[where s=s and xs=xs and n=n and p="BkBeam (BHeadStart h)"
        and q="BkBeam (BHeadEnd h)" and g="BkBeam \<circ> BSource"] line cap
    by (simp add: u_def comp_def)
  have b: "derives n (bk.add_top BkFrames) u []
      (u(BkFrames := bk_sums (bc_add (Heading (point h) xs) f # fs)))"
    using bk.add_top_derives[where s=u and A=BkFrames and x="fr_sum f" and xs="fr_sums fs" and n=n] frames cap
    by (simp add: u_def fr_sums_def fr_sum_add)
  have eq: "u(BkFrames := bk_sums (bc_add (Heading (point h) xs) f # fs)) =
    s(BkLine := [], BkTree := bk_ink [] @ map BkBeam (rev (beams (Heading (point h) xs))) @ s BkTree,
       BkFrames := bk_sums (bc_add (Heading (point h) xs) f # fs))"
    by (rule ext) (simp add: u_def rev_map comp_def)
  have whole: "derives n ((Store BkTree (BkBeam (BHeadStart h)) ;;
      route BkLine BkTree (\<lambda>x. [BkBeam (BSource (bk_char x))]) ;;
      Store BkTree (BkBeam (BHeadEnd h))) ;; bk.add_top BkFrames) s []
      (s(BkLine := [], BkTree := bk_ink [] @ map BkBeam (rev (beams (Heading (point h) xs))) @ s BkTree,
       BkFrames := bk_sums (bc_add (Heading (point h) xs) f # fs)))"
    using derives_seq0[OF a b] unfolding eq .
  show ?thesis unfolding bk_heading_def bk_discard_top_def
    by (rule derives.inspect) (use whole nonlist frames in \<open>cases f; simp add: peek_def fr_sums_def\<close>)
qed

lemma bk_heading_list:
  assumes top: "list_top (stack_tag f # [])" and frames: "s BkFrames = bk_sums (f#fs)"
  shows "derives n (bk_heading h) s [] (s(BkLine := []))"
proof -
  have clear: "derives n (clear_stack BkLine) s [] (s(BkLine := []))" by (rule clear_stack_derives)
  show ?thesis unfolding bk_heading_def bk_discard_top_def
    by (rule derives.inspect) (use top frames clear in \<open>cases f; simp add: peek_def fr_sums_def\<close>)
qed

lemma bk_apply_heading_cfg:
  assumes cap: "length (frame_beams (f#fs)) + length xs + 2 \<le> n" "length (f#fs) \<le> n"
  shows "derives n (bk_apply_term (AtxLine (scalar_of m)))
    ((bk_cfg s (BCfg (f#fs) BLNone rf))(BkLine := bk_ink xs, BkTag := [])) []
    ((bk_cfg s (bc_term_eff (BTAtx m xs) l (BCfg (f#fs) BLNone rf)))(BkLine := [], BkTag := []))"
proof -
  define u where "u = (bk_cfg s (BCfg (f#fs) BLNone rf))(BkLine := bk_ink xs, BkTag := [])"
  have frames: "u BkFrames = bk_sums (f#fs)" and line: "u BkLine = bk_ink xs"
    by (simp_all add: u_def bk_cfg_def bk_base_def bk_leaf_def)
  show ?thesis
  proof (cases "list_top (stack_tag f # [])")
    case True
    have run: "derives n (bk_heading (scalar_of m)) u [] (u(BkLine := []))"
      by (rule bk_heading_list[where f=f and fs=fs and s=u]) (rule True, rule frames)
    have eq: "u(BkLine := []) = (bk_cfg s (bc_term_eff (BTAtx m xs) l (BCfg (f#fs) BLNone rf)))(BkLine := [], BkTag := [])"
      by (rule ext) (use True in \<open>cases f; simp add: u_def bk_cfg_def bk_base_def bk_leaf_def bc_term_eff_def fr_sums_def\<close>)
    show ?thesis using run[unfolded eq] by (simp only: bk_apply_term_def leaf_tag.case u_def)
  next
    case False
    have room: "length (u BkTree) + length xs + 2 \<le> n" using cap by (simp add: u_def bk_cfg_def bk_base_def bk_leaf_def)
    have run: "derives n (bk_heading (scalar_of m)) u []
      (u(BkLine := [], BkTree := bk_ink [] @ map BkBeam (rev (beams (Heading (point (scalar_of m)) xs))) @ u BkTree,
       BkFrames := bk_sums (bc_add (Heading (point (scalar_of m)) xs) f # fs)))"
      by (rule bk_heading_nonlist[OF False line frames room cap(2)])
    have eq: "u(BkLine := [], BkTree := bk_ink [] @ map BkBeam (rev (beams (Heading (point (scalar_of m)) xs))) @ u BkTree,
       BkFrames := bk_sums (bc_add (Heading (point (scalar_of m)) xs) f # fs)) =
      (bk_cfg s (bc_term_eff (BTAtx m xs) l (BCfg (f#fs) BLNone rf)))(BkLine := [], BkTag := [])"
      by (rule ext) (use add_beams[OF False, of "Heading m xs"] in \<open>simp add: u_def bk_cfg_def bk_base_def bk_leaf_def bc_term_eff_def fr_sums_def fr_sum_add\<close>)
    show ?thesis using run[unfolded eq] by (simp only: bk_apply_term_def leaf_tag.case u_def)
  qed
qed

lemma bk_apply_thematic_cfg:
  assumes cap: "length (frame_beams (f#fs)) + 3 \<le> n" "length (f#fs) \<le> n"
  shows "derives n (bk_apply_term ThematicLine)
    ((bk_cfg s (BCfg (f#fs) BLNone rf))(BkLine := [], BkTag := [])) []
    ((bk_cfg s (bc_term_eff BTThematic l (BCfg (f#fs) BLNone rf)))(BkLine := [], BkTag := []))"
proof -
  define u where "u = (bk_cfg s (BCfg (f#fs) BLNone rf))(BkLine := [], BkTag := [])"
  have frames: "u BkFrames = bk_sums (f#fs)" by (simp add: u_def bk_cfg_def bk_base_def bk_leaf_def)
  show ?thesis
  proof (cases "list_top (stack_tag f # [])")
    case True
    have ue: "u(BkLine := []) = u" by (rule ext) (simp add: u_def)
    have clear: "derives n (clear_stack BkLine) u [] u" using clear_stack_derives[of n BkLine u] by (simp only: ue)
    have run: "derives n bk_thematic u [] u" unfolding bk_thematic_def bk_discard_top_def
      by (rule derives.inspect) (use True frames clear in \<open>cases f; simp add: peek_def fr_sums_def\<close>)
    have eq: "u = (bk_cfg s (bc_term_eff BTThematic l (BCfg (f#fs) BLNone rf)))(BkLine := [], BkTag := [])"
      by (rule ext) (use True in \<open>cases f; simp add: u_def bk_cfg_def bk_base_def bk_leaf_def bc_term_eff_def fr_sums_def\<close>)
    show ?thesis using run eq by (simp only: bk_apply_term_def leaf_tag.case u_def)
  next
    case False
    let ?bs = "map (BkBeam \<circ> BPrint) (block_events (\<lambda>_::source. []) False ThematicBreak)"
    define v where "v = u(BkTree := rev ?bs @ u BkTree)"
    have push: "derives n (pushes BkTree ?bs) u [] v"
      using pushes_derives[where s=u and dst=BkTree and xs="?bs" and n=n] cap
      by (simp add: v_def u_def bk_cfg_def bk_base_def bk_leaf_def)
    have add: "derives n (bk.add_top BkFrames) v [] (v(BkFrames := bk_sums (bc_add ThematicBreak f # fs)))"
      using bk.add_top_derives[where s=v and A=BkFrames and x="fr_sum f" and xs="fr_sums fs" and n=n] frames cap
      by (simp add: v_def fr_sums_def fr_sum_add)
    have eq: "v(BkFrames := bk_sums (bc_add ThematicBreak f # fs)) =
      (bk_cfg s (bc_term_eff BTThematic l (BCfg (f#fs) BLNone rf)))(BkLine := [], BkTag := [])"
      by (rule ext) (use add_beams[OF False, of ThematicBreak] in
        \<open>simp add: v_def u_def bk_cfg_def bk_base_def bk_leaf_def bc_term_eff_def fr_sums_def fr_sum_add comp_def\<close>)
    have whole: "derives n (pushes BkTree ?bs ;; bk.add_top BkFrames) u []
       ((bk_cfg s (bc_term_eff BTThematic l (BCfg (f#fs) BLNone rf)))(BkLine := [], BkTag := []))"
      using derives_seq0[OF push add] unfolding eq .
    have run: "derives n bk_thematic u []
       ((bk_cfg s (bc_term_eff BTThematic l (BCfg (f#fs) BLNone rf)))(BkLine := [], BkTag := []))"
      unfolding bk_thematic_def bk_discard_top_def
      by (rule derives.inspect) (use False frames whole in \<open>cases f; simp add: peek_def fr_sums_def\<close>)
    show ?thesis using run by (simp only: bk_apply_term_def leaf_tag.case u_def)
  qed
qed

lemma bk_apply_indent_cfg:
  assumes clean: "bk_clean s" and cap: "length (snd (bc_skip 4 l)) + 1 \<le> n"
  shows "derives n (bk_apply_term IndentLine)
    ((bk_cfg s (BCfg (f#fs) BLNone rf))(BkLine := bk_ink (snd (bc_skip 4 l)), BkTag := [])) []
    ((bk_cfg s (bc_term_eff BTIndent l (BCfg (f#fs) BLNone rf)))(BkLine := [], BkTag := []))"
proof -
  let ?xs = "snd (bc_skip 4 l)"
  define u where "u = (bk_cfg s (BCfg (f#fs) BLNone rf))(BkLine := bk_ink ?xs, BkTag := [])"
  define v where "v = u(BkLine := [], BkWait := bk_ink (rev (bc_lines (takeWhile bc_blank [?xs]))),
       BkBody := bk_ink (rev (bc_lines (dropWhile bc_blank [?xs]))))"
  have a: "derives n (indent_leaf_line BkLine BkWait BkA BkBody (\<lambda>x. horizontal (bk_char x)) BkChar) u [] v"
    unfolding v_def
    by (rule indent_leaf_line_invariant[where ls="[]" and l="?xs" and enc=BkChar and dec=bk_char])
      (use clean cap in \<open>simp_all add: u_def bk_cfg_def bk_base_def bk_leaf_def bk_clean_def line_budget_def bc_lines_def\<close>)
  have b: "derives n (Store BkKind (BkLeaf IndentLine)) v [] (v(BkKind := [BkLeaf IndentLine]))"
    using scalar_put[where s=v and i=BkKind and a="BkLeaf IndentLine" and n=n] cap
    by (simp add: v_def u_def bk_cfg_def bk_base_def bk_leaf_def)
  have eq: "v(BkKind := [BkLeaf IndentLine]) =
    (bk_cfg s (bc_term_eff BTIndent l (BCfg (f#fs) BLNone rf)))(BkLine := [], BkTag := [])"
    by (rule ext) (simp add: v_def u_def bk_cfg_def bk_base_def bk_leaf_def bc_term_eff_def)
  show ?thesis using derives_seq0[OF a b, unfolded eq]
    by (simp only: bk_apply_term_def leaf_tag.case u_def)
qed

lemma bk_raw_line_cfg:
  assumes cap: "length (frame_beams (f#fs)) + length xs + 3 \<le> n" "length (f#fs) \<le> n"
  shows "derives n bk_raw_line
    ((bk_cfg s (BCfg (f#fs) BLNone rf))(BkLine := bk_ink xs, BkTag := [])) []
    ((bk_cfg s (BCfg (bc_add (RawBlock (bc_lines [xs])) f # fs) BLNone rf))(BkLine := [], BkTag := []))"
proof -
  define u where "u = (bk_cfg s (BCfg (f#fs) BLNone rf))(BkLine := bk_ink xs, BkTag := [])"
  have frames: "u BkFrames = bk_sums (f#fs)" and line: "u BkLine = bk_ink xs"
    by (simp_all add: u_def bk_cfg_def bk_base_def bk_leaf_def)
  show ?thesis
  proof (cases "list_top (stack_tag f # [])")
    case True
    have run: "derives n bk_raw_line u [] (u(BkLine := []))" unfolding bk_raw_line_def bk_discard_top_def
      by (rule derives.inspect) (use True frames clear_stack_derives[of n BkLine u] in \<open>cases f; simp add: peek_def fr_sums_def\<close>)
    have eq: "u(BkLine := []) = (bk_cfg s (BCfg (bc_add (RawBlock (bc_lines [xs])) f # fs) BLNone rf))(BkLine := [], BkTag := [])"
      by (rule ext) (use True in \<open>cases f; simp add: u_def bk_cfg_def bk_base_def bk_leaf_def fr_sums_def\<close>)
    show ?thesis using run[unfolded eq] by (simp only: u_def)
  next
    case False
    let ?g = "BkBeam \<circ> BPrint \<circ> Verbatim"
    let ?fresh = "BkBeam (BPrint FreshLine)"
    define v where "v = u(BkLine := [], BkTree := BkBeam (BPrint (Verbatim (scalar_of 10))) # rev (map ?g xs) @ ?fresh # u BkTree)"
    have room: "length (u BkTree) + length xs + 2 \<le> n" using cap by (simp add: u_def bk_cfg_def bk_base_def bk_leaf_def)
    have a: "derives n (Store BkTree ?fresh ;; route BkLine BkTree (\<lambda>x. [BkBeam (BPrint (Verbatim (bk_char x)))]) ;;
         Store BkTree (BkBeam (BPrint (Verbatim (scalar_of 10))))) u [] v"
      using bk_wrap_line_derives[where s=u and xs=xs and n=n and p="?fresh" and q="BkBeam (BPrint (Verbatim (scalar_of 10)))" and g="?g"] line room
      by (simp add: v_def comp_def)
    define w where "w = v(BkTree := ?fresh # v BkTree)"
    have b: "derives n (Store BkTree ?fresh) v [] w"
      using scalar_put[where s=v and i=BkTree and a="?fresh" and n=n] cap
      by (simp add: w_def v_def u_def bk_cfg_def bk_base_def bk_leaf_def)
    have c: "derives n (bk.add_top BkFrames) w [] (w(BkFrames := bk_sums (bc_add (RawBlock (bc_lines [xs])) f # fs)))"
      using bk.add_top_derives[where s=w and A=BkFrames and x="fr_sum f" and xs="fr_sums fs" and n=n] frames cap
      by (simp add: w_def v_def fr_sums_def fr_sum_add)
    have eq: "w(BkFrames := bk_sums (bc_add (RawBlock (bc_lines [xs])) f # fs)) =
       (bk_cfg s (BCfg (bc_add (RawBlock (bc_lines [xs])) f # fs) BLNone rf))(BkLine := [], BkTag := [])"
      by (rule ext) (use add_beams[OF False, of "RawBlock (bc_lines [xs])"] in
        \<open>simp add: w_def v_def u_def bk_cfg_def bk_base_def bk_leaf_def fr_sums_def fr_sum_add bc_lines_def bc_lf_def comp_def rev_map\<close>)
    have whole: "derives n (((Store BkTree ?fresh ;; route BkLine BkTree (\<lambda>x. [BkBeam (BPrint (Verbatim (bk_char x)))]) ;;
       Store BkTree (BkBeam (BPrint (Verbatim (scalar_of 10))))) ;; Store BkTree ?fresh) ;; bk.add_top BkFrames) u []
       ((bk_cfg s (BCfg (bc_add (RawBlock (bc_lines [xs])) f # fs) BLNone rf))(BkLine := [], BkTag := []))"
      using derives_seq0[OF derives_seq0[OF a b] c] unfolding eq .
    have run: "derives n bk_raw_line u []
       ((bk_cfg s (BCfg (bc_add (RawBlock (bc_lines [xs])) f # fs) BLNone rf))(BkLine := [], BkTag := []))"
      unfolding bk_raw_line_def bk_discard_top_def
      by (rule derives.inspect) (use False frames whole in \<open>cases f; simp add: peek_def fr_sums_def\<close>)
    show ?thesis using run by (simp only: u_def)
  qed
qed

lemma bk_html_open_cfg:
  assumes cap: "length xs + 1 \<le> n"
  shows "derives n (add_leaf_line BkLine BkBody BkChar ;; Store BkKind (BkLeaf (HtmlLine (scalar_of ty))))
    ((bk_cfg s (BCfg (f#fs) BLNone rf))(BkLine := bk_ink xs, BkTag := [])) []
    ((bk_cfg s (BCfg (f#fs) (BLHtml ty [xs]) rf))(BkLine := [], BkTag := []))"
proof -
  define u where "u = (bk_cfg s (BCfg (f#fs) BLNone rf))(BkLine := bk_ink xs, BkTag := [])"
  have run: "derives n (add_leaf_line BkLine BkBody BkChar ;; Store BkKind (BkLeaf (HtmlLine (scalar_of ty)))) u []
    (u(BkLine := [], BkBody := bk_ink (scalar_of 10 # rev xs), BkKind := [BkLeaf (HtmlLine (scalar_of ty))]))"
    by (rule bk_add_line_derives) (use cap in \<open>simp_all add: u_def bk_cfg_def bk_leaf_def bk_base_def\<close>)
  have eq: "u(BkLine := [], BkBody := bk_ink (scalar_of 10 # rev xs), BkKind := [BkLeaf (HtmlLine (scalar_of ty))]) =
    (bk_cfg s (BCfg (f#fs) (BLHtml ty [xs]) rf))(BkLine := [], BkTag := [])"
    by (rule ext) (simp add: u_def bk_cfg_def bk_leaf_def bk_base_def bc_lines_def bc_lf_def)
  show ?thesis using run[unfolded eq] by (simp only: u_def)
qed

lemma bk_apply_html_cfg:
  assumes clean: "bk_clean s" and ty: "1 \<le> ty" "ty \<le> 7"
    and cap: "length (frame_beams (f#fs)) + length (snd l) + 3 \<le> n" "length (f#fs) \<le> n" "0 < n"
  shows "derives n (bk_apply_term (HtmlLine (scalar_of ty)))
    ((bk_cfg s (BCfg (f#fs) BLNone rf))(BkLine := bk_ink (snd l), BkTag := [])) []
    ((bk_cfg s (bc_term_eff (BTHtml ty) l (BCfg (f#fs) BLNone rf)))(BkLine := [], BkTag := []))"
proof -
  define u where "u = (bk_cfg s (BCfg (f#fs) BLNone rf))(BkLine := bk_ink (snd l), BkTag := [])"
  define v where "v = (bk_cfg s (bc_term_eff (BTHtml ty) l (BCfg (f#fs) BLNone rf)))(BkLine := [], BkTag := [])"
  have pt: "point (scalar_of ty) = ty" using ty by (simp add: point_scalar_of scalar_valid_def)
  have op: "derives n (add_leaf_line BkLine BkBody BkChar ;; Store BkKind (BkLeaf (HtmlLine (scalar_of ty)))) u []
      ((bk_cfg s (BCfg (f#fs) (BLHtml ty [snd l]) rf))(BkLine := [], BkTag := []))"
    using bk_html_open_cfg[where xs="snd l" and n=n and s=s and f=f and fs=fs and rf=rf and ty=ty] cap
    by (simp only: u_def)
  have raw: "derives n bk_raw_line u []
      ((bk_cfg s (BCfg (bc_add (RawBlock (bc_lines [snd l])) f # fs) BLNone rf))(BkLine := [], BkTag := []))"
    using bk_raw_line_cfg[where xs="snd l" and n=n and s=s and f=f and fs=fs and rf=rf] cap by (simp only: u_def)
  show ?thesis
  proof (cases "ty \<le> 5")
    case True
    have cont: "derives n (if html_end ty (snd l) then bk_raw_line else
        add_leaf_line BkLine BkBody BkChar ;; Store BkKind (BkLeaf (HtmlLine (scalar_of ty)))) u [] v"
      using op raw True by (simp add: v_def bc_term_eff_def)
    have dec: "map bk_char (u BkLine) = snd l" by (simp add: u_def bk_cfg_def bk_base_def bk_leaf_def comp_def)
    have probe: "derives n (html_end_probe BkLine BkA BkB bk_tick bk_char ty
      (\<lambda>close. if close then bk_raw_line else add_leaf_line BkLine BkBody BkChar ;; Store BkKind (BkLeaf (HtmlLine (scalar_of ty))))) u [] v"
      apply (rule html_end_probe_agreement[where dec=bk_char])
      using clean cap apply (simp_all add: u_def bk_cfg_def bk_base_def bk_leaf_def bk_clean_def)[7]
      using cont dec by simp
    show ?thesis using probe True pt by (simp only: bk_apply_term_def leaf_tag.case if_True u_def v_def)
  next
    case False
    show ?thesis using op False pt by (simp add: bk_apply_term_def bc_term_eff_def u_def)
  qed
qed

theorem bk_apply_term_derives:
  assumes clean: "bk_clean s" and fixed: "2997 \<le> n"
    and room: "64 * (config_weight (BCfg (f#fs) BLNone rf) + length (leaf_payload t l) + 1) \<le> n"
    and run: "length (leaf_run t) \<le> n" and valid: "term_valid t"
    and depth: "length (f#fs) \<le> n"
  shows "derives n (bk_apply_term (leaf_view t))
    ((bk_cfg s (BCfg (f#fs) BLNone rf))(BkLine := bk_ink (leaf_payload t l), BkTag := bk_ink (rev (leaf_run t)))) []
    ((bk_cfg s (bc_term_eff t l (BCfg (f#fs) BLNone rf)))(BkLine := [], BkTag := []))"
proof -
  have beam: "length (frame_beams (f#fs)) \<le> 7 * frames_weight (f#fs)"
    by (rule frame_beams_budget)
  have weight: "64 * (frames_weight (f#fs) + reference_weight rf + length (leaf_payload t l) + 1) \<le> n"
    using room by (simp only: config_weight_def bc_cfg.sel leaf_weight.simps add.right_neutral)
  have weight2: "64 * frames_weight (f#fs) + 64 * reference_weight rf + 64 * length (leaf_payload t l) + 64 \<le> n"
    using weight by (simp only: distrib_left mult_1)
  have lim1: "length (leaf_payload t l) + 1 \<le> n" using weight2 by linarith
  have lim2: "length (frame_beams (f#fs)) + length (leaf_payload t l) + 3 \<le> n" using weight2 beam by linarith
  note lim = lim1 lim2
  have pos: "0 < n" using fixed by simp
  show ?thesis
  proof (cases t)
    case BTNone
    define u where "u = (bk_cfg s (BCfg (f#fs) BLNone rf))(BkLine := [], BkTag := [])"
    have e: "u(BkLine := []) = u" by (rule ext) (simp add: u_def)
    have r: "derives n (clear_stack BkLine) u [] u" using clear_stack_derives[of n BkLine u] by (simp only: e)
    show ?thesis using r by (simp add: BTNone bk_apply_term_def bc_term_eff_def u_def)
  next
    case BTText
    show ?thesis using bk_apply_text_derives[where l=l and n=n and s=s and f=f and fs=fs and rf=rf] lim
      by (simp add: BTText)
  next
    case (BTAtx m body)
    show ?thesis using bk_apply_heading_cfg[where xs=body and n=n and s=s and f=f and fs=fs and rf=rf and m=m and l=l] lim depth
      by (simp add: BTAtx)
  next
    case (BTFence c m a info)
    show ?thesis using bk_apply_fence_cfg[where s=s and n=n and info=info and m=m and c=c and a=a and f=f and fs=fs and rf=rf and l=l] clean lim run pos
      by (simp add: BTFence)
  next
    case (BTHtml ty)
    show ?thesis using bk_apply_html_cfg[where s=s and ty=ty and f=f and fs=fs and rf=rf and l=l and n=n] clean lim depth pos valid
      by (simp add: BTHtml)
  next
    case BTThematic
    show ?thesis using bk_apply_thematic_cfg[where f=f and fs=fs and n=n and s=s and rf=rf and l=l] lim depth
      by (simp add: BTThematic)
  next
    case BTIndent
    show ?thesis using bk_apply_indent_cfg[where s=s and n=n and l=l and f=f and fs=fs and rf=rf] clean lim
      by (simp add: BTIndent)
  qed
qed

end
