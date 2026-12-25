theory Literal_Finish_Correct
  imports CommonMark_Grammar.Literal_Finish CommonMark_Frames.Block_Bank_Representation
begin

lemma bk_literal_body_derives:
  assumes body: "s BkBody = map BkChar (rev xs)" and scratch: "s BkA = []"
    and room: "length (s BkTree) + length xs \<le> n"
  shows "derives n (bk_literal_body ev) s []
    (s(BkBody := [], BkTree := rev (map (BkBeam \<circ> BPrint \<circ> ev) xs) @ s BkTree))"
proof -
  let ?u = "s(BkBody := [], BkA := map BkChar xs)"
  have a: "derives n (drain BkBody BkA) s [] ?u"
    using drain_derives[where src=BkBody and dst=BkA and s=s and n=n] body scratch room
    by (simp add: rev_map)
  have b: "derives n (route BkA BkTree (\<lambda>x. [BkBeam (BPrint (ev (bk_char x)))])) ?u []
    (?u(BkA := [], BkTree := rev (map (BkBeam \<circ> BPrint \<circ> ev) xs) @ s BkTree))"
    using route_derives[where src=BkA and dst=BkTree and s="?u" and n=n
      and f="\<lambda>x. [BkBeam (BPrint (ev (bk_char x)))]"] room
    by (simp add: comp_def)
  have eq: "?u(BkA := [], BkTree := rev (map (BkBeam \<circ> BPrint \<circ> ev) xs) @ s BkTree) =
    s(BkBody := [], BkTree := rev (map (BkBeam \<circ> BPrint \<circ> ev) xs) @ s BkTree)"
    by (rule ext; simp add: scratch)
  show ?thesis unfolding bk_literal_body_def
    using derives_seq0[OF a b] by (simp only: eq)
qed

lemma bk_decode_info_derives:
  assumes input: "s BkInfo = map BkChar xs" and scratch: "s BkA = []"
    and cap: "length xs \<le> n" "length (decode_markup xs) \<le> n"
  shows "derives n (translate BkInfo BkA bk_char BkChar ;; drain BkA BkInfo) s []
    (s(BkInfo := map BkChar (decode_markup xs)))"
proof -
  let ?u = "s(BkInfo := [], BkA := rev (map BkChar (decode_markup xs)))"
  have tr: "derives n (translate BkInfo BkA bk_char BkChar) s [] ?u"
    using translate_derives[where i=BkInfo and j=BkA and raw=BkChar and dec=bk_char
        and enc=BkChar and s=s and xs=xs and n=n] input scratch cap
    by simp
  have dr: "derives n (drain BkA BkInfo) ?u []
      (?u(BkA := [], BkInfo := map BkChar (decode_markup xs)))"
    using drain_derives[where src=BkA and dst=BkInfo and s="?u" and n=n] cap
    by simp
  have eq: "?u(BkA := [], BkInfo := map BkChar (decode_markup xs)) =
      s(BkInfo := map BkChar (decode_markup xs))"
    by (rule ext; simp add: scratch)
  show ?thesis using derives_seq0[OF tr dr] by (simp only: eq)
qed

lemma bk_info_word_derives:
  assumes inp: "s BkInfo = map BkChar xs" and clean: "s BkA = []" "s BkB = []"
    and cap: "length xs \<le> n" "length (s BkTree) + length xs \<le> n"
  shows "derives n bk_info_word s []
    (s(BkInfo := map BkChar (dropWhile (\<lambda>c. \<not> event_blank c) xs),
       BkTree := rev (map (BkBeam \<circ> BPrint \<circ> Glyph) (takeWhile (\<lambda>c. \<not> event_blank c) xs)) @ s BkTree))"
proof -
  let ?w = "takeWhile (\<lambda>c. \<not> event_blank c) xs"
  let ?r = "dropWhile (\<lambda>c. \<not> event_blank c) xs"
  let ?u = "s(BkInfo := map BkChar ?r, BkA := rev (map BkChar ?w))"
  let ?v = "?u(BkA := [], BkB := map BkChar ?w)"
  have len: "length ?w \<le> length xs" by (rule length_takeWhile_le)
  have a: "derives n (scan_while BkInfo BkA (\<lambda>x. \<not> event_blank (bk_char x))) s [] ?u"
    using scan_while_derives[where src=BkInfo and dst=BkA and s=s and n=n
      and p="\<lambda>x. \<not> event_blank (bk_char x)"] inp clean cap
    by (simp add: takeWhile_map dropWhile_map comp_def)
  have b: "derives n (drain BkA BkB) ?u [] ?v"
    using drain_derives[where src=BkA and dst=BkB and s="?u" and n=n] clean cap len
    by simp
  have c: "derives n (route BkB BkTree (\<lambda>x. [BkBeam (BPrint (Glyph (bk_char x)))])) ?v []
    (?v(BkB := [], BkTree := rev (map (BkBeam \<circ> BPrint \<circ> Glyph) ?w) @ s BkTree))"
    using route_derives[where src=BkB and dst=BkTree and s="?v" and n=n
      and f="\<lambda>x. [BkBeam (BPrint (Glyph (bk_char x)))]"] cap len
    by (simp add: comp_def)
  have eq: "?v(BkB := [], BkTree := rev (map (BkBeam \<circ> BPrint \<circ> Glyph) ?w) @ s BkTree) =
    s(BkInfo := map BkChar ?r, BkTree := rev (map (BkBeam \<circ> BPrint \<circ> Glyph) ?w) @ s BkTree)"
    by (rule ext; simp add: clean)
  show ?thesis unfolding bk_info_word_def using derives_seq0[OF a derives_seq0[OF b c]]
    by (simp only: eq)
qed

lemma bk_info_tree_id: "s(BkInfo := [], BkTree := s BkTree) = s(BkInfo := [])"
  by (rule ext; simp)

lemma bk_class_decoded_derives:
  assumes inp: "s BkInfo = map BkChar xs" and clean: "s BkA = []" "s BkB = []"
    and cap: "length (s BkTree) + length xs + 2 \<le> n"
  shows "derives n bk_class_decoded s []
    (s(BkInfo := [], BkTree := rev (map (BkBeam \<circ> BPrint) (class_events xs)) @ s BkTree))"
proof (cases xs)
  case Nil
  have sk: "derives n (Predict (\<lambda>v. case v BkInfo of Some (BkChar c) \<Rightarrow>
      (if event_blank c then Silent else Store BkTree (BkBeam (BPrint (Mark ClassOpen))) ;;
        bk_info_word ;; Store BkTree (BkBeam (BPrint (Mark AttrClose)))) | _ \<Rightarrow> Silent)) s [] s"
    using inp Nil by (intro derives.inspect) (simp add: peek_def derives.skip)
  have cl: "derives n (clear_stack BkInfo) s [] (s(BkInfo := []))" by (rule clear_stack_derives)
  show ?thesis using derives_seq0[OF sk cl] Nil
    by (simp add: bk_class_decoded_def class_events_def bk_info_tree_id)
next
  case (Cons x rest)
  show ?thesis
  proof (cases "event_blank x")
    case True
    have sk: "derives n (Predict (\<lambda>v. case v BkInfo of Some (BkChar c) \<Rightarrow>
      (if event_blank c then Silent else Store BkTree (BkBeam (BPrint (Mark ClassOpen))) ;;
        bk_info_word ;; Store BkTree (BkBeam (BPrint (Mark AttrClose)))) | _ \<Rightarrow> Silent)) s [] s"
      using inp Cons True by (intro derives.inspect) (simp add: peek_def derives.skip)
    have cl: "derives n (clear_stack BkInfo) s [] (s(BkInfo := []))" by (rule clear_stack_derives)
    show ?thesis using derives_seq0[OF sk cl] Cons True
      by (simp add: bk_class_decoded_def class_events_def bk_info_tree_id)
  next
    case False
    let ?w = "takeWhile (\<lambda>c. \<not> event_blank c) xs"
    let ?r = "dropWhile (\<lambda>c. \<not> event_blank c) xs"
    let ?u = "s(BkTree := BkBeam (BPrint (Mark ClassOpen)) # s BkTree)"
    let ?v = "?u(BkInfo := map BkChar ?r,
      BkTree := rev (map (BkBeam \<circ> BPrint \<circ> Glyph) ?w) @ ?u BkTree)"
    let ?z = "?v(BkTree := BkBeam (BPrint (Mark AttrClose)) # ?v BkTree)"
    have lw: "length ?w \<le> length xs" by (rule length_takeWhile_le)
    have p: "derives n (Store BkTree (BkBeam (BPrint (Mark ClassOpen)))) s [] ?u"
      using cap by (intro derives.put) simp
    have w: "derives n bk_info_word ?u [] ?v"
      by (rule bk_info_word_derives) (use inp clean cap in simp_all)
    have q: "derives n (Store BkTree (BkBeam (BPrint (Mark AttrClose)))) ?v [] ?z"
      using cap lw by (intro derives.put) simp
    have ins: "derives n (Predict (\<lambda>v. case v BkInfo of Some (BkChar c) \<Rightarrow>
      (if event_blank c then Silent else Store BkTree (BkBeam (BPrint (Mark ClassOpen))) ;;
        bk_info_word ;; Store BkTree (BkBeam (BPrint (Mark AttrClose)))) | _ \<Rightarrow> Silent)) s [] ?z"
      using derives_seq0[OF p derives_seq0[OF w q]] inp Cons False
      by (intro derives.inspect) (simp add: peek_def)
    have cl: "derives n (clear_stack BkInfo) ?z [] (?z(BkInfo := []))" by (rule clear_stack_derives)
    have ne: "?w \<noteq> []" using Cons False by simp
    have eq: "?z(BkInfo := []) =
      s(BkInfo := [], BkTree := rev (map (BkBeam \<circ> BPrint) (class_events xs)) @ s BkTree)"
      using ne by (cases ?w) (auto simp: class_events_def comp_def fun_eq_iff)
    show ?thesis unfolding bk_class_decoded_def using derives_seq0[OF ins cl] by (simp only: eq)
  qed
qed

lemma bk_class_derives:
  assumes inp: "s BkInfo = map BkChar xs" and clean: "s BkA = []" "s BkB = []"
    and cap: "length (s BkTree) + 2 * length xs + 2 \<le> n"
  shows "derives n bk_class s []
    (s(BkInfo := [], BkTree := rev (map (BkBeam \<circ> BPrint) (class_events (decode_markup xs))) @ s BkTree))"
proof -
  let ?u = "s(BkInfo := map BkChar (decode_markup xs))"
  have b: "length (decode_markup xs) \<le> 2 * length xs" by (rule decode_markup_bound)
  have t: "derives n (translate BkInfo BkA bk_char BkChar ;; drain BkA BkInfo) s [] ?u"
    by (rule bk_decode_info_derives[OF inp clean(1)]) (use cap b in simp_all)
  have d: "derives n bk_class_decoded ?u []
    (?u(BkInfo := [], BkTree := rev (map (BkBeam \<circ> BPrint) (class_events (decode_markup xs))) @ ?u BkTree))"
    by (rule bk_class_decoded_derives) (use clean cap b in simp_all)
  show ?thesis unfolding bk_class_def using derives_seq0[OF t d] by simp
qed

lemma bk_literal_raw_derives:
  assumes body: "s BkBody = map BkChar (rev xs)" and scratch: "s BkA = []"
    and frame: "s BkFrames = bk_sums (f # fs)" and nf: "length fs < n"
    and room: "length (s BkTree) + length xs + 2 \<le> n"
  shows "derives n (bk_literal_emit True False) s []
    (s(BkBody := [], BkTree := rev (map BkBeam (beams (RawBlock xs))) @ s BkTree,
       BkFrames := bk_sums (bc_add (RawBlock xs) f # fs)))"
proof -
  let ?u = "s(BkTree := BkBeam (BPrint FreshLine) # s BkTree)"
  let ?v = "?u(BkBody := [], BkTree := rev (map (BkBeam \<circ> BPrint \<circ> Verbatim) xs) @ ?u BkTree)"
  let ?z = "?v(BkTree := BkBeam (BPrint FreshLine) # ?v BkTree)"
  have p: "derives n (Store BkTree (BkBeam (BPrint FreshLine))) s [] ?u"
    using room by (intro derives.put) simp
  have b: "derives n (bk_literal_body Verbatim) ?u [] ?v"
    by (rule bk_literal_body_derives) (use body scratch room in simp_all)
  have q: "derives n (Store BkTree (BkBeam (BPrint FreshLine))) ?v [] ?z"
    using room by (intro derives.put) simp
  have a: "derives n (bk.add_top BkFrames) ?z []
    (?z(BkFrames := bk_sums (bc_add (RawBlock xs) f # fs)))"
    using bk.add_top_derives[where s="?z" and A=BkFrames and x="fr_sum f" and xs="fr_sums fs" and n=n] frame nf
    by (simp add: fr_sums_def fr_sum_add)
  have eq: "?z(BkFrames := bk_sums (bc_add (RawBlock xs) f # fs)) =
    s(BkBody := [], BkTree := rev (map BkBeam (beams (RawBlock xs))) @ s BkTree,
       BkFrames := bk_sums (bc_add (RawBlock xs) f # fs))"
    by (rule ext; simp add: comp_def)
  show ?thesis unfolding bk_literal_emit_def if_True
    using derives_seq0[OF derives_seq0[OF p derives_seq0[OF b q]] a] by (simp only: eq)
qed

lemma bk_literal_code_derives:
  assumes body: "s BkBody = map BkChar (rev xs)" and info: "s BkInfo = map BkChar infolist"
    and empty: "\<not> fenced \<Longrightarrow> infolist = []" and clean: "s BkA = []" "s BkB = []"
    and frame: "s BkFrames = bk_sums (f # fs)" and nf: "length fs < n"
    and room: "length (s BkTree) + 2 * length infolist + length xs + 7 \<le> n"
  defines "decoded \<equiv> (if fenced then decode_markup infolist else [])"
  shows "derives n (bk_literal_emit False fenced) s []
    (s(BkBody := [], BkInfo := [], BkTree := rev (map BkBeam (beams (CodeBlock decoded xs))) @ s BkTree,
       BkFrames := bk_sums (bc_add (CodeBlock decoded xs) f # fs)))"
proof -
  let ?prefix = "map (BkBeam \<circ> BPrint) [FreshLine, Mark CodeBlockOpen]"
  let ?u = "s(BkTree := rev ?prefix @ s BkTree)"
  let ?cl = "map (BkBeam \<circ> BPrint) (class_events decoded)"
  let ?v = "?u(BkInfo := [], BkTree := rev ?cl @ ?u BkTree)"
  let ?z = "?v(BkTree := BkBeam (BPrint (Mark TagEnd)) # ?v BkTree)"
  let ?w = "?z(BkBody := [], BkTree := rev (map (BkBeam \<circ> BPrint \<circ> Glyph) xs) @ ?z BkTree)"
  let ?end = "map (BkBeam \<circ> BPrint) [Mark CodeBlockClose, Verbatim (scalar_of 10)]"
  let ?t = "?w(BkTree := rev ?end @ ?w BkTree)"
  have dc: "length decoded \<le> 2 * length infolist"
    using decode_markup_bound[of "infolist"] by (simp add: decoded_def)
  have cb: "length (class_events decoded) \<le> length decoded + 2" by (rule beam_class_budget)
  have p: "derives n (pushes BkTree ?prefix) s [] ?u"
    by (rule pushes_derives) (use room in simp)
  have cl: "derives n (if fenced then bk_class else Silent) ?u [] ?v"
  proof (cases fenced)
    case True
    then show ?thesis using bk_class_derives[where s="?u" and xs="infolist" and n=n] info clean room
      by (simp add: decoded_def)
  next
    case False
    have eq: "?v = ?u"
      by (rule ext; use empty[OF False] info False in \<open>simp add: decoded_def class_events_def\<close>)
    show ?thesis using False eq by (simp add: derives.skip)
  qed
  have tag: "derives n (Store BkTree (BkBeam (BPrint (Mark TagEnd)))) ?v [] ?z"
    using room cb dc by (intro derives.put) simp
  have bodyrun: "derives n (bk_literal_body Glyph) ?z [] ?w"
    by (rule bk_literal_body_derives) (use body clean room cb dc in simp_all)
  have ep: "derives n (pushes BkTree ?end) ?w [] ?t"
    by (rule pushes_derives) (use room cb dc in simp)
  have add: "derives n (bk.add_top BkFrames) ?t []
    (?t(BkFrames := bk_sums (bc_add (CodeBlock decoded xs) f # fs)))"
    using bk.add_top_derives[where s="?t" and A=BkFrames and x="fr_sum f" and xs="fr_sums fs" and n=n] frame nf
    by (simp add: fr_sums_def fr_sum_add)
  have eq: "?t(BkFrames := bk_sums (bc_add (CodeBlock decoded xs) f # fs)) =
    s(BkBody := [], BkInfo := [], BkTree := rev (map BkBeam (beams (CodeBlock decoded xs))) @ s BkTree,
       BkFrames := bk_sums (bc_add (CodeBlock decoded xs) f # fs))"
    by (rule ext; simp add: comp_def)
  show ?thesis unfolding bk_literal_emit_def if_False
    using derives_seq0[OF derives_seq0[OF p derives_seq0[OF cl derives_seq0[OF tag derives_seq0[OF bodyrun ep]]]] add]
    by (simp only: eq)
qed
lemma bk_literal_clear_derives:
  "derives n (clear_stack BkKind ;; clear_stack BkBody ;; clear_stack BkWait ;;
    clear_stack BkRun ;; clear_stack BkInfo) s []
    (s(BkKind := [], BkBody := [], BkWait := [], BkRun := [], BkInfo := []))"
proof -
  let ?a = "s(BkKind := [])"
  let ?b = "?a(BkBody := [])"
  let ?c = "?b(BkWait := [])"
  let ?d = "?c(BkRun := [])"
  have a: "derives n (clear_stack BkKind) s [] ?a" by (rule clear_stack_derives)
  have b: "derives n (clear_stack BkBody) ?a [] ?b" by (rule clear_stack_derives)
  have c: "derives n (clear_stack BkWait) ?b [] ?c" by (rule clear_stack_derives)
  have d: "derives n (clear_stack BkRun) ?c [] ?d" by (rule clear_stack_derives)
  have e: "derives n (clear_stack BkInfo) ?d [] (?d(BkInfo := []))" by (rule clear_stack_derives)
  show ?thesis by (rule derives_seq0[OF a derives_seq0[OF b derives_seq0[OF c derives_seq0[OF d e]]]])
qed
fun bk_literal_selected :: "leaf_tag \<Rightarrow> bk_phrase" where
  "bk_literal_selected (FenceLine ch a) = bk_literal_emit False True"
| "bk_literal_selected IndentLine = bk_literal_emit False False"
| "bk_literal_selected (HtmlLine ty) = bk_literal_emit True False"
| "bk_literal_selected _ = Silent"

lemma bk_finish_selected:
  assumes kind: "s BkKind = [BkLeaf tag]" and frames: "s BkFrames = bk_sums (f # fs)"
    and not_list: "\<not> list_top (stack_tag f # ts)"
    and run: "derives n (bk_literal_selected tag) s [] u"
  shows "derives n bk_literal_finish s []
    (u(BkKind := [], BkBody := [], BkWait := [], BkRun := [], BkInfo := []))"
proof -
  have inspect: "derives n (Predict (\<lambda>v. case v BkKind of
    Some (BkLeaf (FenceLine ch a)) \<Rightarrow>
      (case v BkFrames of Some (BkFr (FSList k d st ol nw g)) \<Rightarrow> Silent
       | _ \<Rightarrow> bk_literal_emit False True)
  | Some (BkLeaf IndentLine) \<Rightarrow>
      (case v BkFrames of Some (BkFr (FSList k d st ol nw g)) \<Rightarrow> Silent
       | _ \<Rightarrow> bk_literal_emit False False)
  | Some (BkLeaf (HtmlLine t)) \<Rightarrow>
      (case v BkFrames of Some (BkFr (FSList k d st ol nw g)) \<Rightarrow> Silent
       | _ \<Rightarrow> bk_literal_emit True False)
  | _ \<Rightarrow> Silent)) s [] u"
    using run kind frames not_list
    by (intro derives.inspect; cases f; cases tag; simp_all add: peek_def fr_sums_def)
  show ?thesis unfolding bk_literal_finish_def
    by (rule derives_seq0[OF inspect bk_literal_clear_derives])
qed

lemma bk_finish_list:
  assumes kind: "s BkKind = [BkLeaf tag]"
    and frames: "s BkFrames = BkFr (FSList k d st ol nw g) # more"
  shows "derives n bk_literal_finish s []
    (s(BkKind := [], BkBody := [], BkWait := [], BkRun := [], BkInfo := []))"
proof -
  have inspect: "derives n (Predict (\<lambda>v. case v BkKind of
    Some (BkLeaf (FenceLine ch a)) \<Rightarrow>
      (case v BkFrames of Some (BkFr (FSList k d st ol nw g)) \<Rightarrow> Silent
       | _ \<Rightarrow> bk_literal_emit False True)
  | Some (BkLeaf IndentLine) \<Rightarrow>
      (case v BkFrames of Some (BkFr (FSList k d st ol nw g)) \<Rightarrow> Silent
       | _ \<Rightarrow> bk_literal_emit False False)
  | Some (BkLeaf (HtmlLine t)) \<Rightarrow>
      (case v BkFrames of Some (BkFr (FSList k d st ol nw g)) \<Rightarrow> Silent
       | _ \<Rightarrow> bk_literal_emit True False)
  | _ \<Rightarrow> Silent)) s [] s"
    using kind frames by (intro derives.inspect; cases tag; simp_all add: peek_def derives.skip)
  show ?thesis unfolding bk_literal_finish_def
    by (rule derives_seq0[OF inspect bk_literal_clear_derives])
qed
lemma bk_literal_room:
  assumes "64 * (config_weight (BCfg fs lf rf) + 1) \<le> n"
  shows "length (bk_tree fs) + 2 * length (bk_info lf) + length (bk_body lf) + 7 \<le> n"
proof -
  have tree: "length (bk_tree fs) \<le> 7 * frames_weight fs"
    using frame_beams_budget[of fs] by simp
  have drop: "line_budget (dropWhile bc_blank ls) \<le> line_budget ls" for ls
    by (rule line_budget_dropWhile)
  show ?thesis
  proof (cases lf)
    case (BLIndent ls)
    show ?thesis using assms tree drop[of ls] by (simp add: BLIndent config_weight_def; linarith)
  next
    case (BLPara ls)
    show ?thesis using assms tree by (simp add: BLPara config_weight_def; linarith)
  next
    case (BLFence ch k i info ls)
    show ?thesis using assms tree by (simp add: BLFence config_weight_def; linarith)
  next
    case (BLHtml ty ls)
    show ?thesis using assms tree by (simp add: BLHtml config_weight_def; linarith)
  next
    case BLNone
    show ?thesis using assms tree by (simp add: BLNone config_weight_def; linarith)
  qed
qed
lemma bk_finish_store:
  assumes top: "\<not> list_top (stack_tag f # ts)"
  shows "(bk_cfg s (BCfg (f # fs) lf rf))
    (BkBody := [], BkInfo := [], BkTree := rev (map BkBeam (beams b)) @ bk_tree (f # fs),
     BkFrames := bk_sums (bc_add b f # fs), BkKind := [], BkBody := [], BkWait := [], BkRun := [], BkInfo := []) =
    bk_cfg s (BCfg (bc_add b f # fs) BLNone rf)"
  by (rule ext; use add_beams[OF top, of b] in \<open>simp add: bk_cfg_def bk_leaf_def bk_base_def rev_map\<close>)
lemma bk_literal_finish_nonlist:
  assumes lit: "continue_view lf \<noteq> None" and top: "\<not> list_top (stack_tag f # [])"
    and clean: "bk_clean s" and room: "64 * (config_weight (BCfg (f # fs) lf rf) + 1) \<le> n"
    and nf: "length fs < n"
  shows "derives n bk_literal_finish (bk_cfg s (BCfg (f # fs) lf rf)) []
    (bk_cfg s (bc_close_leaf (BCfg (f # fs) lf rf)))"
proof -
  let ?s = "bk_cfg s (BCfg (f # fs) lf rf)"
  have budget: "length (bk_tree (f # fs)) + 2 * length (bk_info lf) + length (bk_body lf) + 7 \<le> n"
    by (rule bk_literal_room[OF room])
  have frames: "?s BkFrames = bk_sums (f # fs)" by (simp add: bk_cfg_def bk_leaf_def bk_base_def)
  have a: "?s BkA = []" and b: "?s BkB = []"
    using bk_clean_rows[OF clean] by (simp_all add: bk_cfg_def bk_leaf_def bk_base_def)
  show ?thesis
  proof (cases lf)
    case (BLFence ch k i info ls)
    let ?b = "CodeBlock (decode_markup info) (bc_lines ls)"
    let ?u = "?s(BkBody := [], BkInfo := [], BkTree := rev (map BkBeam (beams ?b)) @ bk_tree (f # fs),
      BkFrames := bk_sums (bc_add ?b f # fs))"
    have run: "derives n (bk_literal_selected (FenceLine ch (scalar_of i))) ?s [] ?u"
      using bk_literal_code_derives[where s="?s" and xs="bc_lines ls" and infolist=info and fenced=True and f=f and fs=fs and n=n]
        BLFence budget frames a b nf
      by (simp add: bk_cfg_def bk_leaf_def bk_base_def)
    have kind: "?s BkKind = [BkLeaf (FenceLine ch (scalar_of i))]"
      by (simp add: BLFence bk_cfg_def bk_leaf_def bk_base_def)
    have call: "derives n bk_literal_finish ?s []
      (?u(BkKind := [], BkBody := [], BkWait := [], BkRun := [], BkInfo := []))"
      by (rule bk_finish_selected[OF kind frames top run])
    show ?thesis using call bk_finish_store[OF top, where s=s and fs=fs and lf=lf and rf=rf and b="?b"]
      by (simp add: BLFence bc_close_leaf_def)
  next
    case (BLIndent ls)
    let ?b = "CodeBlock [] (bc_lines (dropWhile bc_blank ls))"
    let ?u = "?s(BkBody := [], BkInfo := [], BkTree := rev (map BkBeam (beams ?b)) @ bk_tree (f # fs),
      BkFrames := bk_sums (bc_add ?b f # fs))"
    have run: "derives n (bk_literal_selected IndentLine) ?s [] ?u"
      using bk_literal_code_derives[where s="?s" and xs="bc_lines (dropWhile bc_blank ls)" and infolist="[]" and fenced=False and f=f and fs=fs and n=n]
        BLIndent budget frames a b nf
      by (simp add: bk_cfg_def bk_leaf_def bk_base_def)
    have kind: "?s BkKind = [BkLeaf IndentLine]"
      by (simp add: BLIndent bk_cfg_def bk_leaf_def bk_base_def)
    have call: "derives n bk_literal_finish ?s []
      (?u(BkKind := [], BkBody := [], BkWait := [], BkRun := [], BkInfo := []))"
      by (rule bk_finish_selected[OF kind frames top run])
    show ?thesis using call bk_finish_store[OF top, where s=s and fs=fs and lf=lf and rf=rf and b="?b"]
      by (simp add: BLIndent bc_close_leaf_def)
  next
    case (BLHtml ty ls)
    let ?b = "RawBlock (bc_lines ls)"
    let ?u = "?s(BkBody := [], BkTree := rev (map BkBeam (beams ?b)) @ bk_tree (f # fs),
      BkFrames := bk_sums (bc_add ?b f # fs))"
    have run: "derives n (bk_literal_selected (HtmlLine (scalar_of ty))) ?s [] ?u"
      using bk_literal_raw_derives[where s="?s" and xs="bc_lines ls" and f=f and fs=fs and n=n]
        BLHtml budget frames a nf
      by (simp add: bk_cfg_def bk_leaf_def bk_base_def)
    have kind: "?s BkKind = [BkLeaf (HtmlLine (scalar_of ty))]"
      by (simp add: BLHtml bk_cfg_def bk_leaf_def bk_base_def)
    have call: "derives n bk_literal_finish ?s []
      (?u(BkKind := [], BkBody := [], BkWait := [], BkRun := [], BkInfo := []))"
      by (rule bk_finish_selected[OF kind frames top run])
    have info: "?s BkInfo = []" by (simp add: BLHtml bk_cfg_def bk_leaf_def bk_base_def)
    show ?thesis using call bk_finish_store[OF top, where s=s and fs=fs and lf=lf and rf=rf and b="?b"] info
      by (simp add: BLHtml bc_close_leaf_def fun_upd_twist)
  qed (use lit in simp_all)
qed
lemma bk_literal_finish_list:
  assumes lit: "continue_view lf \<noteq> None"
  shows "derives n bk_literal_finish (bk_cfg s (BCfg (BFList k st its gap # fs) lf rf)) []
    (bk_cfg s (bc_close_leaf (BCfg (BFList k st its gap # fs) lf rf)))"
proof -
  let ?s = "bk_cfg s (BCfg (BFList k st its gap # fs) lf rf)"
  obtain tag where kind: "?s BkKind = [BkLeaf tag]"
    using lit by (cases lf) (auto simp: bk_cfg_def bk_leaf_def bk_base_def)
  have frames: "?s BkFrames = BkFr (fr_sum (BFList k st its gap)) # bk_sums fs"
    by (simp add: bk_cfg_def bk_leaf_def bk_base_def fr_sums_def)
  have run: "derives n bk_literal_finish ?s []
    (?s(BkKind := [], BkBody := [], BkWait := [], BkRun := [], BkInfo := []))"
    using bk_finish_list[where s="?s" and tag=tag and k="fst (fr_key k)" and d="snd (fr_key k)"
      and st="map_option enc_num st" and ol="list_all (\<lambda>x. \<not> fst (snd x) \<and> \<not> snd (snd x)) (tl its)"
      and nw="case its of [] \<Rightarrow> None | (_, i, t) # _ \<Rightarrow> Some (i,t)" and g=gap and more="bk_sums fs" and n=n]
      kind frames by simp
  have eq: "?s(BkKind := [], BkBody := [], BkWait := [], BkRun := [], BkInfo := []) =
    bk_cfg s (bc_close_leaf (BCfg (BFList k st its gap # fs) lf rf))"
    by (rule ext; cases lf; use lit in \<open>simp_all add: bk_cfg_def bk_leaf_def bk_base_def bc_close_leaf_def\<close>)
  show ?thesis using run by (simp only: eq)
qed

theorem bk_literal_finish_derives:
  assumes "bfs c \<noteq> []" "continue_view (blf c) \<noteq> None" "bk_clean s"
    "2997 \<le> n" "64 * (config_weight c + 1) \<le> n" "length (bk_run (blf c)) \<le> n"
    "length (bfs c) \<le> n"
  shows "derives n bk_literal_finish (bk_cfg s c) [] (bk_cfg s (bc_close_leaf c))"
proof -
  obtain f fs lf rf where c: "c = BCfg (f # fs) lf rf"
    using assms(1) by (cases c; cases "bfs c") auto
  have nf: "length fs < n" using assms(7) by (simp add: c)
  show ?thesis
  proof (cases f)
    case (BFList k st its gap)
    show ?thesis using bk_literal_finish_list[where lf=lf and s=s and k=k and st=st and its=its and gap=gap and fs=fs and rf=rf and n=n]
      assms(2) by (simp add: c BFList)
  next
    case (BFDoc ks)
    show ?thesis using bk_literal_finish_nonlist[where lf=lf and f=f and fs=fs and rf=rf and s=s and n=n]
      assms(2,3,5) nf by (simp add: c BFDoc)
  next
    case (BFQuote ks)
    show ?thesis using bk_literal_finish_nonlist[where lf=lf and f=f and fs=fs and rf=rf and s=s and n=n]
      assms(2,3,5) nf by (simp add: c BFQuote)
  next
    case (BFItem i ks gap)
    show ?thesis using bk_literal_finish_nonlist[where lf=lf and f=f and fs=fs and rf=rf and s=s and n=n]
      assms(2,3,5) nf by (simp add: c BFItem)
  qed
qed

end
