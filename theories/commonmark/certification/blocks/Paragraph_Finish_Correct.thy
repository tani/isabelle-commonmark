theory Paragraph_Finish_Correct
  imports CommonMark_Grammar.Paragraph_Finish CommonMark_Frames.Block_Bank_Representation
begin


lemma bk_definitions_derives:
  assumes inp: "s BkText = map BkChar xs" and arc: "s BkDefs = map BkRef rs"
    and clean: "\<And>i. i \<in> set [BkA,BkB,BkC,BkD,BkE,BkF,BkG,BkH,BkI] \<Longrightarrow> s i = []"
    and rd: "read_defs xs = (ds,r)" and big: "2997 \<le> n"
    and src: "length xs \<le> n" and cap: "length rs + length (ref_tape ds) \<le> n"
  shows "derives n (relocate bk_def_lane bk_def_enc bk_def_dec definitions) s []
    (s(BkText := map BkChar r, BkDefs := map BkRef (rev (ref_tape ds) @ rs)))"
proof -
  let ?u = "s(BkText := map BkChar r, BkDefs := map BkRef (rev (ref_tape ds) @ rs))"
  have pre: "s (bk_def_lane i) = map bk_def_enc (def_start xs rs i)" for i
  proof (cases i)
    case (Inl a)
    then show ?thesis using inp clean by (cases a) (simp_all add: def_at_def mount_def tl_at_def)
  next
    case (Inr a)
    then show ?thesis using arc by (cases a) (simp add: def_at_def mount_def)
  qed
  have post: "?u (bk_def_lane i) = map bk_def_enc (def_start r (rev (ref_tape ds) @ rs) i)" for i
  proof (cases i)
    case (Inl a)
    then show ?thesis using clean by (cases a) (simp_all add: def_at_def mount_def tl_at_def)
  next
    case (Inr a)
    then show ?thesis by (cases a) (simp add: def_at_def mount_def)
  qed
  have frame: "?u j = s j" if "\<And>i. j \<noteq> bk_def_lane i" for j
    using that[of "Inl TlSrc"] that[of "Inr ()"] by simp
  show ?thesis
    by (rule relocate_shared[OF bk_def_lane_inj bk_def_inverse definitions_derives[OF rd big src cap] pre post frame])
qed


lemma bk_para_emit_derives:
  assumes row: "s BkText = map BkChar xs" and frame: "s BkFrames = bk_sums (f#fs)"
    and cap: "length (s BkTree) + length xs + 2 \<le> n" and depth: "length fs < n"
  shows "derives n (Store BkTree (BkBeam (bk_para_start h)) ;;
       route BkText BkTree (\<lambda>x. [BkBeam (BSource (bk_char x))]) ;;
       Store BkTree (BkBeam (bk_para_end h)) ;; bk.add_top BkFrames) s []
    (s(BkText := [], BkTree := BkBeam (bk_para_end h) #
       rev (map (BkBeam \<circ> BSource) xs) @ BkBeam (bk_para_start h) # s BkTree,
       BkFrames := bk_sums (bc_add b f # fs)))"
proof -
  let ?a = "s(BkTree := BkBeam (bk_para_start h) # s BkTree)"
  let ?b = "?a(BkText := [], BkTree := rev (map (BkBeam \<circ> BSource) xs) @ ?a BkTree)"
  let ?c = "?b(BkTree := BkBeam (bk_para_end h) # ?b BkTree)"
  have a: "derives n (Store BkTree (BkBeam (bk_para_start h))) s [] ?a"
    using cap by (intro derives.put) simp
  have route: "derives n (route BkText BkTree (\<lambda>x. [BkBeam (BSource (bk_char x))])) ?a [] ?b"
    using route_derives[where s="?a" and src=BkText and dst=BkTree and n=n
      and f="\<lambda>x. [BkBeam (BSource (bk_char x))]"] row cap
    by (simp add: concat_singletons o_def)
  have c: "derives n (Store BkTree (BkBeam (bk_para_end h))) ?b [] ?c"
    using cap by (intro derives.put) simp
  have d: "derives n (bk.add_top BkFrames) ?c [] (?c(BkFrames := bk_sums (bc_add b f # fs)))"
    using bk.add_top_derives[where s="?c" and A=BkFrames and x="fr_sum f" and xs="fr_sums fs" and n=n] frame depth
    by (simp add: fr_sums_def fr_sum_add)
  show ?thesis using derives_seq0[OF a derives_seq0[OF route derives_seq0[OF c d]]]
    by (simp add: fun_upd_twist)
qed


lemma bk_para_beams:
  "BkBeam (bk_para_end (map_option scalar_of h)) #
      rev (map (BkBeam \<circ> BSource) r) @ [BkBeam (bk_para_start (map_option scalar_of h))] =
   map BkBeam (rev (beams (case h of None \<Rightarrow> Paragraph r | Some m \<Rightarrow> Heading m r)))"
  by (cases h) (simp_all add: rev_map comp_def)

lemma bk_para_dispatch_derives:
  fixes h :: "nat option"
  assumes row: "s BkText = map BkChar r" and frame: "s BkFrames = bk_sums (f#fs)"
    and tree: "s BkTree = bk_tree (f#fs)"
    and cap: "length (s BkTree) + length r + 2 \<le> n" and depth: "length fs < n"
  defines "b \<equiv> (case h of None \<Rightarrow> Paragraph r | Some m \<Rightarrow> Heading m r)"
  defines "g \<equiv> (if r = [] then f else bc_add b f)"
  shows "derives n (Predict (\<lambda>v. if v BkText = None then Silent
       else if bk_list_frame (v BkFrames) then clear_stack BkText
       else Store BkTree (BkBeam (bk_para_start (map_option scalar_of h))) ;;
         route BkText BkTree (\<lambda>x. [BkBeam (BSource (bk_char x))]) ;;
         Store BkTree (BkBeam (bk_para_end (map_option scalar_of h))) ;;
         bk.add_top BkFrames)) s []
    (s(BkText := [], BkFrames := bk_sums (g#fs), BkTree := bk_tree (g#fs)))"
proof (cases "r = []")
  case True
  have eq: "s(BkText := [], BkFrames := bk_sums (g#fs), BkTree := bk_tree (g#fs)) = s"
    by (rule ext; use row frame tree True in \<open>simp add: g_def\<close>)
  show ?thesis unfolding eq using row True by (intro derives.inspect) (simp add: peek_def derives.skip)
next
  case False
  show ?thesis
  proof (cases f)
    case (BFList k st its gap)
    have eq: "s(BkText := [], BkFrames := bk_sums (g#fs), BkTree := bk_tree (g#fs)) = s(BkText := [])"
      by (rule ext; use frame tree False in \<open>simp add: g_def BFList\<close>)
    have test: "bk_list_frame (peek s BkFrames)" using frame by (simp add: peek_def fr_sums_def BFList)
    show ?thesis unfolding eq using row False test clear_stack_derives[where i=BkText and s=s and n=n]
      by (intro derives.inspect) (simp add: peek_def split: list.splits)
  next
    case (BFDoc ks)
    have emit: "derives n (Store BkTree (BkBeam (bk_para_start (map_option scalar_of h))) ;;
       route BkText BkTree (\<lambda>x. [BkBeam (BSource (bk_char x))]) ;;
       Store BkTree (BkBeam (bk_para_end (map_option scalar_of h))) ;; bk.add_top BkFrames) s []
      (s(BkText := [], BkTree := BkBeam (bk_para_end (map_option scalar_of h)) #
       rev (map (BkBeam \<circ> BSource) r) @ BkBeam (bk_para_start (map_option scalar_of h)) # s BkTree,
       BkFrames := bk_sums (bc_add b f # fs)))"
      by (rule bk_para_emit_derives[OF row frame cap depth])
    have eq: "s(BkText := [], BkFrames := bk_sums (g#fs), BkTree := bk_tree (g#fs)) =
      s(BkText := [], BkTree := BkBeam (bk_para_end (map_option scalar_of h)) #
       rev (map (BkBeam \<circ> BSource) r) @ BkBeam (bk_para_start (map_option scalar_of h)) # s BkTree,
       BkFrames := bk_sums (bc_add b f # fs))"
      by (rule ext; use tree False in \<open>simp add: g_def b_def BFDoc bk_para_beams[symmetric]\<close>)
    show ?thesis unfolding eq using emit row frame False BFDoc
      by (intro derives.inspect) (simp add: peek_def fr_sums_def split: list.splits)
  next
    case (BFQuote ks)
    have emit: "derives n (Store BkTree (BkBeam (bk_para_start (map_option scalar_of h))) ;;
       route BkText BkTree (\<lambda>x. [BkBeam (BSource (bk_char x))]) ;;
       Store BkTree (BkBeam (bk_para_end (map_option scalar_of h))) ;; bk.add_top BkFrames) s []
      (s(BkText := [], BkTree := BkBeam (bk_para_end (map_option scalar_of h)) #
       rev (map (BkBeam \<circ> BSource) r) @ BkBeam (bk_para_start (map_option scalar_of h)) # s BkTree,
       BkFrames := bk_sums (bc_add b f # fs)))"
      by (rule bk_para_emit_derives[OF row frame cap depth])
    have eq: "s(BkText := [], BkFrames := bk_sums (g#fs), BkTree := bk_tree (g#fs)) =
      s(BkText := [], BkTree := BkBeam (bk_para_end (map_option scalar_of h)) #
       rev (map (BkBeam \<circ> BSource) r) @ BkBeam (bk_para_start (map_option scalar_of h)) # s BkTree,
       BkFrames := bk_sums (bc_add b f # fs))"
      by (rule ext; use tree False in \<open>simp add: g_def b_def BFQuote bk_para_beams[symmetric]\<close>)
    show ?thesis unfolding eq using emit row frame False BFQuote
      by (intro derives.inspect) (simp add: peek_def fr_sums_def split: list.splits)
  next
    case (BFItem k ks gap)
    have emit: "derives n (Store BkTree (BkBeam (bk_para_start (map_option scalar_of h))) ;;
       route BkText BkTree (\<lambda>x. [BkBeam (BSource (bk_char x))]) ;;
       Store BkTree (BkBeam (bk_para_end (map_option scalar_of h))) ;; bk.add_top BkFrames) s []
      (s(BkText := [], BkTree := BkBeam (bk_para_end (map_option scalar_of h)) #
       rev (map (BkBeam \<circ> BSource) r) @ BkBeam (bk_para_start (map_option scalar_of h)) # s BkTree,
       BkFrames := bk_sums (bc_add b f # fs)))"
      by (rule bk_para_emit_derives[OF row frame cap depth])
    have eq: "s(BkText := [], BkFrames := bk_sums (g#fs), BkTree := bk_tree (g#fs)) =
      s(BkText := [], BkTree := BkBeam (bk_para_end (map_option scalar_of h)) #
       rev (map (BkBeam \<circ> BSource) r) @ BkBeam (bk_para_start (map_option scalar_of h)) # s BkTree,
       BkFrames := bk_sums (bc_add b f # fs))"
      by (rule ext; use tree False in \<open>simp add: g_def b_def BFItem bk_para_beams[symmetric]\<close>)
    show ?thesis unfolding eq using emit row frame False BFItem
      by (intro derives.inspect) (simp add: peek_def fr_sums_def split: list.splits)
  qed
qed
lemma bk_ref_tape_bound: "length (ref_tape rs) \<le> 2 * reference_weight rs"
  unfolding ref_tape_def reference_weight_def def_cost_def
  by (induction rs) (auto simp: ref_entry_def split: prod.splits target.splits option.splits)




lemma bk_para_capacities:
  assumes cap: "64 * (config_weight (BCfg (f#fs) (BLPara ls) rf) + 1) \<le> n"
    and rd: "read_defs (bc_ptext ls) = (ds,r)"
  shows "line_budget ls \<le> n" "length (bc_ptext ls) \<le> n"
    "length (rev (ref_tape (rev rf))) + length (ref_tape ds) \<le> n"
    "length (bk_tree (f#fs)) + length r + 2 \<le> n"
proof -
  have p: "length (bc_ptext ls) \<le> line_budget ls" by (rule bc_ptext_length)
  have d: "4 * length r + reference_weight ds \<le> 4 * length (bc_ptext ls)"
    by (rule read_defs_weight[OF rd])
  have a: "length (ref_tape ds) \<le> 2 * reference_weight ds" by (rule bk_ref_tape_bound)
  have b: "length (ref_tape (rev rf)) \<le> 2 * reference_weight rf"
    using bk_ref_tape_bound[of "rev rf"] by simp
  have c: "length (frame_beams (f#fs)) \<le> 7 * frames_weight (f#fs)"
    by (rule frame_beams_budget)
  show "line_budget ls \<le> n" "length (bc_ptext ls) \<le> n"
    "length (rev (ref_tape (rev rf))) + length (ref_tape ds) \<le> n"
    "length (bk_tree (f#fs)) + length r + 2 \<le> n"
    using cap p d a b c by (simp_all add: config_weight_def; linarith)+
qed

lemma bk_ref_tape_append [simp]: "ref_tape (a @ b) = ref_tape a @ ref_tape b"
  by (simp add: ref_tape_def)

theorem bk_para_finish_derives:
  fixes h :: "nat option"
  assumes clean: "bk_clean s" and big: "2997 \<le> n"
    and cap: "64 * (config_weight (BCfg (f#fs) (BLPara ls) rf) + 1) \<le> n"
    and depth: "length (f#fs) \<le> n"
    and rd: "read_defs (bc_ptext ls) = (ds,r)"
  shows "derives n (bk_para_finish (map_option scalar_of h))
    (bk_cfg s (BCfg (f#fs) (BLPara ls) rf)) []
    (bk_cfg s (BCfg ((if r=[] then f else bc_add (case h of None \<Rightarrow> Paragraph r | Some m \<Rightarrow> Heading m r) f)#fs)
       BLNone (rev ds@rf)))"
proof -
  let ?g = "if r=[] then f else bc_add (case h of None \<Rightarrow> Paragraph r | Some m \<Rightarrow> Heading m r) f"
  let ?s = "bk_cfg s (BCfg (f#fs) (BLPara ls) rf)"
  let ?a = "?s(BkBody := [], BkText := map BkChar (bc_ptext ls))"
  let ?rs = "rev (ref_tape (rev rf))"
  let ?b = "?a(BkText := map BkChar r, BkDefs := map BkRef (rev (ref_tape ds) @ ?rs))"
  let ?c = "?b(BkKind := [])"
  have caps: "line_budget ls \<le> n" "length (bc_ptext ls) \<le> n"
    "length ?rs + length (ref_tape ds) \<le> n" "length (bk_tree (f#fs)) + length r + 2 \<le> n"
    using bk_para_capacities[OF cap rd] by simp_all
  have first: "derives n (finish_para BkBody BkText (\<lambda>x. horizontal (bk_char x))) ?s [] ?a"
    by (rule finish_bc_para[where enc=BkChar and dec=bk_char])
       (use clean caps(1) in \<open>simp_all add: bk_cfg_def bk_leaf_def bk_base_def bk_clean_rows\<close>)
  have second: "derives n (relocate bk_def_lane bk_def_enc bk_def_dec definitions) ?a [] ?b"
    by (rule bk_definitions_derives[where xs="bc_ptext ls" and rs="?rs" and ds=ds and r=r])
       (use clean rd big caps in \<open>auto simp: bk_cfg_def bk_leaf_def bk_base_def bk_clean_def\<close>)
  have third: "derives n (Discard BkKind) ?b [] ?c"
    by (rule scalar_toss[where a="BkLeaf PlainLine" and xs="[]"])
       (simp add: bk_cfg_def bk_leaf_def bk_base_def)
  have row: "?c BkText = map BkChar r" by simp
  have frames: "?c BkFrames = bk_sums (f#fs)" by (simp add: bk_cfg_def bk_leaf_def bk_base_def)
  have tree: "?c BkTree = bk_tree (f#fs)" by (simp add: bk_cfg_def bk_leaf_def bk_base_def)
  have fourth: "derives n (Predict (\<lambda>v. if v BkText = None then Silent
       else if bk_list_frame (v BkFrames) then clear_stack BkText
       else Store BkTree (BkBeam (bk_para_start (map_option scalar_of h))) ;;
         route BkText BkTree (\<lambda>x. [BkBeam (BSource (bk_char x))]) ;;
         Store BkTree (BkBeam (bk_para_end (map_option scalar_of h))) ;;
         bk.add_top BkFrames)) ?c []
     (?c(BkText := [], BkFrames := bk_sums (?g#fs), BkTree := bk_tree (?g#fs)))"
    by (rule bk_para_dispatch_derives[where h=h]) (use row frames tree caps depth in simp_all)
  have eq: "?c(BkText := [], BkFrames := bk_sums (?g#fs), BkTree := bk_tree (?g#fs)) =
    bk_cfg s (BCfg (?g#fs) BLNone (rev ds@rf))"
    by (rule ext; use clean in \<open>simp add: bk_cfg_def bk_leaf_def bk_base_def bk_clean_rows rev_map\<close>)
  show ?thesis unfolding bk_para_finish_def eq[symmetric]
    by (rule derives_seq0[OF first derives_seq0[OF second derives_seq0[OF third fourth]]])
qed
end