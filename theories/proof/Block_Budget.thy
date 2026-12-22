theory Block_Budget
  imports Convert_Stack CommonMark_Convert.Convert_Normalize Reference_Budget
begin

section \<open>Normalized input budget\<close>

definition line_budget :: "source list \<Rightarrow> nat" where
  "line_budget ls = sum_list (map (\<lambda>l. Suc (length l)) ls)"

lemma line_budget_append [simp]:
  "line_budget (xs @ ys) = line_budget xs + line_budget ys"
  by (simp add: line_budget_def)

lemma line_budget_rev [simp]: "line_budget (rev xs) = line_budget xs"
  by (induction xs) (simp_all add: line_budget_def)

lemma line_budget_cons [simp]:
  "line_budget (l # ls) = Suc (length l) + line_budget ls"
  by (simp add: line_budget_def)

lemma scan_lines_budget:
  "line_budget (scan_lines xs buf acc) \<le>
    length xs + length buf + line_budget acc + 1"
proof (induction xs buf acc rule: scan_lines.induct)
  case (1 buf acc)
  then show ?case by (simp add: scan_lines.simps split: if_splits)
next
  case (2 c cs buf acc)
  have bound: "length (after_cr cs) \<le> length cs" by (rule after_cr_length)
  show ?case using 2 bound
    by (auto simp: scan_lines.simps split: if_splits; arith)
qed

lemma normalize_budget: "line_budget (normalize xs) \<le> length xs + 1"
  using scan_lines_budget[of xs "[]" "[]"]
  by (simp add: normalize_def line_budget_def)

section \<open>Raw outline and reference weights\<close>

fun block_weight :: "source block \<Rightarrow> nat" where
  "block_weight (Paragraph s) = Suc (length s)"
| "block_weight (Heading n s) = Suc (length s)"
| "block_weight ThematicBreak = 1"
| "block_weight (CodeBlock info body) = Suc (length info + length body)"
| "block_weight (RawBlock s) = Suc (length s)"
| "block_weight (BlockQuote bs) = Suc (sum_list (map block_weight bs))"
| "block_weight (ListBlock start tight items) =
     Suc (sum_list (map (\<lambda>bs. Suc (sum_list (map block_weight bs))) items))"

definition outline_weight :: "outline \<Rightarrow> nat" where
  "outline_weight bs = sum_list (map block_weight bs)"

definition reference_weight :: "references \<Rightarrow> nat" where
  "reference_weight rs = sum_list (map (\<lambda>(k, t). Suc (length k +
     length (destination t) + (case link_title t of None \<Rightarrow> 0 | Some s \<Rightarrow> length s))) rs)"

lemma outline_weight_nil [simp]: "outline_weight [] = 0"
  by (simp add: outline_weight_def)

lemma outline_weight_cons [simp]:
  "outline_weight (b # bs) = block_weight b + outline_weight bs"
  by (simp add: outline_weight_def)

lemma outline_weight_append [simp]:
  "outline_weight (as @ bs) = outline_weight as + outline_weight bs"
  by (simp add: outline_weight_def)

lemma outline_weight_rev [simp]: "outline_weight (rev bs) = outline_weight bs"
  by (induction bs) (simp_all add: outline_weight_def)

fun frame_weight :: "bc_frame \<Rightarrow> nat" where
  "frame_weight (BFDoc bs) = outline_weight bs"
| "frame_weight (BFQuote bs) = Suc (outline_weight bs)"
| "frame_weight (BFList key start items gap) =
    Suc (sum_list (map (\<lambda>(bs, i, g). Suc (outline_weight bs)) items))"
| "frame_weight (BFItem need bs gap) =
    Suc (outline_weight (map fst bs))"

definition frames_weight :: "bc_frame list \<Rightarrow> nat" where
  "frames_weight fs = sum_list (map frame_weight fs)"

lemma frames_weight_cons [simp]:
  "frames_weight (f # fs) = frame_weight f + frames_weight fs"
  by (simp add: frames_weight_def)

lemma frame_add_budget:
  "frame_weight (bc_add b f) \<le> block_weight b + frame_weight f"
  by (cases f) (auto simp: outline_weight_def)

lemma frame_mark_weight [simp]: "frame_weight (bc_mark f) = frame_weight f"
  by (cases f) (auto split: list.splits prod.splits if_splits)

lemma frame_gap_weight [simp]: "frame_weight (bc_setgap x f) = frame_weight f"
  by (cases f) simp_all

lemma sum_map_rev_budget [simp]:
  "sum_list (map f (rev xs)) = (sum_list (map f xs) :: nat)"
  by (induction xs) simp_all

lemma frame_pop_budget:
  "frames_weight (bc_pop fs) \<le> frames_weight fs"
proof (cases fs rule: bc_pop.cases)
  case (1 ks g fsa)
  then show ?thesis using frame_add_budget[of "BlockQuote (rev ks)" g]
    by (simp add: frames_weight_def outline_weight_def)
next
  case (2 n ks gp k s its gl fsa)
  then show ?thesis by (simp add: frames_weight_def outline_weight_def)
next
  case (3 k s its gl g fsa)
  have eq: "sum_list (map (\<lambda>bs. Suc (sum_list (map block_weight bs))) (map fst its)) =
    sum_list (map (\<lambda>(bs,i,g). Suc (sum_list (map block_weight bs))) its)"
    by (induction its) (auto split: prod.splits)
  show ?thesis using 3 frame_add_budget[of "ListBlock s (bc_tight its) (rev (map fst its))" g]
    by (simp add: frames_weight_def outline_weight_def eq[unfolded map_map])
qed (auto split: bc_frame.splits)

section \<open>Partial tab capacity\<close>

definition source_capacity :: "source \<Rightarrow> nat" where
  "source_capacity xs = sum_list (map (\<lambda>x. if point x = 9 then 4 else 1) xs)"

lemma source_capacity_nil [simp]: "source_capacity [] = 0"
  by (simp add: source_capacity_def)

lemma source_capacity_cons [simp]:
  "source_capacity (x # xs) = (if point x = 9 then 4 else 1) + source_capacity xs"
  by (simp add: source_capacity_def)

lemma source_capacity_append [simp]:
  "source_capacity (xs @ ys) = source_capacity xs + source_capacity ys"
  by (simp add: source_capacity_def)

lemma source_capacity_length:
  "length xs \<le> source_capacity xs \<and> source_capacity xs \<le> 4 * length xs"
  by (induction xs) auto

lemma source_capacity_spaces [simp]:
  "source_capacity (replicate n bc_sp) = n"
  by (induction n) (simp_all add: bc_sp_def point_scalar_of scalar_valid_def)

lemma bc_skip_capacity:
  "source_capacity (snd (bc_skip n l)) \<le> source_capacity (snd l)"
proof (induction n arbitrary: l)
  case 0
  then show ?case by simp
next
  case (Suc n)
  obtain c xs where l: "l = (c, xs)" by (cases l)
  show ?case
  proof (cases xs)
    case Nil
    then show ?thesis by (simp add: l)
  next
    case (Cons x ys)
    then show ?thesis using Suc.IH[of "(Suc c, ys)"]
      Suc.IH[of "(Suc c, replicate (3 - c mod 4) bc_sp @ ys)"]
      by (auto simp: l; arith)
  qed
qed

section \<open>Open leaf potential\<close>

fun leaf_weight :: "bc_leaf \<Rightarrow> nat" where
  "leaf_weight BLNone = 0"
| "leaf_weight (BLPara ls) = Suc (4 * line_budget ls)"
| "leaf_weight (BLFence ch n i info ls) = Suc (2 * length info + 4 * line_budget ls)"
| "leaf_weight (BLIndent ls) = Suc (4 * line_budget ls)"
| "leaf_weight (BLHtml t ls) = Suc (4 * line_budget ls)"

definition config_weight :: "bc_cfg \<Rightarrow> nat" where
  "config_weight c = frames_weight (bfs c) + leaf_weight (blf c) + reference_weight (brf c)"

lemma bc_lines_fold_length:
  "length (foldl (\<lambda>acc l. l @ bc_lf # acc) acc ls) = length acc + line_budget ls"
  by (induction ls arbitrary: acc) (simp_all add: line_budget_def algebra_simps)

lemma bc_lines_length [simp]: "length (bc_lines ls) = line_budget ls"
  by (simp add: bc_lines_def bc_lines_fold_length)

lemma bc_ptext_length: "length (bc_ptext ls) \<le> line_budget ls"
proof (cases ls)
  case Nil
  then show ?thesis by (simp add: bc_ptext_def line_budget_def)
next
  case (Cons l rest)
  have "length (dropWhile horizontal (rev (foldl (\<lambda>acc x. x @ bc_lf # acc) l rest))) \<le>
      length (foldl (\<lambda>acc x. x @ bc_lf # acc) l rest)"
    by (metis length_dropWhile_le length_rev)
  then show ?thesis by (simp add: Cons bc_ptext_def bc_lines_fold_length)
qed

lemma reference_weight_append [simp]:
  "reference_weight (xs @ ys) = reference_weight xs + reference_weight ys"
  by (simp add: reference_weight_def)

lemma reference_weight_rev [simp]: "reference_weight (rev xs) = reference_weight xs"
  by (simp add: reference_weight_def)

lemma line_budget_dropWhile:
  "line_budget (dropWhile P ls) \<le> line_budget ls"
  by (induction ls) auto

lemma read_defs_weight:
  "read_defs s = (ds, rest) \<Longrightarrow> 4 * length rest + reference_weight ds \<le> 4 * length s"
  using read_defs_partition by (simp add: reference_weight_def)

lemma bc_atx_level:
  "bc_atx xs = Some (n, body) \<Longrightarrow> 1 \<le> n \<and> n \<le> 6"
  by (auto simp: bc_atx_def Let_def split: if_splits)

lemma bc_underline_level:
  "bc_underline xs = Some n \<Longrightarrow> 1 \<le> n \<and> n \<le> 6"
  by (auto simp: bc_underline_def split: if_splits list.splits)

lemma close_para_budget:
  "config_weight (bc_close_leaf (BCfg (f # fs) (BLPara ls) rf)) \<le>
   config_weight (BCfg (f # fs) (BLPara ls) rf)"
proof -
  obtain ds r where dr: "read_defs (bc_ptext ls) = (ds, r)" by (cases "read_defs (bc_ptext ls)") auto
  have d: "4 * length r + reference_weight ds \<le> 4 * length (bc_ptext ls)"
    by (rule read_defs_weight[OF dr])
  have p: "length (bc_ptext ls) \<le> line_budget ls" by (rule bc_ptext_length)
  have a: "frame_weight (bc_add (Paragraph r) f) \<le> Suc (length r) + frame_weight f"
    using frame_add_budget[of "Paragraph r" f] by simp
  show ?thesis using d p a
    by (auto simp: bc_close_leaf_def config_weight_def dr split: if_splits; linarith)
qed

lemma close_fence_budget:
  "config_weight (bc_close_leaf (BCfg (f # fs) (BLFence ch n i info ls) rf)) \<le>
   config_weight (BCfg (f # fs) (BLFence ch n i info ls) rf)"
proof -
  have a: "frame_weight (bc_add (CodeBlock (decode_markup info) (bc_lines ls)) f) \<le>
    Suc (length (decode_markup info) + line_budget ls) + frame_weight f"
    using frame_add_budget[of "CodeBlock (decode_markup info) (bc_lines ls)" f] by simp
  show ?thesis using a decode_markup_bound[of info]
    by (simp add: bc_close_leaf_def config_weight_def; linarith)
qed

lemma close_indent_budget:
  "config_weight (bc_close_leaf (BCfg (f # fs) (BLIndent ls) rf)) \<le>
   config_weight (BCfg (f # fs) (BLIndent ls) rf)"
proof -
  have a: "frame_weight (bc_add (CodeBlock [] (bc_lines (dropWhile bc_blank ls))) f) \<le>
    Suc (line_budget (dropWhile bc_blank ls)) + frame_weight f"
    using frame_add_budget[of "CodeBlock [] (bc_lines (dropWhile bc_blank ls))" f] by simp
  show ?thesis using a line_budget_dropWhile[of bc_blank ls]
    by (simp add: bc_close_leaf_def config_weight_def; linarith)
qed

lemma close_html_budget:
  "config_weight (bc_close_leaf (BCfg (f # fs) (BLHtml t ls) rf)) \<le>
   config_weight (BCfg (f # fs) (BLHtml t ls) rf)"
proof -
  have a: "frame_weight (bc_add (RawBlock (bc_lines ls)) f) \<le>
    Suc (line_budget ls) + frame_weight f"
    using frame_add_budget[of "RawBlock (bc_lines ls)" f] by simp
  show ?thesis using a by (simp add: bc_close_leaf_def config_weight_def; linarith)
qed

lemma bc_close_leaf_budget:
  "config_weight (bc_close_leaf c) \<le> config_weight c"
proof (cases c)
  case (BCfg fs lf rf)
  show ?thesis
  proof (cases fs)
    case Nil
    then show ?thesis by (simp add: BCfg bc_close_leaf_def config_weight_def frames_weight_def)
  next
    case (Cons f rest)
    have none: "config_weight (bc_close_leaf (BCfg (f # rest) BLNone rf)) \<le>
                config_weight (BCfg (f # rest) BLNone rf)"
      by (simp add: bc_close_leaf_def)
    show ?thesis unfolding BCfg Cons
      by (cases lf) (simp_all only: none close_para_budget close_fence_budget close_indent_budget close_html_budget)
  qed
qed

lemma bc_pop_config_budget:
  "config_weight (BCfg (bc_pop fs) BLNone rf) \<le> config_weight (BCfg fs BLNone rf)"
  using frame_pop_budget[of fs] by (simp add: config_weight_def)

lemma bc_close_to_budget:
  "config_weight (bc_close_to n c) \<le> config_weight c"
proof (induction n c rule: bc_close_to.induct)
  case (1 n fs lf rf)
  show ?case
    using 1 bc_pop_config_budget[of fs rf] bc_close_leaf_budget[of "BCfg fs lf rf"]
    by (subst bc_close_to.simps) (cases lf; auto simp del: bc_close_to.simps split: if_splits; linarith)
qed

lemma bc_push_one_budget:
  "frames_weight (case o' of
      BOQuote \<Rightarrow> BFQuote [] # fs
    | BOItem key st need \<Rightarrow> BFItem need [] False #
       (case fs of BFList key' st' its g # fs' \<Rightarrow>
          if key' = key then fs else BFList key st [] False # fs
        | _ \<Rightarrow> BFList key st [] False # fs)) \<le> frames_weight fs + 2"
  by (cases o'; cases fs) (auto simp: frames_weight_def split: bc_frame.splits if_splits)

lemma bc_push_budget:
  "frames_weight (bc_push os fs) \<le> frames_weight fs + 2 * length os"
proof (induction os arbitrary: fs)
  case Nil
  then show ?case by simp
next
  case (Cons o' os)
  let ?fs = "case o' of BOQuote \<Rightarrow> BFQuote [] # fs
    | BOItem key st need \<Rightarrow> BFItem need [] False #
       (case fs of BFList key' st' its g # fs' \<Rightarrow>
          if key' = key then fs else BFList key st [] False # fs
        | _ \<Rightarrow> BFList key st [] False # fs)"
  have h: "frames_weight (bc_push os ?fs) \<le> frames_weight ?fs + 2 * length os" by (rule Cons.IH)
  show ?case using h bc_push_one_budget[where o'=o' and fs=fs] by (simp; linarith)
qed

lemma bc_chain_markers:
  assumes "bc_chain acc ipl ipt l = (os, t, l')"
  shows "length os + bc_weight (snd l') \<le> length acc + bc_weight (snd l)"
  using assms
proof (induction acc ipl ipt l arbitrary: os t l' rule: bc_chain.induct)
  case (1 acc ipl ipt l)
  show ?case
  proof (cases "bc_quote l")
    case (Some q)
    have rec: "bc_chain (BOQuote # acc) False False q = (os,t,l')"
      using "1.prems" Some by (subst (asm) bc_chain.simps) simp
    have ih: "length os + bc_weight (snd l') \<le> length (BOQuote # acc) + bc_weight (snd q)"
      by (rule "1.IH"(2)[OF Some rec])
    show ?thesis using ih bc_quote_len[OF Some] by simp
  next
    case None
    show ?thesis
    proof (cases "bc_item ipl l")
      case None
      with \<open>bc_quote l = None\<close> "1.prems" show ?thesis
        by (subst (asm) bc_chain.simps) (auto split: option.splits if_splits)
    next
      case (Some item)
      obtain key st need q where item: "item = (key,st,need,q)" by (cases item) (auto split: prod.splits)
      have eq: "bc_item ipl l = Some (key,st,need,q)" using Some item by simp
      have rec: "bc_chain (BOItem key st need # acc) False False q = (os,t,l')"
        using "1.prems" None eq by (subst (asm) bc_chain.simps) simp
      have ih: "length os + bc_weight (snd l') \<le> length (BOItem key st need # acc) + bc_weight (snd q)"
        using "1.IH"(1)[OF None eq _ _ _ rec] by simp
      show ?thesis using ih bc_item_len[OF eq] by simp
    qed
  qed
qed

lemma source_capacity_drop:
  "source_capacity (drop n xs) \<le> source_capacity xs"
  using source_capacity_append[of "take n xs" "drop n xs"] by simp

lemma source_capacity_dropWhile:
  "source_capacity (dropWhile P xs) \<le> source_capacity xs"
  by (induction xs) (auto split: if_splits)

lemma bc_rest_capacity:
  "source_capacity (bc_rest l) \<le> source_capacity (snd l)"
  unfolding bc_rest_def by (rule source_capacity_dropWhile)

lemma bc_quote_capacity:
  "bc_quote l = Some l' \<Longrightarrow> source_capacity (snd l') \<le> source_capacity (snd l)"
proof -
  assume h: "bc_quote l = Some l'"
  then obtain c r where r: "bc_rest l = c # r" and c: "point c = 62" and i: "bc_ind l \<le> 3"
    unfolding bc_quote_def by (auto split: if_splits list.splits)
  have "source_capacity (snd l') \<le> source_capacity r"
    using h bc_skip_capacity[of 1 "(fst l + bc_ind l + 1, r)"]
    by (auto simp: bc_quote_def r c i Let_def split: if_splits)
  also have "... \<le> source_capacity (bc_rest l)" by (simp add: r)
  also have "... \<le> source_capacity (snd l)" by (rule bc_rest_capacity)
  finally show ?thesis .
qed

lemma bc_marker_suffix:
  assumes "bc_marker xs = Some (key, st, w, after)"
  shows "\<exists>n. after = drop n xs"
proof (cases xs)
  case Nil
  with assms show ?thesis by (simp add: bc_marker_def)
next
  case (Cons c r)
  show ?thesis
  proof (cases "point c = 45 \<or> point c = 43 \<or> point c = 42")
    case True
    then have "after = r" using assms Cons by (simp add: bc_marker_def)
    then show ?thesis using Cons by (metis drop_Suc_Cons drop_0)
  next
    case False
    define n where "n = length (takeWhile ascii_digit xs)"
    obtain d where "drop n xs = d # after"
      using assms Cons False by (auto simp: bc_marker_def Let_def n_def split: list.splits if_splits)
    then have "after = drop (Suc n) xs" by (simp add: drop_Suc tl_drop[symmetric])
    then show ?thesis by blast
  qed
qed

lemma bc_marker_capacity:
  "bc_marker xs = Some (key, st, w, after) \<Longrightarrow> source_capacity after \<le> source_capacity xs"
  using bc_marker_suffix source_capacity_drop by blast

lemma bc_item_capacity:
  "bc_item ip l = Some (k, s, n, l') \<Longrightarrow> source_capacity (snd l') \<le> source_capacity (snd l)"
proof -
  assume h: "bc_item ip l = Some (k, s, n, l')"
  then obtain key st w after where m: "bc_marker (bc_rest l) = Some (key, st, w, after)"
    and l': "l' = bc_skip (if bc_blank after \<or> 5 \<le> bc_lead (fst l + bc_ind l + w) after then 1
                           else bc_lead (fst l + bc_ind l + w) after)
                 (fst l + bc_ind l + w, after)"
    unfolding bc_item_def by (auto simp: Let_def split: if_splits option.splits)
  have "source_capacity (snd l') \<le> source_capacity after"
    unfolding l' using bc_skip_capacity[of "if bc_blank after \<or> 5 \<le> bc_lead (fst l + bc_ind l + w) after then 1 else bc_lead (fst l + bc_ind l + w) after" "(fst l + bc_ind l + w, after)"]
    by (simp only: snd_conv)
  also have "... \<le> source_capacity (bc_rest l)" by (rule bc_marker_capacity[OF m])
  also have "... \<le> source_capacity (snd l)" by (rule bc_rest_capacity)
  finally show ?thesis .
qed

lemma bc_mat1_capacity:
  "bc_mat1 f hc l = Some l' \<Longrightarrow> source_capacity (snd l') \<le> source_capacity (snd l)"
  by (cases f) (auto split: if_splits intro: bc_quote_capacity bc_skip_capacity)

lemma bc_matchl_capacity:
  "bc_matchl fs lf l = (k,l') \<Longrightarrow> source_capacity (snd l') \<le> source_capacity (snd l)"
proof (induction fs arbitrary: l k l')
  case Nil
  then show ?case by simp
next
  case (Cons f fs)
  show ?case
  proof (cases "bc_mat1 f (fs \<noteq> [] \<or> lf \<noteq> BLNone) l")
    case None
    then show ?thesis using Cons.prems by simp
  next
    case (Some q)
    obtain j r where out: "bc_matchl fs lf q = (j,r)" by (cases "bc_matchl fs lf q") auto
    have "source_capacity (snd r) \<le> source_capacity (snd q)" by (rule Cons.IH[OF out])
    also have "... \<le> source_capacity (snd l)" by (rule bc_mat1_capacity[OF Some])
    finally show ?thesis using Cons.prems Some out by simp
  qed
qed

lemma bc_chain_capacity:
  assumes "bc_chain acc ipl ipt l = (os, t, l')"
  shows "source_capacity (snd l') \<le> source_capacity (snd l)"
  using assms
proof (induction acc ipl ipt l arbitrary: os t l' rule: bc_chain.induct)
  case (1 acc ipl ipt l)
  show ?case
  proof (cases "bc_quote l")
    case (Some q)
    have rec: "bc_chain (BOQuote # acc) False False q = (os,t,l')"
      using "1.prems" Some by (subst (asm) bc_chain.simps) simp
    have "source_capacity (snd l') \<le> source_capacity (snd q)"
      by (rule "1.IH"(2)[OF Some rec])
    also have "... \<le> source_capacity (snd l)" by (rule bc_quote_capacity[OF Some])
    finally show ?thesis .
  next
    case None
    show ?thesis
    proof (cases "bc_item ipl l")
      case None
      with \<open>bc_quote l = None\<close> "1.prems" show ?thesis
        by (subst (asm) bc_chain.simps) (auto split: option.splits if_splits)
    next
      case (Some item)
      obtain key st need q where item: "item = (key,st,need,q)" by (cases item) (auto split: prod.splits)
      have eq: "bc_item ipl l = Some (key,st,need,q)" using Some item by simp
      have rec: "bc_chain (BOItem key st need # acc) False False q = (os,t,l')"
        using "1.prems" None eq by (subst (asm) bc_chain.simps) simp
      have "source_capacity (snd l') \<le> source_capacity (snd q)"
        using "1.IH"(1)[OF None eq _ _ _ rec] by simp
      also have "... \<le> source_capacity (snd l)" by (rule bc_item_capacity[OF eq])
      finally show ?thesis .
    qed
  qed
qed

lemma bc_trim_length: "length (bc_trim xs) \<le> length xs"
  unfolding bc_trim_def using length_dropWhile_le[of horizontal xs]
    length_dropWhile_le[of horizontal "rev (dropWhile horizontal xs)"] by simp

lemma bc_atx_body_length: "length (bc_atx_body xs) \<le> length xs"
proof -
  let ?t = "rev (dropWhile horizontal (rev xs))"
  let ?m = "length (takeWhile (\<lambda>x. point x = 35) (rev ?t))"
  have t: "length ?t \<le> length xs" using length_dropWhile_le[of horizontal "rev xs"] by simp
  have a: "length (bc_trim ?t) \<le> length ?t" by (rule bc_trim_length)
  have b: "length (bc_trim (take (length ?t - ?m) ?t)) \<le> length ?t"
    using bc_trim_length[of "take (length ?t - ?m) ?t"] by simp
  show ?thesis using t a b by (auto simp: bc_atx_body_def Let_def)
qed

lemma bc_atx_length:
  "bc_atx xs = Some (n,body) \<Longrightarrow> length body \<le> length xs"
  using bc_atx_body_length[of "drop (length (takeWhile (\<lambda>x. point x = 35) xs)) xs"]
  by (auto simp: bc_atx_def Let_def split: if_splits)

lemma bc_fence_open_length:
  "bc_fence_open xs = Some (c,n,info) \<Longrightarrow> length info \<le> length xs"
  using bc_trim_length[of "drop (length (takeWhile (\<lambda>x. x = hd xs) xs)) xs"]
  by (cases xs) (auto simp: bc_fence_open_def Let_def split: if_splits)

fun term_payload_bounded :: "bc_term \<Rightarrow> bc_ln \<Rightarrow> bool" where
  "term_payload_bounded (BTAtx n body) l = (length body \<le> source_capacity (snd l))"
| "term_payload_bounded (BTFence ch n i info) l = (length info \<le> source_capacity (snd l))"
| "term_payload_bounded _ l = True"

lemma bc_term_payload:
  "bc_term ip l = Some t \<Longrightarrow> term_payload_bounded t l"
proof -
  have r: "length (bc_rest l) \<le> source_capacity (snd l)"
    using source_capacity_length[of "bc_rest l"] bc_rest_capacity[of l] by linarith
  assume "bc_term ip l = Some t"
  then show ?thesis using r bc_atx_length bc_fence_open_length
    unfolding bc_term_def by (auto simp: Let_def split: option.splits prod.splits if_splits; fastforce)
qed

lemma bc_chain_term_payload:
  "bc_chain acc ipl ipt l = (os,t,l') \<Longrightarrow> term_payload_bounded t l'"
proof (induction acc ipl ipt l arbitrary: os t l' rule: bc_chain.induct)
  case (1 acc ipl ipt l)
  then show ?case
    by (subst (asm) bc_chain.simps)
       (auto simp del: bc_chain.simps split: option.splits prod.splits if_splits dest: bc_term_payload)
qed

lemma bc_term_eff_budget:
  assumes "term_payload_bounded t l"
  shows "config_weight (bc_term_eff t l c) \<le> config_weight c + 8 * (source_capacity (snd l) + 1)"
proof -
  have a: "length (snd l) \<le> source_capacity (snd l)" using source_capacity_length by blast
  have b: "length (bc_rest l) \<le> source_capacity (snd l)"
    using source_capacity_length[of "bc_rest l"] bc_rest_capacity[of l] by linarith
  have d: "length (snd (bc_skip 4 l)) \<le> source_capacity (snd l)"
    using source_capacity_length[of "snd (bc_skip 4 l)"] bc_skip_capacity[of 4 l] by linarith
  obtain fs lf rf where c: "c = BCfg fs lf rf" by (cases c)
  show ?thesis
  proof (cases fs)
    case Nil
    then show ?thesis by (simp add: c bc_term_eff_def)
  next
    case (Cons f rest)
    show ?thesis using assms a b d
      unfolding c Cons
      by (cases t; cases f)
         (auto simp: bc_term_eff_def config_weight_def line_budget_def outline_weight_def split: if_splits)
  qed
qed

lemma frames_gap_weight [simp]:
  "frames_weight (map (bc_setgap b) fs) = frames_weight fs"
  by (induction fs) (simp_all add: frames_weight_def)

lemma bc_flag_budget [simp]: "config_weight (bc_flag b c) = config_weight c"
  by (simp add: config_weight_def bc_flag_def)

lemma bc_mark_config_budget [simp]:
  "config_weight (BCfg (bc_mark f # fs) lf rf) = config_weight (BCfg (f # fs) lf rf)"
  by (simp add: config_weight_def)

lemma bc_start_budget:
  assumes "term_payload_bounded t l"
  shows "config_weight (bc_start c k os t l) \<le>
         config_weight c + 2 * length os + 8 * (source_capacity (snd l) + 1)"
proof -
  let ?c = "bc_close_to (bc_keep (bfs c) k os) c"
  have close: "config_weight ?c \<le> config_weight c" by (rule bc_close_to_budget)
  show ?thesis
  proof (cases ?c)
    case (BCfg fs lf rf)
    show ?thesis
    proof (cases fs)
      case Nil
      then show ?thesis using close by (simp add: bc_start_def BCfg)
    next
      case (Cons f rest)
      let ?fs = "bc_mark f # rest"
      let ?p = "BCfg (bc_push os ?fs) BLNone rf"
      have push: "frames_weight (bc_push os ?fs) \<le> frames_weight ?fs + 2 * length os"
        by (rule bc_push_budget)
      have effect: "config_weight (bc_term_eff t l ?p) \<le> config_weight ?p + 8 * (source_capacity (snd l) + 1)"
        by (rule bc_term_eff_budget[OF assms])
      have p: "config_weight ?p \<le> config_weight ?c + 2 * length os"
        using push by (simp add: BCfg Cons config_weight_def; linarith)
      show ?thesis using close p effect
        by (simp only: bc_start_def BCfg Cons bc_cfg.case list.case bc_flag_budget)
    qed
  qed
qed

lemma bc_underlined_budget:
  assumes "bc_underlined lf allm l = Some (level, text, ds)"
  shows "Suc (length text) + reference_weight ds \<le> leaf_weight lf"
proof -
  from assms obtain ls where lf: "lf = BLPara ls" and defs: "read_defs (bc_ptext ls) = (ds,text)"
    unfolding bc_underlined_def by (cases lf) (auto split: option.splits prod.splits if_splits)
  have "4 * length text + reference_weight ds \<le> 4 * length (bc_ptext ls)"
    by (rule read_defs_weight[OF defs])
  moreover have "length (bc_ptext ls) \<le> line_budget ls" by (rule bc_ptext_length)
  ultimately show ?thesis by (simp add: lf; linarith)
qed

lemma bc_weight_length: "bc_weight xs \<le> length xs"
  by (simp add: bc_weight_def)

lemma bc_chain_start_budget:
  assumes chain: "bc_chain [] ipl ipt l = (os,t,l')"
  shows "config_weight (bc_start c k (rev os) t l') \<le>
         config_weight c + 10 * (source_capacity (snd l) + 1)"
proof -
  have cap: "source_capacity (snd l') \<le> source_capacity (snd l)" by (rule bc_chain_capacity[OF chain])
  have payload: "term_payload_bounded t l'" by (rule bc_chain_term_payload[OF chain])
  have size: "length os \<le> source_capacity (snd l)"
    using bc_chain_markers[OF chain] bc_weight_length[of "snd l"] source_capacity_length[of "snd l"] by simp
  have start: "config_weight (bc_start c k (rev os) t l') \<le>
    config_weight c + 2 * length (rev os) + 8 * (source_capacity (snd l') + 1)"
    by (rule bc_start_budget[OF payload])
  from cap size start show ?thesis by simp
qed

lemma bc_underlined_effect_budget:
  assumes "bc_underlined lf allm l = Some (level, text, ds)"
  shows "config_weight (BCfg (bc_add (Heading level text) f # fs) BLNone (rev ds @ rf)) \<le>
    config_weight (BCfg (f # fs) lf rf)"
proof -
  have u: "Suc (length text) + reference_weight ds \<le> leaf_weight lf"
    by (rule bc_underlined_budget[OF assms])
  have a: "frame_weight (bc_add (Heading level text) f) \<le> Suc (length text) + frame_weight f"
    using frame_add_budget[of "Heading level text" f] by simp
  show ?thesis using u a by (simp add: config_weight_def; linarith)
qed

lemma para_extend_budget:
  "config_weight (BCfg fs (BLPara (bc_rest l # ls)) rf) \<le>
   config_weight (BCfg fs (BLPara ls) rf) + 4 * (source_capacity (snd l) + 1)"
proof -
  have "length (bc_rest l) \<le> source_capacity (snd l)"
    using source_capacity_length[of "bc_rest l"] bc_rest_capacity[of l] by linarith
  then show ?thesis by (simp add: config_weight_def; linarith)
qed

lemma bc_general_budget:
  "config_weight (bc_general c k l) \<le> config_weight c + 10 * (source_capacity (snd l) + 1)"
proof (cases c)
  case (BCfg fs lf rf)
  let ?u = "bc_underlined lf (k = length fs) l"
  show ?thesis
  proof (cases ?u)
    case (Some u)
    obtain lev body ds where eq_u: "u = (lev,body,ds)" by (cases u) (auto split: prod.splits)
    show ?thesis
    proof (cases fs)
      case Nil
      then show ?thesis using Some by (simp add: BCfg bc_general_def eq_u Let_def)
    next
      case (Cons f rest)
      have b: "config_weight (BCfg (bc_add (Heading lev body) f # rest) BLNone (rev ds @ rf)) \<le>
        config_weight (BCfg (f # rest) lf rf)"
        by (rule bc_underlined_effect_budget) (use Some eq_u Cons in simp)
      show ?thesis using b Some eq_u Cons by (simp add: BCfg bc_general_def Let_def)
    qed
  next
    case None
    obtain os t l' where chain: "bc_chain [] (bc_is_para lf \<and> k = length fs) (bc_is_para lf) l = (os,t,l')"
      by (cases "bc_chain [] (bc_is_para lf \<and> k = length fs) (bc_is_para lf) l") (auto split: prod.splits)
    have start: "config_weight (bc_start c k (rev os) t l') \<le> config_weight c + 10 * (source_capacity (snd l) + 1)"
      by (rule bc_chain_start_budget[OF chain])
    have close: "config_weight (bc_close_to k c) \<le> config_weight c" by (rule bc_close_to_budget)
    have ext: "config_weight (BCfg fs (case lf of BLPara ls \<Rightarrow> BLPara (bc_rest l # ls) | _ \<Rightarrow> lf) rf) \<le>
      config_weight (BCfg fs lf rf) + 4 * (source_capacity (snd l) + 1)"
      by (cases lf) (simp_all only: bc_leaf.case para_extend_budget le_add1)
    show ?thesis using None chain start close ext
      by (auto simp: BCfg bc_general_def Let_def split: if_splits; linarith)
  qed
qed

lemma bc_fence_extend_budget:
  "config_weight (BCfg fs (BLFence ch n i info (snd (bc_skip i l) # ls)) rf) \<le>
   config_weight (BCfg fs (BLFence ch n i info ls) rf) + 4 * (source_capacity (snd l) + 1)"
proof -
  have "length (snd (bc_skip i l)) \<le> source_capacity (snd l)"
    using source_capacity_length[of "snd (bc_skip i l)"] bc_skip_capacity[of i l] by linarith
  then show ?thesis by (simp add: config_weight_def; linarith)
qed

lemma bc_indent_extend_budget:
  "config_weight (BCfg fs (BLIndent (snd (bc_skip 4 l) # ls)) rf) \<le>
   config_weight (BCfg fs (BLIndent ls) rf) + 4 * (source_capacity (snd l) + 1)"
proof -
  have "length (snd (bc_skip 4 l)) \<le> source_capacity (snd l)"
    using source_capacity_length[of "snd (bc_skip 4 l)"] bc_skip_capacity[of 4 l] by linarith
  then show ?thesis by (simp add: config_weight_def; linarith)
qed

lemma bc_html_extend_budget:
  "config_weight (BCfg fs (BLHtml ty (snd l # ls)) rf) \<le>
   config_weight (BCfg fs (BLHtml ty ls) rf) + 4 * (source_capacity (snd l) + 1)"
  using source_capacity_length[of "snd l"] by (simp add: config_weight_def; linarith)

lemma bc_line_budget:
  "config_weight (bc_line c line) \<le> config_weight c + 10 * (source_capacity line + 1)"
proof (cases c)
  case (BCfg fs lf rf)
  obtain k l where match: "bc_matchl (rev fs) lf (0,line) = (k,l)"
    by (cases "bc_matchl (rev fs) lf (0,line)") auto
  have cap: "source_capacity (snd l) \<le> source_capacity line"
    using bc_matchl_capacity[OF match] by simp
  have gen: "config_weight (bc_general c k l) \<le> config_weight c + 10 * (source_capacity (snd l) + 1)"
    by (rule bc_general_budget)
  have close: "config_weight (bc_close_leaf c) \<le> config_weight c" by (rule bc_close_leaf_budget)
  have fence: "\<And>ch n i info ls. config_weight (BCfg fs (BLFence ch n i info (snd (bc_skip i l) # ls)) rf) \<le>
     config_weight (BCfg fs (BLFence ch n i info ls) rf) + 4 * (source_capacity (snd l) + 1)"
    by (rule bc_fence_extend_budget)
  have indent: "\<And>ls. config_weight (BCfg fs (BLIndent (snd (bc_skip 4 l) # ls)) rf) \<le>
     config_weight (BCfg fs (BLIndent ls) rf) + 4 * (source_capacity (snd l) + 1)"
    by (rule bc_indent_extend_budget)
  have html: "\<And>ty ls. config_weight (BCfg fs (BLHtml ty (snd l # ls)) rf) \<le>
     config_weight (BCfg fs (BLHtml ty ls) rf) + 4 * (source_capacity (snd l) + 1)"
    by (rule bc_html_extend_budget)
  have closed_html: "\<And>ty ls. config_weight (bc_close_leaf (BCfg fs (BLHtml ty (snd l # ls)) rf)) \<le>
     config_weight (BCfg fs (BLHtml ty ls) rf) + 4 * (source_capacity (snd l) + 1)"
    using bc_close_leaf_budget html by (meson order_trans)
  have line_eq: "bc_line c line =
    (if k = length fs then
       (case lf of
          BLFence ch n i info ls \<Rightarrow>
            if bc_ind l \<le> 3 \<and> bc_fence_close ch n (bc_rest l)
            then bc_flag False (bc_close_leaf c)
            else bc_flag False (BCfg fs (BLFence ch n i info (snd (bc_skip i l) # ls)) rf)
        | BLIndent ls \<Rightarrow>
            if 4 \<le> bc_ind l \<or> bc_blank (snd l)
            then bc_flag (bc_blank (snd l)) (BCfg fs (BLIndent (snd (bc_skip 4 l) # ls)) rf)
            else bc_general c k l
        | BLHtml ty ls \<Rightarrow>
            if \<not> html_end ty (snd l) then bc_flag (bc_blank (snd l)) (BCfg fs (BLHtml ty (snd l # ls)) rf)
            else if ty \<le> 5 then bc_flag False (bc_close_leaf (BCfg fs (BLHtml ty (snd l # ls)) rf))
            else bc_general c k l
        | _ \<Rightarrow> bc_general c k l)
     else bc_general c k l)"
    by (simp only: BCfg bc_line_def bc_cfg.case match prod.case)
  have budget: "4 * (source_capacity (snd l) + 1) \<le> 10 * (source_capacity line + 1)"
  proof -
    have "4 * (source_capacity (snd l) + 1) \<le> 4 * (source_capacity line + 1)"
      using cap by simp
    also have "... \<le> 10 * (source_capacity line + 1)" by simp
    finally show ?thesis .
  qed
  have fence': "\<And>ch n i info ls. config_weight (BCfg fs (BLFence ch n i info (snd (bc_skip i l) # ls)) rf) \<le>
     config_weight (BCfg fs (BLFence ch n i info ls) rf) + 10 * (source_capacity line + 1)"
    by (rule order_trans[OF fence]) (simp only: add_le_cancel_left budget)
  have indent': "\<And>ls. config_weight (BCfg fs (BLIndent (snd (bc_skip 4 l) # ls)) rf) \<le>
     config_weight (BCfg fs (BLIndent ls) rf) + 10 * (source_capacity line + 1)"
    by (rule order_trans[OF indent]) (simp only: add_le_cancel_left budget)
  have html': "\<And>ty ls. config_weight (BCfg fs (BLHtml ty (snd l # ls)) rf) \<le>
     config_weight (BCfg fs (BLHtml ty ls) rf) + 10 * (source_capacity line + 1)"
    by (rule order_trans[OF html]) (simp only: add_le_cancel_left budget)
  have closed_html': "\<And>ty ls. config_weight (bc_close_leaf (BCfg fs (BLHtml ty (snd l # ls)) rf)) \<le>
     config_weight (BCfg fs (BLHtml ty ls) rf) + 10 * (source_capacity line + 1)"
    by (rule order_trans[OF closed_html]) (simp only: add_le_cancel_left budget)
  have gen': "config_weight (bc_general c k l) \<le> config_weight c + 10 * (source_capacity line + 1)"
    by (rule order_trans[OF gen]) (simp add: cap)
  show ?thesis using gen' close
    unfolding line_eq
    by (cases lf) (auto simp: BCfg split: if_splits intro: fence'[simplified] indent'[simplified] html'[simplified] closed_html'[simplified])
qed

lemma bc_line_length_budget:
  "config_weight (bc_line c line) \<le> config_weight c + 40 * Suc (length line)"
proof -
  have "10 * (source_capacity line + 1) \<le> 40 * Suc (length line)"
    using source_capacity_length[of line] by simp
  then show ?thesis using bc_line_budget[of c line] by simp
qed

lemma bc_fold_budget:
  "config_weight (fold (\<lambda>l c. bc_line c l) ls c) \<le> config_weight c + 40 * line_budget ls"
proof (induction ls arbitrary: c)
  case Nil
  then show ?case by (simp add: line_budget_def)
next
  case (Cons l ls)
  have a: "config_weight (fold (\<lambda>l c. bc_line c l) ls (bc_line c l)) \<le>
    config_weight (bc_line c l) + 40 * line_budget ls" by (rule Cons.IH)
  have b: "config_weight (bc_line c l) \<le> config_weight c + 40 * Suc (length l)"
    by (rule bc_line_length_budget)
  show ?case using a b by (simp; linarith)
qed

lemma bc_blocks_budget:
  "outline_weight (fst (read_blocks ls)) + reference_weight (snd (read_blocks ls)) \<le> 40 * line_budget ls"
proof -
  let ?init = "BCfg [BFDoc []] BLNone []"
  let ?fold = "fold (\<lambda>l c. bc_line c l) ls ?init"
  let ?last = "bc_close_to 1 ?fold"
  have a: "config_weight ?fold \<le> 40 * line_budget ls"
    using bc_fold_budget[of ls ?init] by (simp add: config_weight_def frames_weight_def reference_weight_def)
  have b: "config_weight ?last \<le> config_weight ?fold" by (rule bc_close_to_budget)
  have result_bound: "outline_weight (fst (case z of BCfg [BFDoc ks] _ rf \<Rightarrow> (rev ks, rev rf) | _ \<Rightarrow> ([], []))) +
    reference_weight (snd (case z of BCfg [BFDoc ks] _ rf \<Rightarrow> (rev ks, rev rf) | _ \<Rightarrow> ([], []))) \<le> config_weight z" for z
  proof (cases z)
    case (BCfg fs lf rf)
    then show ?thesis
      by (cases fs) (auto simp: config_weight_def frames_weight_def reference_weight_def split: list.splits bc_frame.splits)
  qed
  show ?thesis using result_bound[of ?last] a b
    unfolding read_blocks_def bc_blocks_def by linarith
qed

theorem read_blocks_normalized_budget:
  "outline_weight (fst (read_blocks (normalize xs))) + reference_weight (snd (read_blocks (normalize xs))) \<le> 40 * (length xs + 1)"
  using bc_blocks_budget[of "normalize xs"] normalize_budget[of xs] by simp

end
