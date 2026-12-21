theory CM_Convert_Blocks
  imports CM_Convert_Reference CM_Convert_HTML
begin

section \<open>Block structure by an explicit stack of open containers\<close>

text \<open>Normalized lines (no line endings) are consumed one at a time.  The state
  is a stack of open containers (innermost first), at most one open leaf below
  the innermost container, and the reversed list of link reference definitions
  found so far.  Children, leaf lines and definitions are kept in reverse order
  so that each line costs time proportional to the nesting depth only.  Columns
  are absolute: a tab advances to the next multiple of four, and a tab that is
  only partly consumed leaves the remaining columns as spaces.\<close>

subsection \<open>Lines and white space\<close>

type_synonym bc_ln = "nat \<times> source"

definition bc_lf :: scalar where "bc_lf = scalar_of 10"
definition bc_sp :: scalar where "bc_sp = scalar_of 32"

fun bc_lead :: "nat \<Rightarrow> source \<Rightarrow> nat" where
  "bc_lead c [] = 0"
| "bc_lead c (x # xs) =
    (if point x = 32 then Suc (bc_lead (Suc c) xs)
     else if point x = 9 then (4 - c mod 4) + bc_lead (c + (4 - c mod 4)) xs
     else 0)"

primrec bc_skip :: "nat \<Rightarrow> bc_ln \<Rightarrow> bc_ln" where
  "bc_skip 0 l = l"
| "bc_skip (Suc n) l =
    (case l of
       (c, []) \<Rightarrow> l
     | (c, x # xs) \<Rightarrow>
         if point x = 32 then bc_skip n (Suc c, xs)
         else if point x = 9 then bc_skip n (Suc c, replicate (3 - c mod 4) bc_sp @ xs)
         else l)"

definition bc_blank :: "source \<Rightarrow> bool" where
  "bc_blank xs = list_all horizontal xs"

definition bc_ind :: "bc_ln \<Rightarrow> nat" where
  "bc_ind l = bc_lead (fst l) (snd l)"

definition bc_rest :: "bc_ln \<Rightarrow> source" where
  "bc_rest l = dropWhile horizontal (snd l)"

definition bc_trim :: "source \<Rightarrow> source" where
  "bc_trim xs = rev (dropWhile horizontal (rev (dropWhile horizontal xs)))"

text \<open>Lines of a leaf and the text of a paragraph, from the reversed list of
  its lines.\<close>

definition bc_lines :: "source list \<Rightarrow> source" where
  "bc_lines ls = foldl (\<lambda>acc l. l @ bc_lf # acc) [] ls"

definition bc_ptext :: "source list \<Rightarrow> source" where
  "bc_ptext ls = rev (dropWhile horizontal (rev
     (case ls of [] \<Rightarrow> [] | l # r \<Rightarrow> foldl (\<lambda>acc x. x @ bc_lf # acc) l r)))"

subsection \<open>Leaf block starts\<close>

definition bc_thematic :: "source \<Rightarrow> bool" where
  "bc_thematic xs = (case dropWhile horizontal xs of
      [] \<Rightarrow> False
    | c # _ \<Rightarrow> (point c = 45 \<or> point c = 95 \<or> point c = 42) \<and>
               list_all (\<lambda>x. x = c \<or> horizontal x) xs \<and>
               3 \<le> length (filter (\<lambda>x. x = c) xs))"

definition bc_atx_body :: "source \<Rightarrow> source" where
  "bc_atx_body r =
    (let t = rev (dropWhile horizontal (rev r));
         m = length (takeWhile (\<lambda>x. point x = 35) (rev t));
         u = take (length t - m) t
     in if 0 < m \<and> u \<noteq> [] \<and> horizontal (last u) then bc_trim u else bc_trim t)"

definition bc_atx :: "source \<Rightarrow> (nat \<times> source) option" where
  "bc_atx xs =
    (let n = length (takeWhile (\<lambda>x. point x = 35) xs); r = drop n xs
     in if 1 \<le> n \<and> n \<le> 6 \<and> (r = [] \<or> horizontal (hd r))
        then Some (n, bc_atx_body r) else None)"

definition bc_underline :: "source \<Rightarrow> nat option" where
  "bc_underline xs = (case xs of
      [] \<Rightarrow> None
    | c # _ \<Rightarrow>
        if list_all horizontal (drop (length (takeWhile (\<lambda>x. x = c) xs)) xs)
        then (if point c = 61 then Some 1 else if point c = 45 then Some 2 else None)
        else None)"

definition bc_fence_open :: "source \<Rightarrow> (scalar \<times> nat \<times> source) option" where
  "bc_fence_open xs = (case xs of
      [] \<Rightarrow> None
    | c # _ \<Rightarrow>
        if point c = 96 \<or> point c = 126 then
          (let n = length (takeWhile (\<lambda>x. x = c) xs); r = drop n xs
           in if 3 \<le> n \<and> (point c = 96 \<longrightarrow> \<not> list_ex (\<lambda>x. point x = 96) r)
              then Some (c, n, bc_trim r) else None)
        else None)"

definition bc_fence_close :: "scalar \<Rightarrow> nat \<Rightarrow> source \<Rightarrow> bool" where
  "bc_fence_close c n xs =
    (let m = length (takeWhile (\<lambda>x. x = c) xs)
     in n \<le> m \<and> list_all horizontal (drop m xs))"

subsection \<open>Container starts\<close>

datatype bc_key = BKBullet scalar | BKOrdered scalar

definition bc_quote :: "bc_ln \<Rightarrow> bc_ln option" where
  "bc_quote l =
    (if bc_ind l \<le> 3 then
       (case bc_rest l of
          [] \<Rightarrow> None
        | c # r \<Rightarrow>
            if point c = 62 then
              (let l1 = (fst l + bc_ind l + 1, r)
               in Some (if r \<noteq> [] \<and> horizontal (hd r) then bc_skip 1 l1 else l1))
            else None)
     else None)"

definition bc_val :: "source \<Rightarrow> nat" where
  "bc_val ds = foldl (\<lambda>n c. 10 * n + (point c - 48)) 0 ds"

text \<open>A marker: key, start number, width, and the text after it.\<close>

definition bc_marker :: "source \<Rightarrow> (bc_key \<times> nat option \<times> nat \<times> source) option" where
  "bc_marker xs = (case xs of
      [] \<Rightarrow> None
    | c # r \<Rightarrow>
        if point c = 45 \<or> point c = 43 \<or> point c = 42 then Some (BKBullet c, None, 1, r)
        else
          (let ds = takeWhile ascii_digit xs; n = length ds
           in if 1 \<le> n \<and> n \<le> 9 then
                (case drop n xs of
                   [] \<Rightarrow> None
                 | d # after \<Rightarrow>
                     if point d = 46 \<or> point d = 41
                     then Some (BKOrdered d, Some (bc_val ds), Suc n, after) else None)
              else None))"

text \<open>A list item start.  @{text ip}: a paragraph continues through all matched
  containers, so the item may not be empty and an ordered list must start with 1.
  Result: key, start, indentation of the item content, rest of the line.\<close>

definition bc_item :: "bool \<Rightarrow> bc_ln \<Rightarrow> (bc_key \<times> nat option \<times> nat \<times> bc_ln) option" where
  "bc_item ip l =
    (if bc_ind l \<le> 3 \<and> \<not> bc_thematic (bc_rest l) then
       (case bc_marker (bc_rest l) of
          None \<Rightarrow> None
        | Some (key, st, w, after) \<Rightarrow>
            if (after = [] \<or> horizontal (hd after)) \<and>
               (ip \<longrightarrow> \<not> bc_blank after \<and> (st = None \<or> st = Some 1))
            then
              (let n = bc_lead (fst l + bc_ind l + w) after;
                   pad = (if bc_blank after \<or> 5 \<le> n then w + 1 else w + n)
               in Some (key, st, bc_ind l + pad,
                        bc_skip (pad - w) (fst l + bc_ind l + w, after)))
            else None)
     else None)"

subsection \<open>Terminal starts\<close>

datatype bc_open = BOQuote | BOItem bc_key "nat option" nat

datatype bc_term =
    BTNone | BTText | BTAtx nat source | BTFence scalar nat nat source | BTHtml nat
  | BTThematic | BTIndent

text \<open>The first leaf start that applies: ATX heading, fence, HTML block,
  thematic break, indented code.  @{text ip}: a paragraph is open, which forbids
  indented code and HTML blocks of type 7.\<close>

definition bc_term :: "bool \<Rightarrow> bc_ln \<Rightarrow> bc_term option" where
  "bc_term ip l =
    (if bc_ind l \<le> 3 then
       (let r = bc_rest l
        in case bc_atx r of
             Some (n, b) \<Rightarrow> Some (BTAtx n b)
           | None \<Rightarrow>
               (case bc_fence_open r of
                  Some (c, n, info) \<Rightarrow> Some (BTFence c n (bc_ind l) info)
                | None \<Rightarrow>
                    (case html_start r of
                       Some ty \<Rightarrow> if ip \<and> ty = 7 then None else Some (BTHtml ty)
                     | None \<Rightarrow> if bc_thematic r then Some BTThematic else None)))
     else if \<not> ip \<and> \<not> bc_blank (snd l) then Some BTIndent
     else None)"

subsection \<open>Open containers and leaves\<close>

text \<open>Children, items, leaf lines and definitions are kept newest first.\<close>

datatype bc_leaf =
    BLNone | BLPara "source list" | BLFence scalar nat nat source "source list"
  | BLIndent "source list" | BLHtml nat "source list"

datatype bc_frame =
    BFDoc "source block list"
  | BFQuote "source block list"
  | BFList bc_key "nat option" "(source block list \<times> bool \<times> bool) list" bool
  | BFItem nat "(source block \<times> bool) list" bool

datatype bc_cfg = BCfg (bfs: "bc_frame list") (blf: bc_leaf) (brf: references)

fun bc_add :: "source block \<Rightarrow> bc_frame \<Rightarrow> bc_frame" where
  "bc_add b (BFDoc ks) = BFDoc (b # ks)"
| "bc_add b (BFQuote ks) = BFQuote (b # ks)"
| "bc_add b (BFItem n ks g) = BFItem n ((b, False) # ks) g"
| "bc_add b (BFList k s its g) = BFList k s its g"

text \<open>A new block begins inside a frame whose previous line was blank: that
  blank line lies between the previous child and the new block.\<close>

fun bc_mark :: "bc_frame \<Rightarrow> bc_frame" where
  "bc_mark (BFItem n ks g) =
     BFItem n (case ks of (b, _) # r \<Rightarrow> if g then (b, True) # r else ks | [] \<Rightarrow> ks) g"
| "bc_mark (BFList k s its g) =
     BFList k s (case its of (bs, i, _) # r \<Rightarrow> if g then (bs, i, True) # r else its | [] \<Rightarrow> its) g"
| "bc_mark f = f"

fun bc_setgap :: "bool \<Rightarrow> bc_frame \<Rightarrow> bc_frame" where
  "bc_setgap b (BFItem n ks g) = BFItem n ks b"
| "bc_setgap b (BFList k s its g) = BFList k s its b"
| "bc_setgap b f = f"

definition bc_flag :: "bool \<Rightarrow> bc_cfg \<Rightarrow> bc_cfg" where
  "bc_flag b c = BCfg (map (bc_setgap b) (bfs c)) (blf c) (brf c)"

definition bc_tight :: "(source block list \<times> bool \<times> bool) list \<Rightarrow> bool" where
  "bc_tight its = (list_all (\<lambda>x. \<not> fst (snd x)) its \<and>
                   list_all (\<lambda>x. \<not> snd (snd x)) (tl its))"

fun bc_pop :: "bc_frame list \<Rightarrow> bc_frame list" where
  "bc_pop (BFQuote ks # g # fs) = bc_add (BlockQuote (rev ks)) g # fs"
| "bc_pop (BFItem n ks gp # BFList k s its gl # fs) =
     BFList k s ((rev (map fst ks), list_ex snd ks, gp) # its) gl # fs"
| "bc_pop (BFList k s its gl # g # fs) =
     bc_add (ListBlock s (bc_tight its) (rev (map fst its))) g # fs"
| "bc_pop fs = fs"

text \<open>Closing a leaf (sections 4.4 to 4.8).  A paragraph gives up its leading
  link reference definitions and is dropped when nothing remains.\<close>

definition bc_close_leaf :: "bc_cfg \<Rightarrow> bc_cfg" where
  "bc_close_leaf c =
    (case c of
       BCfg [] lf rf \<Rightarrow> BCfg [] BLNone rf
     | BCfg (f # fs) lf rf \<Rightarrow>
         (case lf of
            BLNone \<Rightarrow> c
          | BLPara ls \<Rightarrow>
              (case read_defs (bc_ptext ls) of
                 (ds, rest) \<Rightarrow>
                   BCfg ((if rest = [] then f else bc_add (Paragraph rest) f) # fs) BLNone
                        (rev ds @ rf))
          | BLFence ch n i info ls \<Rightarrow>
              BCfg (bc_add (CodeBlock (decode_markup info) (bc_lines ls)) f # fs) BLNone rf
          | BLIndent ls \<Rightarrow>
              BCfg (bc_add (CodeBlock [] (bc_lines (dropWhile bc_blank ls))) f # fs) BLNone rf
          | BLHtml t ls \<Rightarrow> BCfg (bc_add (RawBlock (bc_lines ls)) f # fs) BLNone rf))"

text \<open>Close the leaf and all containers deeper than the @{text n} outermost.\<close>

function bc_close_to :: "nat \<Rightarrow> bc_cfg \<Rightarrow> bc_cfg" where
  "bc_close_to n (BCfg fs lf rf) =
    (case lf of
       BLNone \<Rightarrow>
         (if length fs \<le> n then BCfg fs lf rf
          else if length (bc_pop fs) < length fs then bc_close_to n (BCfg (bc_pop fs) BLNone rf)
          else BCfg fs lf rf)
     | _ \<Rightarrow> bc_close_to n (bc_close_leaf (BCfg fs lf rf)))"
  by pat_completeness auto

lemma bc_close_leaf_none [simp]:
  "blf (bc_close_leaf (BCfg fs lf rf)) = BLNone"
  unfolding bc_close_leaf_def by (cases fs; cases lf) (auto split: prod.splits)

lemma bc_close_leaf_len [simp]:
  "length (bfs (bc_close_leaf (BCfg fs lf rf))) = length fs"
  unfolding bc_close_leaf_def by (cases fs; cases lf) (auto split: prod.splits)

termination
  by (relation "measure (\<lambda>(n, c). 2 * length (bfs c) + (case blf c of BLNone \<Rightarrow> 0 | _ \<Rightarrow> 1))")
     (auto split: bc_leaf.splits)

subsection \<open>Matching the open containers\<close>

fun bc_mat1 :: "bc_frame \<Rightarrow> bool \<Rightarrow> bc_ln \<Rightarrow> bc_ln option" where
  "bc_mat1 (BFDoc ks) hc l = Some l"
| "bc_mat1 (BFQuote ks) hc l = bc_quote l"
| "bc_mat1 (BFList k s its g) hc l = Some l"
| "bc_mat1 (BFItem need ks g) hc l =
    (if bc_blank (snd l) then (if hc \<or> ks \<noteq> [] then Some (bc_skip (bc_ind l) l) else None)
     else if need \<le> bc_ind l then Some (bc_skip need l) else None)"

text \<open>The frames are given outermost first; the result is the number of
  matched containers and the remaining line.\<close>

fun bc_matchl :: "bc_frame list \<Rightarrow> bc_leaf \<Rightarrow> bc_ln \<Rightarrow> nat \<times> bc_ln" where
  "bc_matchl [] lf l = (0, l)"
| "bc_matchl (f # fs) lf l =
    (case bc_mat1 f (fs \<noteq> [] \<or> lf \<noteq> BLNone) l of
       None \<Rightarrow> (0, l)
     | Some l' \<Rightarrow> (case bc_matchl fs lf l' of (k, l'') \<Rightarrow> (Suc k, l'')))"

subsection \<open>Chains of starts\<close>

text \<open>Container starts are collected in reverse order; each consumes a marker,
  so the rest of the line shrinks.  @{text ipl}: the paragraph continues through
  all containers, @{text ipt}: a paragraph is open at all.\<close>

definition bc_weight :: "source \<Rightarrow> nat" where
  "bc_weight xs = length (filter (\<lambda>x. \<not> horizontal x) xs)"

lemma bc_weight_skip: "bc_weight (snd (bc_skip n l)) = bc_weight (snd l)"
proof (induction n arbitrary: l)
  case 0 then show ?case by simp
next
  case (Suc n)
  obtain c xs where l: "l = (c, xs)" by (cases l)
  show ?case
  proof (cases xs)
    case Nil with l show ?thesis by simp
  next
    case (Cons x ys)
    show ?thesis
      using Suc[of "(Suc c, ys)"] Suc[of "(Suc c, replicate (3 - c mod 4) bc_sp @ ys)"] l Cons
      by (auto simp: bc_weight_def horizontal_def bc_sp_def point_scalar_of scalar_valid_def)
  qed
qed

lemma bc_filter_dropWhile [simp]:
  "filter (\<lambda>x. \<not> horizontal x) (dropWhile horizontal xs) = filter (\<lambda>x. \<not> horizontal x) xs"
  by (induction xs) auto

lemma bc_weight_rest: "bc_weight (bc_rest l) = bc_weight (snd l)"
  by (auto simp: bc_weight_def bc_rest_def)

lemma bc_weight_cons: "bc_weight (x # xs) = (if horizontal x then 0 else 1) + bc_weight xs"
  by (simp add: bc_weight_def)

lemma bc_weight_drop: "bc_weight (drop k xs) \<le> bc_weight xs"
proof (induction k arbitrary: xs)
  case 0 then show ?case by simp
next
  case (Suc k)
  show ?case
  proof (cases xs)
    case Nil then show ?thesis by simp
  next
    case (Cons y ys)
    with Suc[of ys] show ?thesis by (simp add: bc_weight_cons)
  qed
qed

lemma bc_quote_len: "bc_quote l = Some l' \<Longrightarrow> bc_weight (snd l') < bc_weight (snd l)"
proof -
  assume h: "bc_quote l = Some l'"
  then obtain c r where r: "bc_rest l = c # r" and c: "point c = 62" and i3: "bc_ind l \<le> 3"
    unfolding bc_quote_def by (auto split: if_splits list.splits)
  have nh: "\<not> horizontal c" using c by (simp add: horizontal_def)
  have l': "bc_weight (snd l') = bc_weight r"
  proof (cases "r \<noteq> [] \<and> horizontal (hd r)")
    case True
    then have "l' = bc_skip 1 (fst l + bc_ind l + 1, r)"
      using h unfolding bc_quote_def by (simp add: Let_def r c i3)
    then show ?thesis by (simp only: bc_weight_skip snd_conv)
  next
    case False
    then have "l' = (fst l + bc_ind l + 1, r)"
      using h unfolding bc_quote_def by (simp add: Let_def r c i3 False)
    then show ?thesis by simp
  qed
  have "bc_weight (snd l) = bc_weight (bc_rest l)" by (simp add: bc_weight_rest)
  with r nh l' show ?thesis by (simp add: bc_weight_cons)
qed

lemma bc_marker_len:
  "bc_marker xs = Some (key, st, w, after) \<Longrightarrow> bc_weight after < bc_weight xs"
proof -
  assume h: "bc_marker xs = Some (key, st, w, after)"
  then obtain c r where xs: "xs = c # r" unfolding bc_marker_def by (cases xs) auto
  show ?thesis
  proof (cases "point c = 45 \<or> point c = 43 \<or> point c = 42")
    case True
    with h xs have "after = r" by (simp add: bc_marker_def)
    with True xs show ?thesis by (auto simp: bc_weight_cons horizontal_def)
  next
    case False
    define n where "n = length (takeWhile ascii_digit xs)"
    from h xs False obtain d where dd: "drop n xs = d # after" and n1: "1 \<le> n"
      unfolding n_def bc_marker_def
      by (auto simp: Let_def split: list.splits if_splits)
    have n: "1 \<le> n" "after = drop (Suc n) xs"
      using n1 dd by (simp_all only: drop_Suc tl_drop[symmetric] list.sel)
    have "ascii_digit c"
    proof (rule ccontr)
      assume "\<not> ascii_digit c"
      then have "n = 0" using xs by (simp add: n_def)
      with n(1) show False by simp
    qed
    then have "\<not> horizontal c" by (simp add: ascii_digit_def horizontal_def)
    moreover have "bc_weight (drop (Suc n) (c # r)) \<le> bc_weight r"
      using bc_weight_drop[of n r] n(1) by (cases n) simp_all
    ultimately show ?thesis using n xs by (simp add: bc_weight_cons)
  qed
qed

lemma bc_item_len: "bc_item ip l = Some (k, s, n, l') \<Longrightarrow> bc_weight (snd l') < bc_weight (snd l)"
proof -
  assume h: "bc_item ip l = Some (k, s, n, l')"
  then obtain key st w after where m: "bc_marker (bc_rest l) = Some (key, st, w, after)"
    and l': "l' = bc_skip (if bc_blank after \<or> 5 \<le> bc_lead (fst l + bc_ind l + w) after then 1
                           else bc_lead (fst l + bc_ind l + w) after)
                 (fst l + bc_ind l + w, after)"
    unfolding bc_item_def by (auto simp: Let_def split: if_splits option.splits)
  have "bc_weight (snd l') = bc_weight after" using l' by (simp add: bc_weight_skip)
  also have "\<dots> < bc_weight (bc_rest l)" by (rule bc_marker_len[OF m])
  also have "\<dots> = bc_weight (snd l)" by (rule bc_weight_rest)
  finally show ?thesis .
qed

function bc_chain :: "bc_open list \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bc_ln \<Rightarrow> bc_open list \<times> bc_term \<times> bc_ln" where
  "bc_chain acc ipl ipt l =
    (case bc_quote l of
       Some l1 \<Rightarrow> bc_chain (BOQuote # acc) False False l1
     | None \<Rightarrow>
         (case bc_item ipl l of
            Some (key, st, need, l1) \<Rightarrow> bc_chain (BOItem key st need # acc) False False l1
          | None \<Rightarrow>
              (case bc_term ipt l of
                 Some t \<Rightarrow> (acc, t, l)
               | None \<Rightarrow> (acc, (if bc_blank (snd l) then BTNone else BTText), l))))"
  by pat_completeness auto

termination
  by (relation "measure (\<lambda>(acc, ipl, ipt, l). bc_weight (snd l))")
     (auto dest: bc_quote_len bc_item_len)

subsection \<open>Effects of a start chain\<close>

definition bc_keep :: "bc_frame list \<Rightarrow> nat \<Rightarrow> bc_open list \<Rightarrow> nat" where
  "bc_keep fs k os =
    (case rev fs ! (k - 1) of
       BFList key st its g \<Rightarrow>
         (case os of BOItem key' st' need' # os' \<Rightarrow> if key' = key then k else k - 1 | _ \<Rightarrow> k - 1)
     | _ \<Rightarrow> k)"

primrec bc_push :: "bc_open list \<Rightarrow> bc_frame list \<Rightarrow> bc_frame list" where
  "bc_push [] fs = fs"
| "bc_push (x # os) fs = bc_push os
     (case x of
        BOQuote \<Rightarrow> BFQuote [] # fs
      | BOItem key st need \<Rightarrow> BFItem need [] False #
          (case fs of
             BFList key' st' its g # fs' \<Rightarrow> if key' = key then fs else BFList key st [] False # fs
           | _ \<Rightarrow> BFList key st [] False # fs))"

definition bc_term_eff :: "bc_term \<Rightarrow> bc_ln \<Rightarrow> bc_cfg \<Rightarrow> bc_cfg" where
  "bc_term_eff t l c =
    (case c of
       BCfg [] lf rf \<Rightarrow> c
     | BCfg (f # fs) lf rf \<Rightarrow>
         (case t of
            BTNone \<Rightarrow> c
          | BTText \<Rightarrow> BCfg (f # fs) (BLPara [bc_rest l]) rf
          | BTAtx lvl body \<Rightarrow> BCfg (bc_add (Heading lvl body) f # fs) BLNone rf
          | BTFence ch n i info \<Rightarrow> BCfg (f # fs) (BLFence ch n i info []) rf
          | BTHtml ty \<Rightarrow>
              if ty \<le> 5 \<and> html_end ty (snd l)
              then BCfg (bc_add (RawBlock (bc_lines [snd l])) f # fs) BLNone rf
              else BCfg (f # fs) (BLHtml ty [snd l]) rf
          | BTThematic \<Rightarrow> BCfg (bc_add ThematicBreak f # fs) BLNone rf
          | BTIndent \<Rightarrow> BCfg (f # fs) (BLIndent [snd (bc_skip 4 l)]) rf))"

definition bc_top_gap :: "bc_cfg \<Rightarrow> bool" where
  "bc_top_gap c = (case bfs c of BFQuote ks # fs \<Rightarrow> False | _ \<Rightarrow> True)"

subsection \<open>The line step\<close>

definition bc_is_para :: "bc_leaf \<Rightarrow> bool" where
  "bc_is_para lf = (case lf of BLPara _ \<Rightarrow> True | _ \<Rightarrow> False)"

definition bc_underlined ::
  "bc_leaf \<Rightarrow> bool \<Rightarrow> bc_ln \<Rightarrow> (nat \<times> source \<times> references) option" where
  "bc_underlined lf allm l1 =
    (case lf of
       BLPara ls \<Rightarrow>
         (if allm \<and> \<not> bc_blank (snd l1) \<and> bc_ind l1 \<le> 3 then
            (case bc_underline (bc_rest l1) of
               Some lvl \<Rightarrow>
                 (case read_defs (bc_ptext ls) of
                    (ds, rest) \<Rightarrow> if rest \<noteq> [] then Some (lvl, rest, ds) else None)
             | None \<Rightarrow> None)
          else None)
     | _ \<Rightarrow> None)"

definition bc_start :: "bc_cfg \<Rightarrow> nat \<Rightarrow> bc_open list \<Rightarrow> bc_term \<Rightarrow> bc_ln \<Rightarrow> bc_cfg" where
  "bc_start c k os t l2 =
    (case bc_close_to (bc_keep (bfs c) k os) c of
       BCfg (f1 # fs2) _ rf1 \<Rightarrow>
         bc_flag False (bc_term_eff t l2 (BCfg (bc_push os (bc_mark f1 # fs2)) BLNone rf1))
     | c1 \<Rightarrow> c1)"

definition bc_general :: "bc_cfg \<Rightarrow> nat \<Rightarrow> bc_ln \<Rightarrow> bc_cfg" where
  "bc_general c k l1 =
    (case c of
       BCfg fs lf rf \<Rightarrow>
         (let allm = (k = length fs); ip = bc_is_para lf in
          case bc_underlined lf allm l1 of
            Some (lvl, rest, ds) \<Rightarrow>
              (case fs of
                 f # fs' \<Rightarrow>
                   bc_flag False (BCfg (bc_add (Heading lvl rest) f # fs') BLNone (rev ds @ rf))
               | [] \<Rightarrow> c)
          | None \<Rightarrow>
              (case bc_chain [] (ip \<and> allm) ip l1 of
                 (racc, t, l2) \<Rightarrow>
                   if racc \<noteq> [] \<or> (t \<noteq> BTNone \<and> (t = BTText \<longrightarrow> \<not> ip))
                   then bc_start c k (rev racc) t l2
                   else if bc_blank (snd l1)
                   then (let c1 = bc_close_to k c in bc_flag (bc_top_gap c1) c1)
                   else bc_flag False
                          (BCfg fs (case lf of BLPara ls \<Rightarrow> BLPara (bc_rest l1 # ls) | _ \<Rightarrow> lf) rf))))"

definition bc_line :: "bc_cfg \<Rightarrow> source \<Rightarrow> bc_cfg" where
  "bc_line c line =
    (case c of
       BCfg fs lf rf \<Rightarrow>
         (case bc_matchl (rev fs) lf (0, line) of
            (k, l1) \<Rightarrow>
              (if k = length fs then
                 (case lf of
                    BLFence ch n i info ls \<Rightarrow>
                      (if bc_ind l1 \<le> 3 \<and> bc_fence_close ch n (bc_rest l1)
                       then bc_flag False (bc_close_leaf c)
                       else bc_flag False (BCfg fs (BLFence ch n i info (snd (bc_skip i l1) # ls)) rf))
                  | BLIndent ls \<Rightarrow>
                      (if 4 \<le> bc_ind l1 \<or> bc_blank (snd l1)
                       then bc_flag (bc_blank (snd l1)) (BCfg fs (BLIndent (snd (bc_skip 4 l1) # ls)) rf)
                       else bc_general c k l1)
                  | BLHtml t ls \<Rightarrow>
                      (if \<not> html_end t (snd l1)
                       then bc_flag (bc_blank (snd l1)) (BCfg fs (BLHtml t (snd l1 # ls)) rf)
                       else if t \<le> 5
                       then bc_flag False (bc_close_leaf (BCfg fs (BLHtml t (snd l1 # ls)) rf))
                       else bc_general c k l1)
                  | _ \<Rightarrow> bc_general c k l1)
               else bc_general c k l1)))"

definition bc_blocks :: "source list \<Rightarrow> outline \<times> references" where
  "bc_blocks ls =
    (case bc_close_to 1 (fold (\<lambda>l c. bc_line c l) ls (BCfg [BFDoc []] BLNone [])) of
       BCfg [BFDoc ks] _ rf \<Rightarrow> (rev ks, rev rf)
     | _ \<Rightarrow> ([], []))"

definition read_blocks :: "source list \<Rightarrow> outline \<times> references" where
  "read_blocks = bc_blocks"

end
