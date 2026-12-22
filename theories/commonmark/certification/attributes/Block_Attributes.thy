theory Block_Attributes
  imports Reference_Attributes Tag_Attributes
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

rtg_attribute bc_lf :: "scalar" where \<open>
  LineFeed ::= scalar_of 10
\<close>

rtg_attribute bc_sp :: "scalar" where \<open>
  Space ::= scalar_of (ASCII '' '')
\<close>

rtg_cases bc_lead :: "nat \<Rightarrow> source \<Rightarrow> nat" where \<open>
  bc_lead(c, []) ::= 0
| bc_lead(c, x # xs) ::=
    choose {
      point x = ASCII '' '' => Suc (bc_lead (Suc c) xs)
    | point x = 9 => (4 - c mod 4) + bc_lead (c + (4 - c mod 4)) xs
    | _ => 0
    }
\<close>

rtg_primitive bc_skip :: "nat \<Rightarrow> bc_ln \<Rightarrow> bc_ln" where \<open>
  bc_skip(0, l) ::= l
| bc_skip(Suc n, l) ::=
    match(l) {
      (c, []) => l
    | (c, x # xs) =>
        choose {
          point x = ASCII '' '' => bc_skip n (Suc c, xs)
        | point x = 9 => bc_skip n (Suc c, replicate (3 - c mod 4) bc_sp @ xs)
        | _ => l
        }
    }
\<close>

rtg_attribute bc_blank :: "source \<Rightarrow> bool" where \<open>
  BlankLine(xs) ::= list_all horizontal xs
\<close>

rtg_attribute bc_ind :: "bc_ln \<Rightarrow> nat" where \<open>
  Indentation(l) ::= bc_lead (fst l) (snd l)
\<close>

rtg_attribute bc_rest :: "bc_ln \<Rightarrow> source" where \<open>
  AfterIndentation(l) ::= dropWhile horizontal (snd l)
\<close>

rtg_attribute bc_trim :: "source \<Rightarrow> source" where \<open>
  Trimmed(xs) ::= rev (dropWhile horizontal (rev (dropWhile horizontal xs)))
\<close>

text \<open>Lines of a leaf and the text of a paragraph, from the reversed list of
  its lines.\<close>

rtg_attribute bc_lines :: "source list \<Rightarrow> source" where \<open>
  LeafText(ls) ::= foldl (\<lambda>acc l. l @ bc_lf # acc) [] ls
\<close>

rtg_attribute bc_ptext :: "source list \<Rightarrow> source" where \<open>
  ParagraphText(ls) ::= rev (dropWhile horizontal (rev
    (case ls of [] \<Rightarrow> [] | l # r \<Rightarrow> foldl (\<lambda>acc x. x @ bc_lf # acc) l r)))
\<close>

subsection \<open>Leaf block starts\<close>

rtg_attribute bc_thematic :: "source \<Rightarrow> bool" where \<open>
  ThematicBreakLine(xs) ::= match(dropWhile horizontal xs) {
      [] => False
    | c # _ =>
        (point c = ASCII ''-'' \<or> point c = ASCII ''_'' \<or> point c = ASCII ''*'') \<and>
        list_all (\<lambda>x. x = c \<or> horizontal x) xs \<and>
        3 \<le> length (filter (\<lambda>x. x = c) xs)
  }
\<close>

rtg_attribute bc_atx_body :: "source \<Rightarrow> source" where \<open>
  AtxHeadingBody(r) ::= let(t = rev (dropWhile horizontal (rev r));
                            m = length (takeWhile (\<lambda>x. point x = ASCII ''#'') (rev t));
                            u = take (length t - m) t) {
    test (0 < m \<and> u \<noteq> [] \<and> horizontal (last u)) {
      bc_trim u
    } otherwise {
      bc_trim t
    }
  }
\<close>

rtg_attribute bc_atx :: "source \<Rightarrow> (nat \<times> source) option" where \<open>
  AtxHeadingStart(xs) ::= run (xs) of (\<lambda>x. point x = ASCII ''#'') as (n, r) {
    test (1 \<le> n \<and> n \<le> 6 \<and> (r = [] \<or> horizontal (hd r))) {
      Some (n, bc_atx_body r)
    } otherwise {
      None
    }
  }
\<close>

rtg_attribute bc_underline :: "source \<Rightarrow> nat option" where \<open>
  SetextUnderline(xs) ::= match(xs) {
      [] => None
    | c # _ =>
        test (list_all horizontal (drop (length (takeWhile (\<lambda>x. x = c) xs)) xs)) {
          choose {
              point c = ASCII ''='' => Some 1
            | point c = ASCII ''-'' => Some 2
            | _ => None
          }
        } otherwise {
          None
        }
  }
\<close>

rtg_attribute bc_fence_open :: "source \<Rightarrow> (scalar \<times> nat \<times> source) option" where \<open>
  FenceOpening(xs) ::= match(xs) {
      [] => None
    | c # _ =>
        test (point c = ASCII ''`'' \<or> point c = ASCII ''~'') {
          run (xs) of (\<lambda>x. x = c) as (n, r) {
            test (3 \<le> n \<and> (point c = ASCII ''`'' \<longrightarrow> \<not> list_ex (\<lambda>x. point x = ASCII ''`'') r)) {
              Some (c, n, bc_trim r)
            } otherwise {
              None
            }
          }
        } otherwise {
          None
        }
  }
\<close>

rtg_attribute bc_fence_close :: "scalar \<Rightarrow> nat \<Rightarrow> source \<Rightarrow> bool" where \<open>
  FenceClosing(c, n, xs) ::= let(m = length (takeWhile (\<lambda>x. x = c) xs)) {
    n \<le> m \<and> list_all horizontal (drop m xs)
  }
\<close>

subsection \<open>Container starts\<close>

datatype bc_key = BKBullet scalar | BKOrdered scalar

rtg_attribute bc_quote :: "bc_ln \<Rightarrow> bc_ln option" where \<open>
  BlockQuoteMarker(l) ::= test (bc_ind l \<le> 3) {
    match(bc_rest l) {
        [] => None
      | c # r =>
          test (point c = ASCII ''>'') {
            let(l1 = (fst l + bc_ind l + 1, r)) {
              Some (if r \<noteq> [] \<and> horizontal (hd r) then bc_skip 1 l1 else l1)
            }
          } otherwise {
            None
          }
    }
  } otherwise {
    None
  }
\<close>

rtg_attribute bc_val :: "source \<Rightarrow> nat" where \<open>
  OrderedNumber(ds) ::= foldl (\<lambda>n c. 10 * n + (point c - ASCII ''0'')) 0 ds
\<close>

text \<open>A marker: key, start number, width, and the text after it.\<close>

rtg_attribute bc_marker :: "source \<Rightarrow> (bc_key \<times> nat option \<times> nat \<times> source) option" where \<open>
  ListMarker(xs) ::= match(xs) {
      [] => None
    | c # r =>
        choose {
            point c = ASCII ''-'' \<or> point c = ASCII ''+'' \<or> point c = ASCII ''*'' =>
              Some (BKBullet c, None, 1, r)
          | _ =>
              let(ds = takeWhile ascii_digit xs; n = length ds) {
                test (1 \<le> n \<and> n \<le> 9) {
                  match(drop n xs) {
                      [] => None
                    | d # after =>
                        test (point d = ASCII ''.'' \<or> point d = ASCII '')'') {
                          Some (BKOrdered d, Some (bc_val ds), Suc n, after)
                        } otherwise {
                          None
                        }
                  }
                } otherwise {
                  None
                }
              }
        }
  }
\<close>

text \<open>A list item start.  @{text ip}: a paragraph continues through all matched
  containers, so the item may not be empty and an ordered list must start with 1.
  Result: key, start, indentation of the item content, rest of the line.\<close>

rtg_attribute bc_item :: "bool \<Rightarrow> bc_ln \<Rightarrow> (bc_key \<times> nat option \<times> nat \<times> bc_ln) option" where \<open>
  ListItemStart(ip, l) ::= test (bc_ind l \<le> 3 \<and> \<not> bc_thematic (bc_rest l)) {
    try (bc_marker (bc_rest l)) as (key, st, w, after) {
      test ((after = [] \<or> horizontal (hd after)) \<and>
            (ip \<longrightarrow> \<not> bc_blank after \<and> (st = None \<or> st = Some 1))) {
        let(n = bc_lead (fst l + bc_ind l + w) after;
            pad = (if bc_blank after \<or> 5 \<le> n then w + 1 else w + n)) {
          Some (key, st, bc_ind l + pad,
                bc_skip (pad - w) (fst l + bc_ind l + w, after))
        }
      } otherwise {
        None
      }
    } otherwise {
      None
    }
  } otherwise {
    None
  }
\<close>

subsection \<open>Terminal starts\<close>

datatype bc_open = BOQuote | BOItem bc_key "nat option" nat

datatype bc_term =
    BTNone | BTText | BTAtx nat source | BTFence scalar nat nat source | BTHtml nat
  | BTThematic | BTIndent

text \<open>The first leaf start that applies: ATX heading, fence, HTML block,
  thematic break, indented code.  @{text ip}: a paragraph is open, which forbids
  indented code and HTML blocks of type 7.\<close>

rtg_attribute bc_term :: "bool \<Rightarrow> bc_ln \<Rightarrow> bc_term option" where \<open>
  TerminalStart(ip, l) ::= choose {
      bc_ind l \<le> 3 =>
        let(r = bc_rest l) {
          try (bc_atx r) as (n, b) {
            Some (BTAtx n b)
          } otherwise {
            try (bc_fence_open r) as (c, n, info) {
              Some (BTFence c n (bc_ind l) info)
            } otherwise {
              try (html_start r) as (ty) {
                test (ip \<and> ty = 7) { None } otherwise { Some (BTHtml ty) }
              } otherwise {
                test (bc_thematic r) { Some BTThematic } otherwise { None }
              }
            }
          }
        }
    | \<not> ip \<and> \<not> bc_blank (snd l) => Some BTIndent
    | _ => None
  }
\<close>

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

rtg_cases bc_add :: "source block \<Rightarrow> bc_frame \<Rightarrow> bc_frame" where \<open>
  bc_add(b, BFDoc ks) ::= BFDoc (b # ks)
| bc_add(b, BFQuote ks) ::= BFQuote (b # ks)
| bc_add(b, BFItem n ks g) ::= BFItem n ((b, False) # ks) g
| bc_add(b, BFList k s its g) ::= BFList k s its g
\<close>

text \<open>A new block begins inside a frame whose previous line was blank: that
  blank line lies between the previous child and the new block.\<close>

rtg_cases bc_mark :: "bc_frame \<Rightarrow> bc_frame" where \<open>
  bc_mark(BFItem n ks g) ::=
    BFItem n (case ks of (b, _) # r \<Rightarrow> if g then (b, True) # r else ks | []
      \<Rightarrow> ks) g
| bc_mark(BFList k s its g) ::=
    BFList k s (case its of (bs, i, _) # r \<Rightarrow> if g then (bs, i, True) # r
      else its | [] \<Rightarrow> its) g
| bc_mark(f) ::= f
\<close>

rtg_cases bc_setgap :: "bool \<Rightarrow> bc_frame \<Rightarrow> bc_frame" where \<open>
  bc_setgap(b, BFItem n ks g) ::= BFItem n ks b
| bc_setgap(b, BFList k s its g) ::= BFList k s its b
| bc_setgap(b, f) ::= f
\<close>

rtg_attribute bc_flag :: "bool \<Rightarrow> bc_cfg \<Rightarrow> bc_cfg" where \<open>
  BlankGapFlag(b, c) ::= BCfg (map (bc_setgap b) (bfs c)) (blf c) (brf c)
\<close>

rtg_attribute bc_tight :: "(source block list \<times> bool \<times> bool) list \<Rightarrow> bool" where \<open>
  TightList(its) ::=
    list_all (\<lambda>x. \<not> fst (snd x)) its \<and>
    list_all (\<lambda>x. \<not> snd (snd x)) (tl its)
\<close>

rtg_cases bc_pop :: "bc_frame list \<Rightarrow> bc_frame list" where \<open>
  bc_pop(BFQuote ks # g # fs) ::= bc_add (BlockQuote (rev ks)) g # fs
| bc_pop(BFItem n ks gp # BFList k s its gl # fs) ::=
    BFList k s ((rev (map fst ks), list_ex snd ks, gp) # its) gl # fs
| bc_pop(BFList k s its gl # g # fs) ::=
    bc_add (ListBlock s (bc_tight its) (rev (map fst its))) g # fs
| bc_pop(fs) ::= fs
\<close>

text \<open>Closing a leaf (sections 4.4 to 4.8).  A paragraph gives up its leading
  link reference definitions and is dropped when nothing remains.\<close>

rtg_attribute bc_close_leaf :: "bc_cfg \<Rightarrow> bc_cfg" where \<open>
  CloseLeaf(c) ::= match(c) {
      BCfg [] lf rf => BCfg [] BLNone rf
    | BCfg (f # fs) lf rf =>
        match(lf) {
            BLNone => c
          | BLPara ls =>
              from (read_defs (bc_ptext ls)) as (ds, rest) {
                BCfg ((if rest = [] then f else bc_add (Paragraph rest) f) # fs) BLNone
                     (rev ds @ rf)
              }
          | BLFence ch n i info ls =>
              BCfg (bc_add (CodeBlock (decode_markup info) (bc_lines ls)) f # fs) BLNone rf
          | BLIndent ls =>
              BCfg (bc_add (CodeBlock [] (bc_lines (dropWhile bc_blank ls))) f # fs) BLNone rf
          | BLHtml t ls =>
              BCfg (bc_add (RawBlock (bc_lines ls)) f # fs) BLNone rf
        }
  }
\<close>

text \<open>Close the leaf and all containers deeper than the @{text n} outermost.\<close>

rtg_recursive bc_close_to :: "nat \<Rightarrow> bc_cfg \<Rightarrow> bc_cfg" where \<open>
  bc_close_to(n, BCfg fs lf rf) ::=
    match(lf) {
      BLNone =>
        choose {
          length fs \<le> n => BCfg fs lf rf
        | length (bc_pop fs) < length fs => bc_close_to n (BCfg (bc_pop fs) BLNone rf)
        | _ => BCfg fs lf rf
        }
    | _ => bc_close_to n (bc_close_leaf (BCfg fs lf rf))
    }
\<close>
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

rtg_cases bc_mat1 :: "bc_frame \<Rightarrow> bool \<Rightarrow> bc_ln \<Rightarrow> bc_ln option" where \<open>
  bc_mat1(BFDoc ks, hc, l) ::= Some l
| bc_mat1(BFQuote ks, hc, l) ::= bc_quote l
| bc_mat1(BFList k s its g, hc, l) ::= Some l
| bc_mat1(BFItem need ks g, hc, l) ::=
    choose {
      bc_blank (snd l) =>
        choose {
          hc \<or> ks \<noteq> [] => Some (bc_skip (bc_ind l) l)
        | _ => None
        }
    | need \<le> bc_ind l => Some (bc_skip need l)
    | _ => None
    }
\<close>

text \<open>The frames are given outermost first; the result is the number of
  matched containers and the remaining line.\<close>

rtg_cases bc_matchl :: "bc_frame list \<Rightarrow> bc_leaf \<Rightarrow> bc_ln \<Rightarrow> nat \<times> bc_ln" where \<open>
  bc_matchl([], lf, l) ::= (0, l)
| bc_matchl(f # fs, lf, l) ::=
    match(bc_mat1 f (fs \<noteq> [] \<or> lf \<noteq> BLNone) l) {
      None => (0, l)
    | Some l' => from (bc_matchl fs lf l') as ((k, l'')) { (Suc k, l'') }
    }
\<close>

subsection \<open>Chains of starts\<close>

text \<open>Container starts are collected in reverse order; each consumes a marker,
  so the rest of the line shrinks.  @{text ipl}: the paragraph continues through
  all containers, @{text ipt}: a paragraph is open at all.\<close>

rtg_attribute bc_weight :: "source \<Rightarrow> nat" where \<open>
  Weight(xs) ::= length (filter (\<lambda>x. \<not> horizontal x) xs)
\<close>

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

rtg_recursive bc_chain :: "bc_open list \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bc_ln \<Rightarrow> bc_open list \<times> bc_term \<times> bc_ln" where \<open>
  bc_chain(acc, ipl, ipt, l) ::=
    match(bc_quote l) {
      Some l1 => bc_chain (BOQuote # acc) False False l1
    | None =>
        match(bc_item ipl l) {
          Some (key, st, need, l1) => bc_chain (BOItem key st need # acc) False False l1
        | None =>
            match(bc_term ipt l) {
              Some t => (acc, t, l)
            | None => (acc, (if bc_blank (snd l) then BTNone else BTText), l)
            }
        }
    }
\<close>
  by pat_completeness auto

termination
  by (relation "measure (\<lambda>(acc, ipl, ipt, l). bc_weight (snd l))")
     (auto dest: bc_quote_len bc_item_len)

subsection \<open>Effects of a start chain\<close>

rtg_attribute bc_keep :: "bc_frame list \<Rightarrow> nat \<Rightarrow> bc_open list \<Rightarrow> nat" where \<open>
  KeptContainers(fs, k, os) ::= match(rev fs ! (k - 1)) {
      BFList key st its g =>
        match(os) {
            BOItem key' st' need' # os' => test (key' = key) { k } otherwise { k - 1 }
          | _ => k - 1
        }
    | _ => k
  }
\<close>

rtg_primitive bc_push :: "bc_open list \<Rightarrow> bc_frame list \<Rightarrow> bc_frame list" where \<open>
  bc_push([], fs) ::= fs
| bc_push(x # os, fs) ::=
    bc_push os (case x of BOQuote \<Rightarrow> BFQuote [] # fs |
      BOItem key st need \<Rightarrow> BFItem need [] False # (case fs of
      BFList key' st' its g # fs' \<Rightarrow> if key' = key then fs else BFList key
      st [] False # fs | _ \<Rightarrow> BFList key st [] False # fs))
\<close>

rtg_attribute bc_term_eff :: "bc_term \<Rightarrow> bc_ln \<Rightarrow> bc_cfg \<Rightarrow> bc_cfg" where \<open>
  TerminalEffect(t, l, c) ::= match(c) {
      BCfg [] lf rf => c
    | BCfg (f # fs) lf rf =>
        match(t) {
            BTNone => c
          | BTText => BCfg (f # fs) (BLPara [bc_rest l]) rf
          | BTAtx lvl body => BCfg (bc_add (Heading lvl body) f # fs) BLNone rf
          | BTFence ch n i info => BCfg (f # fs) (BLFence ch n i info []) rf
          | BTHtml ty =>
              test (ty \<le> 5 \<and> html_end ty (snd l)) {
                BCfg (bc_add (RawBlock (bc_lines [snd l])) f # fs) BLNone rf
              } otherwise {
                BCfg (f # fs) (BLHtml ty [snd l]) rf
              }
          | BTThematic => BCfg (bc_add ThematicBreak f # fs) BLNone rf
          | BTIndent => BCfg (f # fs) (BLIndent [snd (bc_skip 4 l)]) rf
        }
  }
\<close>

rtg_attribute bc_top_gap :: "bc_cfg \<Rightarrow> bool" where \<open>
  TopLevelGap(c) ::= match(bfs c) {
      BFQuote ks # fs => False
    | _ => True
  }
\<close>

subsection \<open>The line step\<close>

rtg_attribute bc_is_para :: "bc_leaf \<Rightarrow> bool" where \<open>
  ParagraphOpen(lf) ::= match(lf) {
      BLPara _ => True
    | _ => False
  }
\<close>

rtg_attribute bc_underlined ::
  "bc_leaf \<Rightarrow> bool \<Rightarrow> bc_ln \<Rightarrow> (nat \<times> source \<times> references) option" where \<open>
  SetextHeadingStart(lf, allm, l1) ::= match(lf) {
      BLPara ls =>
        test (allm \<and> \<not> bc_blank (snd l1) \<and> bc_ind l1 \<le> 3) {
          try (bc_underline (bc_rest l1)) as (lvl) {
            from (read_defs (bc_ptext ls)) as (ds, rest) {
              test (rest \<noteq> []) {
                Some (lvl, rest, ds)
              } otherwise {
                None
              }
            }
          } otherwise {
            None
          }
        } otherwise {
          None
        }
    | _ => None
  }
\<close>

rtg_attribute bc_start :: "bc_cfg \<Rightarrow> nat \<Rightarrow> bc_open list \<Rightarrow> bc_term \<Rightarrow> bc_ln \<Rightarrow> bc_cfg" where \<open>
  OpenBlocks(c, k, os, t, l2) ::= match(bc_close_to (bc_keep (bfs c) k os) c) {
      BCfg (f1 # fs2) _ rf1 =>
        bc_flag False (bc_term_eff t l2 (BCfg (bc_push os (bc_mark f1 # fs2)) BLNone rf1))
    | c1 => c1
  }
\<close>

rtg_attribute bc_general :: "bc_cfg \<Rightarrow> nat \<Rightarrow> bc_ln \<Rightarrow> bc_cfg" where \<open>
  GeneralLine(c, k, l1) ::= match(c) {
    BCfg fs lf rf =>
      let(allm = (k = length fs); ip = bc_is_para lf) {
        try (bc_underlined lf allm l1) as (lvl, rest, ds) {
          match(fs) {
              f # fs' => bc_flag False (BCfg (bc_add (Heading lvl rest) f # fs') BLNone (rev ds @ rf))
            | [] => c
          }
        } otherwise {
          from (bc_chain [] (ip \<and> allm) ip l1) as (racc, t, l2) {
            choose {
                racc \<noteq> [] \<or> (t \<noteq> BTNone \<and> (t = BTText \<longrightarrow> \<not> ip)) =>
                  bc_start c k (rev racc) t l2
              | bc_blank (snd l1) =>
                  let(c1 = bc_close_to k c) { bc_flag (bc_top_gap c1) c1 }
              | _ =>
                  bc_flag False
                    (BCfg fs (case lf of BLPara ls \<Rightarrow> BLPara (bc_rest l1 # ls) | _ \<Rightarrow> lf) rf)
            }
          }
        }
      }
  }
\<close>

end
