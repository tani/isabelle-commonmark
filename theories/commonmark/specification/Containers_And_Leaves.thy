theory Containers_And_Leaves
  imports Link_References Raw_HTML
begin

section \<open>CommonMark 3-5: block structure\<close>

text \<open>The relation @{text spec_blocks} reads normalized lines (no line
  endings) and produces the block outline together with the ordered link
  reference definitions of the whole document.  Each line is incorporated into
  a tree of open blocks exactly as the appendix "A parsing strategy" describes:
  (1) match the open containers (section 5.1, 5.2), (2) look for new block
  starts in precedence order (sections 4.1-4.6, 5.1, 5.2), (3) add the rest of
  the line as text (sections 4.8, 5.1 laziness, 5.2 laziness).  Block starts are
  lexical predicates; their precedence is expressed by exclusion side conditions.

  Lines carry the absolute column of their first scalar, so that tabs behave as
  if replaced by spaces with tab stops of four (section 2.2).  A partly consumed
  tab is replaced by the spaces that remain.\<close>

subsection \<open>Lexical helpers (sections 2.1, 2.2)\<close>

type_synonym blk_ln = "nat \<times> source"

definition blk_chr :: "char \<Rightarrow> scalar" where
  "blk_chr ch = scalar_of (of_char ch)"

definition blk_lf :: scalar where "blk_lf = scalar_of 10"
definition blk_sp :: scalar where "blk_sp = scalar_of 32"

fun blk_ws :: "nat \<Rightarrow> source \<Rightarrow> nat" where
  "blk_ws c [] = 0"
| "blk_ws c (x # xs) =
    (if point x = 32 then Suc (blk_ws (Suc c) xs)
     else if point x = 9 then (4 - c mod 4) + blk_ws (c + (4 - c mod 4)) xs
     else 0)"

text \<open>Consume @{text n} columns of leading white space; a tab that is only
  partly consumed leaves the remaining columns as spaces.\<close>

primrec blk_skip :: "nat \<Rightarrow> blk_ln \<Rightarrow> blk_ln" where
  "blk_skip 0 l = l"
| "blk_skip (Suc n) l =
    (case snd l of
       [] \<Rightarrow> l
     | x # xs \<Rightarrow>
         if point x = 32 then blk_skip n (Suc (fst l), xs)
         else if point x = 9 then
           blk_skip n (Suc (fst l), replicate (3 - fst l mod 4) blk_sp @ xs)
         else l)"

definition blk_blank :: "source \<Rightarrow> bool" where
  "blk_blank xs = list_all horizontal xs"

definition blk_ind :: "blk_ln \<Rightarrow> nat" where
  "blk_ind l = blk_ws (fst l) (snd l)"

definition blk_rest :: "blk_ln \<Rightarrow> source" where
  "blk_rest l = dropWhile horizontal (snd l)"

definition blk_trim :: "source \<Rightarrow> source" where
  "blk_trim xs = rev (dropWhile horizontal (rev (dropWhile horizontal xs)))"

primrec blk_join :: "source list \<Rightarrow> source" where
  "blk_join [] = []"
| "blk_join (l # ls) = (if ls = [] then l else l @ blk_lf # blk_join ls)"

definition blk_lines :: "source list \<Rightarrow> source" where
  "blk_lines ls = concat (map (\<lambda>l. l @ [blk_lf]) ls)"

text \<open>Section 4.8: the raw content of a paragraph has the initial white space of
  each line and the final white space of the whole removed.\<close>

definition blk_para_text :: "source list \<Rightarrow> source" where
  "blk_para_text ls = rev (dropWhile horizontal (rev (blk_join ls)))"

subsection \<open>Leaf block starts\<close>

text \<open>Section 4.1: thematic break (the line without indentation).\<close>

definition blk_thematic :: "source \<Rightarrow> bool" where
  "blk_thematic xs = (\<exists>ch. ch \<in> {blk_chr CHR ''-'', blk_chr CHR ''_'', blk_chr CHR ''*''} \<and>
      list_all (\<lambda>x. x = ch \<or> horizontal x) xs \<and> 3 \<le> length (filter (\<lambda>x. x = ch) xs))"

text \<open>Section 4.2: ATX heading; the argument has no indentation. The closing
  sequence must be preceded by a space or tab and followed only by spaces or tabs.\<close>

definition blk_atx_body :: "source \<Rightarrow> source" where
  "blk_atx_body r =
    (let t = rev (dropWhile horizontal (rev r));
         m = length (takeWhile (\<lambda>x. x = blk_chr CHR ''#'') (rev t));
         u = take (length t - m) t
     in if 0 < m \<and> u \<noteq> [] \<and> horizontal (last u) then blk_trim u else blk_trim t)"

definition blk_atx :: "source \<Rightarrow> nat \<Rightarrow> source \<Rightarrow> bool" where
  "blk_atx xs k b = (\<exists>r. 1 \<le> k \<and> k \<le> 6 \<and> xs = replicate k (blk_chr CHR ''#'') @ r \<and>
      (r = [] \<or> horizontal (hd r)) \<and> b = blk_atx_body r)"

text \<open>Section 4.3: setext underline (without indentation): a nonempty run of
  @{text "="} (level 1) or @{text "-"} (level 2) followed by white space only.\<close>

definition blk_underline :: "source \<Rightarrow> nat \<Rightarrow> bool" where
  "blk_underline xs lvl = (\<exists>m r ch. 1 \<le> m \<and> list_all horizontal r \<and>
      xs = replicate m ch @ r \<and>
      (lvl = 1 \<and> ch = blk_chr CHR ''='' \<or> lvl = 2 \<and> ch = blk_chr CHR ''-''))"

text \<open>Section 4.5: opening fence (info string trimmed, not yet decoded) and
  closing fence.\<close>

definition blk_fence_open :: "source \<Rightarrow> scalar \<Rightarrow> nat \<Rightarrow> source \<Rightarrow> bool" where
  "blk_fence_open xs ch n info = (\<exists>r. 3 \<le> n \<and>
      (ch = blk_chr CHR ''`'' \<or> ch = blk_chr CHR ''~'') \<and>
      xs = replicate n ch @ r \<and> (r = [] \<or> hd r \<noteq> ch) \<and>
      (ch = blk_chr CHR ''`'' \<longrightarrow> blk_chr CHR ''`'' \<notin> set r) \<and>
      info = blk_trim r)"

definition blk_fence_close :: "scalar \<Rightarrow> nat \<Rightarrow> source \<Rightarrow> bool" where
  "blk_fence_close ch n xs = (\<exists>m r. n \<le> m \<and> xs = replicate m ch @ r \<and> list_all horizontal r)"

text \<open>Section 4.6: the type is the first of the seven start conditions that
  holds; type 7 cannot interrupt a paragraph (checked by the caller).\<close>

definition blk_html_type :: "source \<Rightarrow> nat \<Rightarrow> bool" where
  "blk_html_type xs t = (1 \<le> t \<and> t \<le> 7 \<and> spec_html_start xs t \<and>
      (\<forall>s. 1 \<le> s \<and> s < t \<longrightarrow> \<not> spec_html_start xs s))"

subsection \<open>Container starts\<close>

datatype blk_key = KBullet scalar | KOrdered scalar

text \<open>Section 5.1: block quote marker with up to three spaces of indentation and an
  optional following space (a tab provides the remaining columns).\<close>

definition blk_quote_next :: "blk_ln \<Rightarrow> blk_ln option" where
  "blk_quote_next l =
    (if blk_ind l \<le> 3 then
       (case blk_rest l of
          [] \<Rightarrow> None
        | c # r \<Rightarrow>
            if c = blk_chr CHR ''>'' then
              (let l1 = (fst l + blk_ind l + 1, r)
               in Some (if r \<noteq> [] \<and> horizontal (hd r) then blk_skip 1 l1 else l1))
            else None)
     else None)"

definition blk_quote_open :: "blk_ln \<Rightarrow> blk_ln \<Rightarrow> bool" where
  "blk_quote_open l l' = (blk_quote_next l = Some l')"

text \<open>Section 5.2: list marker.  Result: type key, start number, required
  indentation relative to the enclosing content, and the rest of the first line.
  If the first line is blank after the marker, or the content would start with
  five or more columns, the content offset is one column after the marker (rules
  2 and 3).  If a paragraph is open (@{text ip}) the item may not be empty and an
  ordered list must start with 1.  A thematic break is never a list item.\<close>

definition blk_digits_val :: "source \<Rightarrow> nat" where
  "blk_digits_val ds = foldl (\<lambda>n c. 10 * n + (point c - 48)) 0 ds"

definition blk_marker :: "source \<Rightarrow> blk_key \<Rightarrow> nat option \<Rightarrow> nat \<Rightarrow> source \<Rightarrow> bool" where
  "blk_marker xs key st w after =
     ((\<exists>ch. xs = ch # after \<and> ch \<in> {blk_chr CHR ''-'', blk_chr CHR ''+'', blk_chr CHR ''*''} \<and>
        key = KBullet ch \<and> st = None \<and> w = 1) \<or>
      (\<exists>ds d. xs = ds @ d # after \<and> ds \<noteq> [] \<and> length ds \<le> 9 \<and> list_all ascii_digit ds \<and>
        (d = blk_chr CHR ''.'' \<or> d = blk_chr CHR '')'') \<and>
        key = KOrdered d \<and> st = Some (blk_digits_val ds) \<and> w = length ds + 1))"

definition blk_item_start ::
  "bool \<Rightarrow> blk_ln \<Rightarrow> blk_key \<Rightarrow> nat option \<Rightarrow> nat \<Rightarrow> blk_ln \<Rightarrow> bool" where
  "blk_item_start ip l key st need l' = (blk_ind l \<le> 3 \<and> \<not> blk_thematic (blk_rest l) \<and>
      (\<exists>w after. blk_marker (blk_rest l) key st w after \<and>
        (after = [] \<or> horizontal (hd after)) \<and>
        (ip \<longrightarrow> \<not> blk_blank after \<and> (st = None \<or> st = Some 1)) \<and>
        (let n = blk_ws (fst l + blk_ind l + w) after;
             pad = (if blk_blank after \<or> 5 \<le> n then w + 1 else w + n)
         in need = blk_ind l + pad \<and>
            l' = blk_skip (pad - w) (fst l + blk_ind l + w, after))))"

subsection \<open>Terminal starts and start chains\<close>

datatype blk_open = OQuote | OItem blk_key "nat option" nat

datatype blk_term =
    TNone | TText | TAtx nat source | TFence scalar nat nat source | THtml nat
  | TThematic | TIndent

text \<open>Leaf starts in the order of the reference: ATX, fence, HTML, thematic
  break, indented code.  @{text ip} says a paragraph is open at the tip (whether
  or not the line would continue it lazily), which forbids indented code and HTML
  type 7 (sections 4.4, 4.6).  Thematic breaks take precedence over list items
  (4.1) and setext underlines over thematic breaks (4.3, see @{text blk_setext}).\<close>

definition blk_term_start :: "bool \<Rightarrow> blk_ln \<Rightarrow> blk_term \<Rightarrow> bool" where
  "blk_term_start ip l t =
    (case t of
       TAtx lvl body \<Rightarrow> blk_ind l \<le> 3 \<and> blk_atx (blk_rest l) lvl body
     | TFence ch n i info \<Rightarrow> blk_ind l \<le> 3 \<and> i = blk_ind l \<and> blk_fence_open (blk_rest l) ch n info
     | THtml ty \<Rightarrow> blk_ind l \<le> 3 \<and> blk_html_type (blk_rest l) ty \<and> (ip \<longrightarrow> ty \<noteq> 7)
     | TThematic \<Rightarrow> blk_ind l \<le> 3 \<and> blk_thematic (blk_rest l)
     | TIndent \<Rightarrow> \<not> ip \<and> 4 \<le> blk_ind l \<and> \<not> blk_blank (snd l)
     | _ \<Rightarrow> False)"

definition blk_start1 :: "bool \<Rightarrow> bool \<Rightarrow> blk_ln \<Rightarrow> bool" where
  "blk_start1 ipl ipt l = ((\<exists>l1. blk_quote_open l l1) \<or>
      (\<exists>key st need l1. blk_item_start ipl l key st need l1) \<or>
      (\<exists>t. blk_term_start ipt l t))"

text \<open>A chain is a (possibly empty) sequence of container starts followed by a
  leaf start, or by the remaining text.  There are two notions of an open
  paragraph.  @{text ipl}: the line would continue the paragraph through all
  containers (the paragraph is the last matched container); then an empty list
  item or an ordered list not starting with 1 cannot start (section 5.2,
  exceptions).  @{text ipt}: a paragraph is open at all, also behind containers
  that do not match, so that the line would be a lazy continuation line; then
  indented code and HTML blocks of type 7 cannot start.  After one container
  start no paragraph is open any more.\<close>

inductive blk_chain ::
  "bool \<Rightarrow> bool \<Rightarrow> blk_ln \<Rightarrow> blk_open list \<Rightarrow> blk_term \<Rightarrow> blk_ln \<Rightarrow> bool" where
  chain_leaf: "blk_term_start ipt l t \<Longrightarrow> blk_chain ipl ipt l [] t l"
| chain_quote: "\<lbrakk> blk_quote_open l l1; blk_chain False False l1 os t l2 \<rbrakk> \<Longrightarrow>
    blk_chain ipl ipt l (OQuote # os) t l2"
| chain_item: "\<lbrakk> blk_item_start ipl l key st need l1; blk_chain False False l1 os t l2 \<rbrakk> \<Longrightarrow>
    blk_chain ipl ipt l (OItem key st need # os) t l2"
| chain_none: "blk_blank (snd l) \<Longrightarrow> blk_chain ipl ipt l [] TNone l"
| chain_text: "\<lbrakk> \<not> blk_blank (snd l); \<not> blk_start1 ipl ipt l \<rbrakk> \<Longrightarrow>
    blk_chain ipl ipt l [] TText l"

subsection \<open>Open-block trees\<close>

text \<open>Section 3 and the appendix: the document is a stack of open containers
  (innermost first, the root document last) plus at most one open leaf below the
  innermost container.  Closed children are kept in order.  Items and lists keep
  a flag @{text gap}: the previous line was blank (inside the block), which is the
  only information needed for list tightness (section 5.3).  Closed children of an
  item carry a flag recording a blank line between them and the next child; closed
  items of a list carry (blocks, blank line between two children, blank line
  before the next item).\<close>

datatype blk_leaf =
    LNone | LPara "source list" | LFence scalar nat nat source "source list"
  | LIndent "source list" | LHtml nat "source list"

datatype blk_frame =
    FDoc "source block list"
  | FQuote "source block list"
  | FList blk_key "nat option" "(source block list \<times> bool \<times> bool) list" bool
  | FItem nat "(source block \<times> bool) list" bool

datatype blk_cfg = Cfg (cfs: "blk_frame list") (clf: blk_leaf) (crf: references)

fun blk_add :: "source block \<Rightarrow> blk_frame \<Rightarrow> blk_frame" where
  "blk_add b (FDoc ks) = FDoc (ks @ [b])"
| "blk_add b (FQuote ks) = FQuote (ks @ [b])"
| "blk_add b (FItem n ks g) = FItem n (ks @ [(b, False)]) g"
| "blk_add b (FList k s its g) = FList k s its g"

text \<open>A new block begins inside a frame whose previous line was blank: the blank
  line lies between the previous child and the new one.\<close>

fun blk_mark :: "blk_frame \<Rightarrow> blk_frame" where
  "blk_mark (FItem n ks g) =
     FItem n (if g \<and> ks \<noteq> [] then butlast ks @ [(fst (last ks), True)] else ks) g"
| "blk_mark (FList k s its g) =
     FList k s (if g \<and> its \<noteq> []
                then butlast its @ [(case last its of (bs, i, e) \<Rightarrow> (bs, i, True))] else its) g"
| "blk_mark f = f"

fun blk_setgap :: "bool \<Rightarrow> blk_frame \<Rightarrow> blk_frame" where
  "blk_setgap b (FItem n ks g) = FItem n ks b"
| "blk_setgap b (FList k s its g) = FList k s its b"
| "blk_setgap b f = f"

definition blk_flag :: "bool \<Rightarrow> blk_cfg \<Rightarrow> blk_cfg" where
  "blk_flag b c = Cfg (map (blk_setgap b) (cfs c)) (clf c) (crf c)"

text \<open>Section 5.3: a list is tight iff no item contains two children separated
  by a blank line and no item but the last is followed by a blank line.\<close>

definition blk_tight :: "(source block list \<times> bool \<times> bool) list \<Rightarrow> bool" where
  "blk_tight its = (list_all (\<lambda>x. \<not> fst (snd x)) its \<and>
                    list_all (\<lambda>x. \<not> snd (snd x)) (butlast its))"

text \<open>Closing the innermost container hands it to its parent.\<close>

fun blk_pop :: "blk_frame list \<Rightarrow> blk_frame list" where
  "blk_pop (FQuote ks # g # fs) = blk_add (BlockQuote ks) g # fs"
| "blk_pop (FItem n ks gp # FList k s its gl # fs) =
     FList k s (its @ [(map fst ks, list_ex snd ks, gp)]) gl # fs"
| "blk_pop (FList k s its gl # g # fs) =
     blk_add (ListBlock s (blk_tight its) (map fst its)) g # fs"
| "blk_pop fs = fs"

text \<open>Closing an open leaf (sections 4.4-4.8).  A paragraph gives up its leading
  link reference definitions (4.7) and is dropped when nothing remains.  Fenced
  code decodes its info string (2.4, 2.5); indented code loses trailing blank
  lines.\<close>

definition blk_adds :: "source block list \<Rightarrow> blk_frame \<Rightarrow> blk_frame" where
  "blk_adds bs f = foldl (\<lambda>f b. blk_add b f) f bs"

inductive blk_close_leaf :: "blk_cfg \<Rightarrow> blk_cfg \<Rightarrow> bool" where
  close_para: "\<lbrakk> spec_definitions (blk_para_text ls) ds rest \<rbrakk> \<Longrightarrow>
    blk_close_leaf (Cfg (f # fs) (LPara ls) rf)
      (Cfg (blk_adds (if rest = [] then [] else [Paragraph rest]) f # fs) LNone (rf @ ds))"
| close_fence: "\<lbrakk> spec_decode info dinfo \<rbrakk> \<Longrightarrow>
    blk_close_leaf (Cfg (f # fs) (LFence ch n i info ls) rf)
      (Cfg (blk_add (CodeBlock dinfo (blk_lines ls)) f # fs) LNone rf)"
| close_indent: "blk_close_leaf (Cfg (f # fs) (LIndent ls) rf)
      (Cfg (blk_add (CodeBlock [] (blk_lines (rev (dropWhile blk_blank (rev ls))))) f # fs) LNone rf)"
| close_html: "blk_close_leaf (Cfg (f # fs) (LHtml t ls) rf)
      (Cfg (blk_add (RawBlock (blk_lines ls)) f # fs) LNone rf)"

text \<open>Close the leaf and all containers deeper than the @{text n} outermost ones.\<close>

inductive blk_close_to :: "nat \<Rightarrow> blk_cfg \<Rightarrow> blk_cfg \<Rightarrow> bool" where
  to_done: "length fs = n \<Longrightarrow> blk_close_to n (Cfg fs LNone rf) (Cfg fs LNone rf)"
| to_leaf: "\<lbrakk> lf \<noteq> LNone; blk_close_leaf (Cfg fs lf rf) c1; blk_close_to n c1 c2 \<rbrakk> \<Longrightarrow>
    blk_close_to n (Cfg fs lf rf) c2"
| to_pop: "\<lbrakk> n < length fs; blk_close_to n (Cfg (blk_pop fs) LNone rf) c2 \<rbrakk> \<Longrightarrow>
    blk_close_to n (Cfg fs LNone rf) c2"

subsection \<open>Continuation matching (appendix, phase 1, first step)\<close>

text \<open>Sections 5.1 and 5.2: the open containers are matched from the outermost
  one inwards; the first container that does not continue stops the matching.  A
  block quote needs its marker; a list always continues (its items decide); a list
  item needs enough indentation, or a blank line provided the item already has
  content (an item can begin with at most one blank line).  Each frame is told
  whether something is open inside it.\<close>

fun blk_mat1 :: "blk_frame \<Rightarrow> bool \<Rightarrow> blk_ln \<Rightarrow> blk_ln option" where
  "blk_mat1 (FDoc ks) hc l = Some l"
| "blk_mat1 (FQuote ks) hc l = blk_quote_next l"
| "blk_mat1 (FList k s its g) hc l = Some l"
| "blk_mat1 (FItem need ks g) hc l =
    (if blk_blank (snd l) then (if hc \<or> ks \<noteq> [] then Some (blk_skip (blk_ind l) l) else None)
     else if need \<le> blk_ind l then Some (blk_skip need l) else None)"

fun blk_matchl :: "blk_frame list \<Rightarrow> blk_leaf \<Rightarrow> blk_ln \<Rightarrow> nat \<times> blk_ln" where
  "blk_matchl [] lf l = (0, l)"
| "blk_matchl (f # fs) lf l =
    (case blk_mat1 f (fs \<noteq> [] \<or> lf \<noteq> LNone) l of
       None \<Rightarrow> (0, l)
     | Some l' \<Rightarrow> (case blk_matchl fs lf l' of (k, l'') \<Rightarrow> (Suc k, l'')))"

text \<open>The open leaf continues only if all containers matched.  Fenced code
  always continues; indented code continues on an indented or blank line; HTML
  blocks of types 6 and 7 end before a blank line (section 4.6).  A paragraph is
  handled with the block starts because it can be interrupted.\<close>

definition blk_taken :: "blk_leaf \<Rightarrow> bool \<Rightarrow> blk_ln \<Rightarrow> bool" where
  "blk_taken lf allm l = (allm \<and>
     (case lf of
        LFence ch n i info ls \<Rightarrow> True
      | LIndent ls \<Rightarrow> 4 \<le> blk_ind l \<or> blk_blank (snd l)
      | LHtml t ls \<Rightarrow> t \<le> 5 \<or> \<not> spec_html_end t (snd l)
      | _ \<Rightarrow> False))"

definition blk_ip :: "blk_leaf \<Rightarrow> bool" where
  "blk_ip lf = (\<exists>ls. lf = LPara ls)"

text \<open>Section 4.3: a setext underline turns the open paragraph into a heading
  provided the paragraph keeps some text once its leading link reference
  definitions are removed.  The underline must continue the paragraph through all
  containers (it cannot be a lazy continuation line).\<close>

definition blk_setext :: "source list \<Rightarrow> blk_ln \<Rightarrow> nat \<Rightarrow> source \<Rightarrow> references \<Rightarrow> bool" where
  "blk_setext ls l lvl rest ds = (\<not> blk_blank (snd l) \<and> blk_ind l \<le> 3 \<and>
      blk_underline (blk_rest l) lvl \<and> spec_definitions (blk_para_text ls) ds rest \<and> rest \<noteq> [])"

definition blk_setext_at :: "blk_leaf \<Rightarrow> bool \<Rightarrow> blk_ln \<Rightarrow> bool" where
  "blk_setext_at lf allm l = (allm \<and> (\<exists>ls lvl rest ds. lf = LPara ls \<and> blk_setext ls l lvl rest ds))"

subsection \<open>Effects of a start chain\<close>

text \<open>The innermost matched container is the parent of the new block.  A list
  that is matched but gets a child other than a sibling item is closed first.\<close>

definition blk_keep :: "blk_frame list \<Rightarrow> nat \<Rightarrow> blk_open list \<Rightarrow> nat" where
  "blk_keep fs k os =
    (case rev fs ! (k - 1) of
       FList key st its g \<Rightarrow>
         (case os of OItem key' st' need' # os' \<Rightarrow> if key' = key then k else k - 1 | _ \<Rightarrow> k - 1)
     | _ \<Rightarrow> k)"

primrec blk_push :: "blk_open list \<Rightarrow> blk_frame list \<Rightarrow> blk_frame list" where
  "blk_push [] fs = fs"
| "blk_push (x # os) fs = blk_push os
     (case x of
        OQuote \<Rightarrow> FQuote [] # fs
      | OItem key st need \<Rightarrow> FItem need [] False #
          (case fs of
             FList key' st' its g # fs' \<Rightarrow> if key' = key then fs else FList key st [] False # fs
           | _ \<Rightarrow> FList key st [] False # fs))"

fun blk_term_eff :: "blk_term \<Rightarrow> blk_ln \<Rightarrow> blk_cfg \<Rightarrow> blk_cfg" where
  "blk_term_eff t l (Cfg (f # fs) lf rf) =
    (case t of
       TNone \<Rightarrow> Cfg (f # fs) lf rf
     | TText \<Rightarrow> Cfg (f # fs) (LPara [blk_rest l]) rf
     | TAtx lvl body \<Rightarrow> Cfg (blk_add (Heading lvl body) f # fs) LNone rf
     | TFence ch n i info \<Rightarrow> Cfg (f # fs) (LFence ch n i info []) rf
     | THtml ty \<Rightarrow>
         if ty \<le> 5 \<and> spec_html_end ty (snd l)
         then Cfg (blk_add (RawBlock (blk_lines [snd l])) f # fs) LNone rf
         else Cfg (f # fs) (LHtml ty [snd l]) rf
     | TThematic \<Rightarrow> Cfg (blk_add ThematicBreak f # fs) LNone rf
     | TIndent \<Rightarrow> Cfg (f # fs) (LIndent [snd (blk_skip 4 l)]) rf)"
| "blk_term_eff t l c = c"

definition blk_top_gap :: "blk_cfg \<Rightarrow> bool" where
  "blk_top_gap c = (case cfs c of FQuote ks # fs \<Rightarrow> False | _ \<Rightarrow> True)"

subsection \<open>The line step\<close>

text \<open>One line (without line ending) is incorporated into the open-block tree.
  The columns start at 0 in the document.  After the step the blank-line flags
  of all open items and lists record whether this line was blank; a blank line
  counts only if it is not the marker line of a block quote, not inside fenced
  code, and does not just open an empty list item (section 5.3).

  The rules are ordered by exclusion: leaf continuation, setext underline,
  new blocks (a chain of container starts and a leaf start or text), lazy and
  ordinary paragraph continuation, blank lines.\<close>

inductive blk_line :: "blk_cfg \<Rightarrow> source \<Rightarrow> blk_cfg \<Rightarrow> bool" where
  line_fence_close: "\<lbrakk> blk_matchl (rev fs) (LFence ch n i info ls) (0, line) = (length fs, l1);
      blk_ind l1 \<le> 3; blk_fence_close ch n (blk_rest l1);
      blk_close_leaf (Cfg fs (LFence ch n i info ls) rf) c1 \<rbrakk> \<Longrightarrow>
    blk_line (Cfg fs (LFence ch n i info ls) rf) line (blk_flag False c1)"
| line_fence_text: "\<lbrakk> blk_matchl (rev fs) (LFence ch n i info ls) (0, line) = (length fs, l1);
      \<not> (blk_ind l1 \<le> 3 \<and> blk_fence_close ch n (blk_rest l1)) \<rbrakk> \<Longrightarrow>
    blk_line (Cfg fs (LFence ch n i info ls) rf) line
      (blk_flag False (Cfg fs (LFence ch n i info (ls @ [snd (blk_skip i l1)])) rf))"
| line_indent_text: "\<lbrakk> blk_matchl (rev fs) (LIndent ls) (0, line) = (length fs, l1);
      4 \<le> blk_ind l1 \<or> blk_blank (snd l1) \<rbrakk> \<Longrightarrow>
    blk_line (Cfg fs (LIndent ls) rf) line
      (blk_flag (blk_blank (snd l1)) (Cfg fs (LIndent (ls @ [snd (blk_skip 4 l1)])) rf))"
| line_html_text: "\<lbrakk> blk_matchl (rev fs) (LHtml t ls) (0, line) = (length fs, l1);
      \<not> spec_html_end t (snd l1) \<rbrakk> \<Longrightarrow>
    blk_line (Cfg fs (LHtml t ls) rf) line
      (blk_flag (blk_blank (snd l1)) (Cfg fs (LHtml t (ls @ [snd l1])) rf))"
| line_html_end: "\<lbrakk> blk_matchl (rev fs) (LHtml t ls) (0, line) = (length fs, l1);
      t \<le> 5; spec_html_end t (snd l1);
      blk_close_leaf (Cfg fs (LHtml t (ls @ [snd l1])) rf) c1 \<rbrakk> \<Longrightarrow>
    blk_line (Cfg fs (LHtml t ls) rf) line (blk_flag False c1)"
| line_setext: "\<lbrakk> blk_matchl (rev fs) (LPara ls) (0, line) = (length fs, l1);
      blk_setext ls l1 lvl rest ds; fs = f # fs' \<rbrakk> \<Longrightarrow>
    blk_line (Cfg fs (LPara ls) rf) line
      (blk_flag False (Cfg (blk_add (Heading lvl rest) f # fs') LNone (rf @ ds)))"
| line_start: "\<lbrakk> blk_matchl (rev fs) lf (0, line) = (k, l1);
      \<not> blk_taken lf (k = length fs) l1; \<not> blk_setext_at lf (k = length fs) l1;
      blk_chain (blk_ip lf \<and> k = length fs) (blk_ip lf) l1 os t l2;
      os \<noteq> [] \<or> (t \<noteq> TNone \<and> (t = TText \<longrightarrow> \<not> blk_ip lf));
      blk_close_to (blk_keep fs k os) (Cfg fs lf rf) (Cfg (f1 # fs2) LNone rf1) \<rbrakk> \<Longrightarrow>
    blk_line (Cfg fs lf rf) line
      (blk_flag False (blk_term_eff t l2 (Cfg (blk_push os (blk_mark f1 # fs2)) LNone rf1)))"
| line_continue: "\<lbrakk> blk_matchl (rev fs) (LPara ls) (0, line) = (k, l1);
      \<not> blk_blank (snd l1); \<not> blk_start1 (k = length fs) True l1;
      \<not> blk_setext_at (LPara ls) (k = length fs) l1 \<rbrakk> \<Longrightarrow>
    blk_line (Cfg fs (LPara ls) rf) line
      (blk_flag False (Cfg fs (LPara (ls @ [blk_rest l1])) rf))"
| line_blank: "\<lbrakk> blk_matchl (rev fs) lf (0, line) = (k, l1);
      \<not> blk_taken lf (k = length fs) l1; blk_blank (snd l1);
      blk_close_to k (Cfg fs lf rf) c1 \<rbrakk> \<Longrightarrow>
    blk_line (Cfg fs lf rf) line (blk_flag (blk_top_gap c1) c1)"

inductive blk_run :: "blk_cfg \<Rightarrow> source list \<Rightarrow> blk_cfg \<Rightarrow> bool" where
  run_nil: "blk_run c [] c"
| run_cons: "\<lbrakk> blk_line c l c1; blk_run c1 ls c2 \<rbrakk> \<Longrightarrow> blk_run c (l # ls) c2"

subsection \<open>Interface\<close>

text \<open>All blocks are closed at the end of the input (sections 4.5, 4.6: unclosed
  fenced code and HTML blocks end with their container or the document).  The
  result is the outline plus all link reference definitions in document order.\<close>

definition spec_blocks :: "source list \<Rightarrow> outline \<Rightarrow> references \<Rightarrow> bool" where
  "spec_blocks ls out refs =
     (\<exists>c. blk_run (Cfg [FDoc []] LNone []) ls c \<and>
          blk_close_to 1 c (Cfg [FDoc out] LNone refs))"

end
