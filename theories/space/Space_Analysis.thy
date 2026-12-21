theory Space_Analysis
imports Paper Linear_Tape Bracket_Space Delimiter_Space
begin

text \<open>Encode the scanner and its references over finite alphabets. The estimates below
  charge saved positions, pending delimiters and decoded fields to the same source.\<close>

text \<open>Export the normalization machine and its observations to Scala for the local tape
  regression tests.\<close>
export_code normDelta normStart stepL tape_size result control in Scala
 module_name LinearTape file_prefix "LinearTape"

section \<open>Lossless encoding of the live bracket stack\<close>

text \<open>The newest opening bracket is first. Reading down the stack, raw
suffix lengths increase, while piece heights and epochs decrease. Three
unary differences and a flag per entry encode all fields. An extra entry
records the current position, height and epoch. The shared source is
required once, no matter how many brackets are open.\<close>

text \<open>Choose symbols for bracket flags and relative position counters.\<close>
datatype bracket_cell = AdvanceRaw | LowerHeight | LowerEpoch | BracketFlag bool

text \<open>Give relative bracket records a finite alphabet independent of nesting depth. Used
  in scanner_cells_finite.\<close>
lemma bracket_alphabet_finite: "finite (UNIV :: bracket_cell set)"
proof -
 have eq: "(UNIV :: bracket_cell set) =
      {AdvanceRaw, LowerHeight, LowerEpoch, BracketFlag True, BracketFlag False}"
   by (rule set_eqI, rename_tac x, case_tac x) auto
 show ?thesis by (subst eq) simp
qed

text \<open>Relate successive openings so differences can replace absolute positions.\<close>
fun bracket_chain :: "glyphs \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bracket list \<Rightarrow> bool" where
 "bracket_chain src r h e [] = True"
| "bracket_chain src r h e (Bracket ys k img j # bs) =
    (r \<le> length ys \<and> length ys \<le> length src \<and>
     drop (length src - length ys) src = ys \<and> k \<le> h \<and> j \<le> e \<and>
     bracket_chain src (length ys) k j bs)"

text \<open>Write a chain of bracket records as successive differences.\<close>
fun store_chain :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bracket list \<Rightarrow> bracket_cell list" where
 "store_chain r h e [] = []"
| "store_chain r h e (Bracket ys k img j # bs) =
    replicate (length ys-r) AdvanceRaw @ replicate (h-k) LowerHeight @
    replicate (e-j) LowerEpoch @ BracketFlag img # store_chain (length ys) k j bs"

text \<open>Reconstruct saved brackets by accumulating relative offsets.\<close>
fun read_chain :: "glyphs \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bracket_cell list \<Rightarrow> bracket list" where
 "read_chain src r h e [] = []"
| "read_chain src r h e (AdvanceRaw # w) = read_chain src (Suc r) h e w"
| "read_chain src r h e (LowerHeight # w) = read_chain src r (h-1) e w"
| "read_chain src r h e (LowerEpoch # w) = read_chain src r h (e-1) w"
| "read_chain src r h e (BracketFlag img # w) =
    Bracket (drop (length src-r) src) h img e # read_chain src r h e w"

text \<open>Read the source-distance counter before the remaining bracket fields. Used in
  bracket_chain_inverse.\<close>
lemma read_raw_steps:
 "read_chain src r h e (replicate n AdvanceRaw @ w) = read_chain src (r+n) h e w"
 by (induction n arbitrary: r) simp_all

text \<open>Read the difference between saved piece heights. Used in bracket_chain_inverse.\<close>
lemma read_height_steps:
 "read_chain src r h e (replicate n LowerHeight @ w) = read_chain src r (h-n) e w"
 by (induction n arbitrary: h) (simp_all add: diff_diff_left)

text \<open>Read the epoch difference used to track link eligibility. Used in
  bracket_chain_inverse.\<close>
lemma read_epoch_steps:
 "read_chain src r h e (replicate n LowerEpoch @ w) = read_chain src r h (e-n) w"
 by (induction n arbitrary: e) (simp_all add: diff_diff_left)

text \<open>Recover an ordered bracket chain from its relative representation. Used in
  scanner_bracket_bound.\<close>
theorem bracket_chain_inverse:
 assumes "bracket_chain src r h e bs"
 shows "read_chain src r h e (store_chain r h e bs) = bs"
 using assms
proof (induction bs arbitrary: r h e)
 case Nil
 then show ?case by simp
next
 case (Cons b bs)
 obtain ys k img j where b: "b = Bracket ys k img j" by (cases b) simp
 have rh: "r \<le> length ys" "k \<le> h" "j \<le> e"
    "drop (length src - length ys) src = ys" "bracket_chain src (length ys) k j bs"
    using Cons.prems by (simp_all add: b)
 have arith: "r+(length ys-r) = length ys" "h-(h-k) = k" "e-(e-j) = j"
    using rh by arith+
 show ?case using Cons.IH[OF rh(5)]
   by (simp add: b read_raw_steps read_height_steps read_epoch_steps arith rh(4))
qed

text \<open>Sum successive differences so one source length, height and epoch pay for all
  records. Used in scanner_bracket_bound.\<close>
theorem bracket_chain_size:
 assumes "bracket_chain src r h e bs"
 shows "length (store_chain r h e bs) \<le> length src-r + h + e + length bs"
 using assms
proof (induction bs arbitrary: r h e)
 case Nil
 then show ?case by simp
next
 case (Cons b bs)
 obtain ys k img j where b: "b = Bracket ys k img j" by (cases b) simp
 have rh: "bracket_chain src (length ys) k j bs" using Cons.prems by (simp add: b)
 show ?case using Cons.IH[OF rh] Cons.prems by (simp add: b; arith)
qed

text \<open>Use the present scanner position as the anchor for older brackets.\<close>
abbreviation bracket_view where
 "bracket_view s \<equiv> Bracket (suffixI s) (heightI s) False (epoch s) # brackets s"

text \<open>Serialize the scanner's openers relative to the source and current position.\<close>
definition bracket_code where
 "bracket_code xs s = store_chain 0 (length xs) (length xs) (bracket_view s)"

text \<open>Recover the bracket stack using the source as shared storage.\<close>
definition read_brackets where
 "read_brackets xs w = read_chain xs 0 (length xs) (length xs) w"

section \<open>Reachability under the actual inline scanner\<close>

text \<open>Require an outstanding run to agree with its delimiter metadata.\<close>
fun run_canonical :: "piece \<Rightarrow> bool" where
 "run_canonical (Node v) = True"
| "run_canonical (Run d k) = ((mark d = 42 \<or> mark d = 95) \<and> initial d = k)"

text \<open>Combine bracket ordering, height and epoch constraints for scanner induction.\<close>
definition bracket_inv :: "glyphs \<Rightarrow> nat \<Rightarrow> scanner \<Rightarrow> bool" where
 "bracket_inv src n s =
    ((\<exists>p. src = p @ suffixI s) \<and> heightI s = length (pieces s) \<and>
     heightI s \<le> n \<and> epoch s \<le> n \<and> length (brackets s) \<le> n \<and>
     bracket_chain src (length (suffixI s)) (heightI s) (epoch s) (brackets s) \<and>
     (\<forall>p\<in>set (pieces s). run_canonical p))"

text \<open>Relax the anchor constraints without losing the ordering of older brackets. Used in
  push_chain.\<close>
lemma chain_weaken:
 assumes "bracket_chain src r h e bs" "r' \<le> r" "h \<le> h'" "e \<le> e'"
 shows "bracket_chain src r' h' e' bs"
proof (cases bs)
 case Nil
 then show ?thesis by simp
next
 case (Cons b bs')
 then show ?thesis using assms by (cases b) (auto intro: order_trans)
qed

text \<open>Extract the suffix information needed to compare adjacent source positions. Used in
  front_dataW.\<close>
lemma suffix_component:
 assumes "\<exists>pre. xs = pre @ ys"
 shows "length ys \<le> length xs" "drop (length xs - length ys) xs = ys"
 using assms by auto

text \<open>Compose successive suffix comparisons across multiple openers. Used in push_chain.\<close>
lemma suffix_compose:
 assumes "\<exists>pre. xs = pre @ ys" "\<exists>pre. ys = pre @ zs"
 shows "\<exists>pre. xs = pre @ zs"
proof -
 obtain p q where "xs = p @ ys" "ys = q @ zs" using assms by blast
 then show ?thesis by (intro exI[of _ "p @ q"]) simp
qed

text \<open>Preserve bracket ordering when a new piece is pushed. Used in close_chain.\<close>
lemma push_chain:
 assumes inv: "bracket_inv src n s" and canon: "run_canonical p"
     and sub: "\<exists>q. suffixI s = q @ ys"
 shows "bracket_inv src (Suc n) (pushPiece s p c ys)"
proof -
 have sub': "\<exists>q. src = q @ ys"
   using suffix_compose[OF _ sub] inv unfolding bracket_inv_def by blast
 have ch: "bracket_chain src (length ys) (Suc (heightI s)) (epoch s) (brackets s)"
   by (rule chain_weaken[where r="length (suffixI s)" and h="heightI s" and e="epoch s"])
      (use inv suffix_component(1)[OF sub] in \<open>auto simp: bracket_inv_def\<close>)
 show ?thesis using inv canon sub' ch by (auto simp: bracket_inv_def pushPiece_def)
qed

text \<open>Attach a new opening position to the ordered chain. Used in scanner_chain_next.\<close>
lemma open_chain:
 assumes inv: "bracket_inv src n s" and sub: "\<exists>q. suffixI s = q @ ys"
 shows "bracket_inv src (Suc n) (openBracket s img ys)"
proof -
 have sub': "\<exists>q. src = q @ ys"
   using suffix_compose[OF _ sub] inv unfolding bracket_inv_def by blast
 have sub'': "\<exists>q. src = q @ tl ys" by (rule suffix_compose[OF sub']) (cases ys, auto)
 have ch: "bracket_chain src (length ys) (heightI s) (epoch s) (brackets s)"
   by (rule chain_weaken[where r="length (suffixI s)" and h="heightI s" and e="epoch s"])
      (use inv suffix_component(1)[OF sub] in \<open>auto simp: bracket_inv_def\<close>)
 show ?thesis using inv sub'' ch suffix_component[OF sub']
   by (auto simp: bracket_inv_def openBracket_def Let_def)
qed

text \<open>Recover ordering after removing the most recent checkpoint. Used in close_chain.\<close>
lemma pop_chain:
 assumes inv: "bracket_inv src n s"
   and top: "brackets s = Bracket raw k img j # bs"
   and sub: "\<exists>q. suffixI s = q @ ys"
 shows "bracket_inv src (Suc n)
          (Scan ys 93 (Node v # pieces s) (Suc (heightI s)) bs (epoch s))"
       "bracket_inv src (Suc n)
          (Scan ys c (Node v # drop (heightI s-k) (pieces s)) (Suc k) bs
                (if img then epoch s else Suc (epoch s)))"
proof -
 have sub': "\<exists>q. src = q @ ys"
   using suffix_compose[OF _ sub] inv unfolding bracket_inv_def by blast
 have ch: "bracket_chain src (length raw) k j bs" "k \<le> heightI s"
     "j \<le> epoch s" "length (suffixI s) \<le> length raw"
     using inv top by (simp_all add: bracket_inv_def)
 have y: "length ys \<le> length raw" using suffix_component(1)[OF sub] ch(4) by simp
 have cc: "bracket_chain src (length ys) (Suc (heightI s)) (epoch s) bs"
     "bracket_chain src (length ys) (Suc k) (if img then epoch s else Suc (epoch s)) bs"
    by (rule chain_weaken[OF ch(1) y]; use ch(2,3) in \<open>auto split: if_splits\<close>)+
 have hh: "length (drop (heightI s-k) (pieces s)) = k"
    using inv ch(2) unfolding bracket_inv_def by (simp; arith)
 have cp: "\<forall>p\<in>set (drop (heightI s-k) (pieces s)). run_canonical p"
    using inv set_drop_subset[of "heightI s-k" "pieces s"] unfolding bracket_inv_def by blast
 show "bracket_inv src (Suc n)
          (Scan ys 93 (Node v # pieces s) (Suc (heightI s)) bs (epoch s))"
   using inv sub' cc(1) top by (simp add: bracket_inv_def)
 show "bracket_inv src (Suc n)
          (Scan ys c (Node v # drop (heightI s-k) (pieces s)) (Suc k) bs
                (if img then epoch s else Suc (epoch s)))"
   using inv sub' cc(2) top cp ch(2) by (auto simp: bracket_inv_def hh split: if_splits)
qed

text \<open>Preserve the chain invariant when processing a closing bracket. Used in
  scanner_chain_next.\<close>
lemma close_chain:
 assumes inv: "bracket_inv src n s"
   and sub: "\<exists>q. suffixI s = q @ suffixI (closeBracket t ks s cs)"
 shows "bracket_inv src (Suc n) (closeBracket t ks s cs)"
proof (cases "brackets s")
 case Nil
 have h: "\<exists>q. suffixI s = q @ cs" using sub Nil by (simp add: closeBracket_def pushPiece_def)
 show ?thesis unfolding closeBracket_def Nil by (simp add: push_chain[OF inv _ h])
next
 case (Cons b bs)
 obtain raw k img j where "b=Bracket raw k img j" by (cases b) simp
 with Cons have top: "brackets s = Bracket raw k img j # bs" by simp
 let ?try = "if img \<or> j=epoch s then linkEnd t ks raw cs else None"
 show ?thesis
 proof (cases ?try)
  case None
  have h: "\<exists>q. suffixI s = q @ cs" using sub by (simp add: closeBracket_def top Let_def None)
  show ?thesis by (simp add: closeBracket_def top Let_def None pop_chain(1)[OF inv top h])
 next
  case (Some z)
  obtain d c ys where z: "z=((d,c),ys)" by (metis prod.exhaust)
  have h: "\<exists>q. suffixI s = q @ ys" using sub by (simp add: closeBracket_def top Let_def Some z)
  show ?thesis by (simp add: closeBracket_def top Let_def Some z pop_chain(2)[OF inv top h])
 qed
qed

text \<open>Combine the opening, closing and ordinary cases for one scan step. Used in
  scanner_chain_all.\<close>
lemma scanner_chain_next:
 assumes inv: "bracket_inv src n s" and eq: "suffixI s = c # cs"
   and step: "\<exists>zs. cs = zs @ suffixI (nextInline t ks s c cs)"
 shows "bracket_inv src (Suc n) (nextInline t ks s c cs)"
proof -
 have arm: "(\<exists>q. suffixI s = q @ suffixI z) \<longrightarrow> bracket_inv src (Suc n) z"
   if "z = nextInline t ks s c cs" for z
 proof -
  have push: "(\<exists>q. suffixI s = q @ suffixI (pushPiece s p a ys)) \<longrightarrow>
             bracket_inv src (Suc n) (pushPiece s p a ys)"
    if "run_canonical p" for p a ys
    using push_chain[OF inv that, of ys a] by (simp add: pushPiece_def)
  have open1: "bracket_inv src (Suc n) (openBracket s True cs)"
    by (rule open_chain[OF inv]) (rule exI[of _ "[c]"], simp add: eq)
  have open2: "bracket_inv src (Suc n) (openBracket s False (c#cs))"
    by (rule open_chain[OF inv]) (rule exI[of _ "[]"], simp add: eq)
  have open91: "c=91 \<Longrightarrow> bracket_inv src (Suc n) (openBracket s False (91#cs))"
    using open2 by simp
  have close: "(\<exists>q. suffixI s = q @ suffixI (closeBracket t ks s cs)) \<longrightarrow>
             bracket_inv src (Suc n) (closeBracket t ks s cs)"
    by (intro impI, rule close_chain[OF inv], assumption)
  show ?thesis unfolding that
    by (simp add: nextInline_def plainStep_def markerStep_def angleStep_def codeStep_def
        spaceStep_def Let_def open1 open2 open91 push close classify_def
        split: if_splits option.splits prod.splits)
 qed
 have sub: "\<exists>q. suffixI s = q @ suffixI (nextInline t ks s c cs)"
   by (rule suffix_compose[OF _ step]) (rule exI[of _ "[c]"], simp add: eq)
 show ?thesis using arm[of "nextInline t ks s c cs"] sub by simp
qed

text \<open>Iterate the bracket invariant from the initial scanner. Used in front_dataW.\<close>
lemma scanner_chain_all:
 assumes step: "\<And>s c cs. \<exists>zs. cs = zs @ suffixI (nextInline t ks s c cs)"
     and inv: "bracket_inv src m s"
 shows "bracket_inv src (m+n) (scanState n t ks s)"
 using inv
proof (induction n arbitrary: m s)
 case 0
 then show ?case by simp
next
 case (Suc n)
 show ?case
 proof (cases "suffixI s")
  case Nil
  then show ?thesis using Suc.prems by (auto simp: bracket_inv_def)
 next
  case (Cons c cs)
  have ih: "bracket_inv src (Suc m + n) (scanState n t ks (nextInline t ks s c cs))"
    using Suc.IH[OF scanner_chain_next[OF Suc.prems Cons step]] .
  then show ?thesis by (simp add: Cons)
 qed
qed

text \<open>Bound the complete chain of saved openers by charging successive differences rather
  than storing a separate copy of each suffix. Used in next_fieldsL.\<close>
theorem scanner_bracket_bound:
 assumes step: "\<And>s c cs. \<exists>zs. cs = zs @ suffixI (nextInline t ks s c cs)"
    and n: "n \<le> length xs"
    and state: "s = scanState n t ks (Scan xs lf [] 0 [] 0)"
 shows "read_brackets xs (bracket_code xs s) = bracket_view s"
       "length (bracket_code xs s) \<le> 4 * length xs + 1"
       "heightI s = length (pieces s)"
       "\<forall>p\<in>set (pieces s). run_canonical p"
proof -
 have start: "bracket_inv xs 0 (Scan xs lf [] 0 [] 0)" by (simp add: bracket_inv_def)
 have inv: "bracket_inv xs n s" using scanner_chain_all[OF step start, of n] by (simp add: state)
 have sub: "\<exists>q. xs = q @ suffixI s" using inv unfolding bracket_inv_def by blast
 have bc: "bracket_chain xs 0 (length xs) (length xs) (bracket_view s)"
    using inv n suffix_component[OF sub] unfolding bracket_inv_def by (simp; arith)
 show "read_brackets xs (bracket_code xs s) = bracket_view s"
    unfolding read_brackets_def bracket_code_def by (rule bracket_chain_inverse[OF bc])
 show "length (bracket_code xs s) \<le> 4 * length xs + 1"
    using bracket_chain_size[OF bc] inv n unfolding bracket_code_def bracket_inv_def by (simp; arith)
 show "heightI s = length (pieces s)" "\<forall>p\<in>set (pieces s). run_canonical p"
    using inv by (simp_all add: bracket_inv_def)
qed

section \<open>Single-entry access without decoding the whole stack\<close>

text \<open>The denotational inverse read_brackets produces all snapshots.
A scan of the same word can retrieve just one opening bracket or the
current position. Only at the selected entry is a source suffix formed.\<close>

text \<open>Decode the next link of a relative chain while preserving its tail.\<close>
fun read_one_chain :: "glyphs \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bracket_cell list \<Rightarrow> bracket option" where
 "read_one_chain src r h e i [] = None"
| "read_one_chain src r h e i (AdvanceRaw # w) = read_one_chain src (Suc r) h e i w"
| "read_one_chain src r h e i (LowerHeight # w) = read_one_chain src r (h-1) e i w"
| "read_one_chain src r h e i (LowerEpoch # w) = read_one_chain src r h (e-1) i w"
| "read_one_chain src r h e i (BracketFlag img # w) =
   (if i=0 then Some (Bracket (drop (length src-r) src) h img e)
    else read_one_chain src r h e (i-1) w)"

text \<open>Relate an indexed record read to indexing the fully decoded chain. Used in
  read_one_bracket_correct.\<close>
lemma read_one_chain_correct:
 "read_one_chain src r h e i w =
    (if i < length (read_chain src r h e w) then Some (read_chain src r h e w ! i) else None)"
proof (induction w arbitrary: r h e i)
 case Nil
 then show ?case by simp
next
 case (Cons a w)
 then show ?case by (cases a; cases i) simp_all
qed

text \<open>Read only the top opener needed for a closing bracket.\<close>
definition read_one_bracket where
 "read_one_bracket xs i w = read_one_chain xs 0 (length xs) (length xs) i w"

text \<open>Read one opener without reconstructing the older bracket records. Used in
  read_front_scan.\<close>
theorem read_one_bracket_correct:
 assumes "read_brackets xs w = bracket_view s"
 shows "read_one_bracket xs 0 w = Some (Bracket (suffixI s) (heightI s) False (epoch s))"
       "read_one_bracket xs (Suc i) w =
         (if i < length (brackets s) then Some (brackets s ! i) else None)"
  using assms unfolding read_brackets_def read_one_bracket_def by (simp_all add: read_one_chain_correct)

section \<open>Postfix code for inline syntax and the live piece stack\<close>

text \<open>Tags construct the values immediately below them on a stack.
There are no pointers, indices or length fields. The only variable-sized
payloads are words of scalar tokens and unary residual run widths.\<close>

text \<open>Provide tags, characters and delimiter fields for a serialized inline tree.\<close>
datatype span_cell = GlyphToken nat | BeginText | EndPlain | EndCode | EndHTML
  | EndBreak bool | EndEmph bool | EndDirect bool | EndIndirect bool
  | BeginNodes | AddNode | BeginStack | AddPiece | BeginWidth | IncWidth
  | EndWidth bool bool bool

text \<open>Restrict inline storage to permitted text and structural cells.\<close>
definition span_alphabet :: "nat set \<Rightarrow> span_cell set" where
 "span_alphabet A = image GlyphToken A \<union>
  {BeginText,EndPlain,EndCode,EndHTML,BeginNodes,AddNode,BeginStack,AddPiece,BeginWidth,IncWidth}
  \<union> image EndBreak UNIV \<union> image EndEmph UNIV \<union> image EndDirect UNIV \<union> image EndIndirect UNIV
  \<union> image (\<lambda>(b,c,d). EndWidth b c d) UNIV"

text \<open>Combine the finite text and tag alphabets for inline storage. Used in
  builds_finish.\<close>
lemma finite_span_alphabet: "finite A \<Longrightarrow> finite (span_alphabet A)" by (simp add: span_alphabet_def)

text \<open>Convert literal text into the character part of the span code.\<close>
primrec text_cells :: "glyphs \<Rightarrow> span_cell list" where
 "text_cells [] = [BeginText]"
| "text_cells (c#cs) = text_cells cs @ [GlyphToken c]"

text \<open>Distinguish embedded targets from reference keys in the inline code.\<close>
fun address_cells :: "bool \<Rightarrow> address \<Rightarrow> span_cell list" where
 "address_cells b (Direct (url,title)) = text_cells url @ text_cells title @ [EndDirect b]"
| "address_cells b (Indirect key) = text_cells key @ [EndIndirect b]"

text \<open>Frame a sequence of nodes for later reconstruction.\<close>
primrec node_sequence :: "span_cell list list \<Rightarrow> span_cell list" where
 "node_sequence [] = [BeginNodes]"
| "node_sequence (c # cs) = node_sequence cs @ c @ [AddNode]"

text \<open>Serialize one inline tree with its address and child data.\<close>
primrec enc_span :: "inline \<Rightarrow> span_cell list" where
 "enc_span (Plain s) = text_cells s @ [EndPlain]"
| "enc_span (InlineCode s) = text_cells s @ [EndCode]"
| "enc_span (InlineHTML s) = text_cells s @ [EndHTML]"
| "enc_span (Break b) = [EndBreak b]"
| "enc_span (Emphasis b xs) = node_sequence (map enc_span xs) @ [EndEmph b]"
| "enc_span (Link b d xs) = node_sequence (map enc_span xs) @ address_cells b d"

text \<open>Encode a forest of adjacent inline nodes.\<close>
definition enc_nodes where "enc_nodes xs = node_sequence (map enc_span xs)"

text \<open>Serialize pending inline nodes and unresolved runs together.\<close>
primrec enc_stack :: "stack \<Rightarrow> span_cell list" where
 "enc_stack [] = [BeginStack]"
| "enc_stack (p#ps) = enc_stack ps @
    (case p of Node v \<Rightarrow> enc_span v @ [AddPiece]
     | Run d k \<Rightarrow> BeginWidth # replicate k IncWidth @ [EndWidth (mark d = 42) (opens d) (closes d)])"

section \<open>A left inverse\<close>

text \<open>Represent partial results while decoding the span stream.\<close>
datatype span_value = TextValue glyphs | NodeValue inline | NodesValue "inline list"
  | StackValue stack | WidthValue nat

text \<open>Interpret a single span instruction on the decoder stack.\<close>
primrec act_span :: "span_cell \<Rightarrow> span_value list \<Rightarrow> span_value list" where
 "act_span (GlyphToken c) vs =
    (case vs of TextValue xs # rest \<Rightarrow> TextValue (c#xs)#rest | _ \<Rightarrow> [])"
| "act_span BeginText vs = TextValue []#vs"
| "act_span EndPlain vs =
    (case vs of TextValue s # rest \<Rightarrow> NodeValue (Plain s)#rest | _ \<Rightarrow> [])"
| "act_span EndCode vs =
    (case vs of TextValue s # rest \<Rightarrow> NodeValue (InlineCode s)#rest | _ \<Rightarrow> [])"
| "act_span EndHTML vs =
    (case vs of TextValue s # rest \<Rightarrow> NodeValue (InlineHTML s)#rest | _ \<Rightarrow> [])"
| "act_span (EndBreak b) vs = NodeValue (Break b)#vs"
| "act_span (EndEmph b) vs =
    (case vs of NodesValue xs # rest \<Rightarrow> NodeValue (Emphasis b xs)#rest | _ \<Rightarrow> [])"
| "act_span (EndDirect b) vs =
    (case vs of TextValue title # TextValue url # NodesValue xs # rest \<Rightarrow>
       NodeValue (Link b (Direct (url,title)) xs)#rest | _ \<Rightarrow> [])"
| "act_span (EndIndirect b) vs =
    (case vs of TextValue key # NodesValue xs # rest \<Rightarrow>
       NodeValue (Link b (Indirect key) xs)#rest | _ \<Rightarrow> [])"
| "act_span BeginNodes vs = NodesValue []#vs"
| "act_span AddNode vs =
    (case vs of NodeValue v # NodesValue xs # rest \<Rightarrow> NodesValue (v#xs)#rest | _ \<Rightarrow> [])"
| "act_span BeginStack vs = StackValue []#vs"
| "act_span AddPiece vs =
    (case vs of NodeValue v # StackValue ps # rest \<Rightarrow> StackValue (Node v#ps)#rest | _ \<Rightarrow> [])"
| "act_span BeginWidth vs = WidthValue 0#vs"
| "act_span IncWidth vs =
    (case vs of WidthValue k # rest \<Rightarrow> WidthValue (Suc k)#rest | _ \<Rightarrow> [])"
| "act_span (EndWidth star l r) vs =
    (case vs of WidthValue k # StackValue ps # rest \<Rightarrow>
       StackValue (Run (Delim (if star then 42 else 95) k l r) k#ps)#rest | _ \<Rightarrow> [])"

text \<open>Recover the original literal character sequence by interpreting its cells on the
  decoder stack. The simplifier applies this rule automatically.\<close>
lemma text_cells_inverse [simp]:
 "fold act_span (text_cells xs) vs = TextValue xs # vs"
 by (induction xs) (simp_all add: fold_append)

text \<open>Recover the original link address by interpreting its cells on the decoder stack.
  The simplifier applies this rule automatically.\<close>
lemma address_cells_inverse [simp]:
 "fold act_span (address_cells b d) (NodesValue xs#vs) = NodeValue (Link b d xs)#vs"
 by (cases d) (auto simp: fold_append split: prod.splits)

text \<open>Recover the original framed node sequence by interpreting its cells on the decoder
  stack. Used in enc_span_inverse.\<close>
lemma node_sequence_inverse:
 assumes ih: "\<And>x vs. x \<in> set xs \<Longrightarrow> fold act_span (enc_span x) vs = NodeValue x#vs"
 shows "fold act_span (node_sequence (map enc_span xs)) vs = NodesValue xs#vs"
 using ih by (induction xs) (simp_all add: fold_append)

text \<open>Recover the original inline tree by interpreting its cells on the decoder stack.
  Used in enc_nodes_inverse.\<close>
lemma enc_span_inverse:
 "fold act_span (enc_span x) vs = NodeValue x#vs"
proof (induction x arbitrary: vs)
 case (Emphasis b xs)
 then show ?case by (simp add: fold_append node_sequence_inverse[OF Emphasis.IH])
next
 case (Link b d xs)
 then show ?case by (simp add: fold_append node_sequence_inverse[OF Link.IH])
qed (simp_all add: fold_append)

text \<open>Recover the original inline forest by interpreting its cells on the decoder stack.
  Used in read_nodes_inverse.\<close>
lemma enc_nodes_inverse:
 "fold act_span (enc_nodes xs) vs = NodesValue xs#vs"
 unfolding enc_nodes_def by (rule node_sequence_inverse) (rule enc_span_inverse)

text \<open>Read a run width back from its repeated cells and terminating tag. Used in
  enc_stack_inverse.\<close>
lemma width_inverse:
 "fold act_span (replicate n IncWidth) (WidthValue k#vs) = WidthValue (n+k)#vs"
 by (induction n arbitrary: k) simp_all

text \<open>Recover the original stack of pending pieces by interpreting its cells on the
  decoder stack. Used in unpack_scan_inverse.\<close>
lemma enc_stack_inverse:
 assumes "\<forall>p\<in>set ps. run_canonical p"
 shows "fold act_span (enc_stack ps) vs = StackValue ps#vs"
 using assms
proof (induction ps)
 case Nil
 then show ?case by simp
next
 case (Cons p ps)
 show ?case
 proof (cases p)
  case (Node v)
  with Cons show ?thesis by (simp add: fold_append enc_span_inverse)
 next
  case (Run d k)
  with Cons show ?thesis by (cases d) (auto simp: fold_append width_inverse simp del: fold_replicate)
 qed
qed

section \<open>Linear size\<close>

text \<open>Relate the length of the encoded literal character sequence to its storage charge.
  The simplifier applies this rule automatically.\<close>
lemma length_text_cells [simp]: "length (text_cells xs) = length xs + 1" by (induction xs) simp_all

text \<open>Relate the length of the encoded link address to its storage charge. Used in
  length_enc_span.\<close>
lemma length_address_cells: "length (address_cells b d) \<le> address_mass d + 3"
 by (cases d) (auto split: prod.splits)

text \<open>Relate the length of the encoded framed node sequence to its storage charge. Used
  in length_enc_span.\<close>
lemma length_node_sequence:
 assumes ih: "\<And>x. x \<in> set xs \<Longrightarrow> length (enc_span x) + 1 \<le> 6 * span_mass x"
 shows "length (node_sequence (map enc_span xs)) \<le> 6 * nodes_mass xs + 1"
 using ih
proof (induction xs)
 case Nil
 then show ?case by simp
next
 case (Cons x xs)
 have h: "length (enc_span x) + 1 \<le> 6 * span_mass x" by (rule Cons.prems) simp
 have t: "length (node_sequence (map enc_span xs)) \<le> 6 * nodes_mass xs + 1"
    by (rule Cons.IH) (rule Cons.prems, simp)
 show ?case using h t by (simp; arith)
qed

text \<open>Relate the length of the encoded inline tree to its storage charge. Used in
  pieceL_bound.\<close>
lemma length_enc_span: "length (enc_span x) + 1 \<le> 6 * span_mass x"
proof (induction x)
 case (Emphasis b xs)
 have h: "length (node_sequence (map enc_span xs)) \<le> 6 * nodes_mass xs + 1"
   by (rule length_node_sequence, rule Emphasis.IH, assumption)
 show ?case using h by (simp; arith)
next
 case (Link b d xs)
 have h: "length (node_sequence (map enc_span xs)) \<le> 6 * nodes_mass xs + 1"
   by (rule length_node_sequence, rule Link.IH, assumption)
 show ?case using h length_address_cells[of b d] by (simp; arith)
qed (simp; arith)+

text \<open>Relate the length of the encoded inline forest to its storage charge. Used in
  bodyL_bound.\<close>
theorem length_enc_nodes: "length (enc_nodes xs) \<le> 6 * nodes_mass xs + 1"
 unfolding enc_nodes_def by (rule length_node_sequence) (rule length_enc_span)

text \<open>Relate the length of the encoded stack of pending pieces to its storage charge.
  Used in length_enc_scanner.\<close>
theorem length_enc_stack: "length (enc_stack ps) \<le> 6 * stack_mass ps + 1"
proof (induction ps)
 case Nil
 then show ?case by simp
next
 case (Cons p ps)
 show ?case
 proof (cases p)
  case (Node v)
  with Cons.IH length_enc_span[of v] show ?thesis by (simp; arith)
 next
  case (Run d k)
  with Cons.IH show ?thesis by (simp; arith)
 qed
qed

section \<open>Finite alphabet\<close>

text \<open>Constrain the characters appearing in a link address.\<close>
fun address_letters :: "address \<Rightarrow> nat set" where
 "address_letters (Direct (url,title)) = set url \<union> set title"
| "address_letters (Indirect key) = set key"

text \<open>Check the alphabet recursively through a span.\<close>
primrec span_letters :: "inline \<Rightarrow> nat set" where
 "span_letters (Plain s) = set s"
| "span_letters (InlineCode s) = set s"
| "span_letters (InlineHTML s) = set s"
| "span_letters (Break b) = {}"
| "span_letters (Emphasis b xs) = \<Union> (set (map span_letters xs))"
| "span_letters (Link b d xs) = address_letters d \<union> \<Union> (set (map span_letters xs))"

text \<open>Extend the alphabet check to a node or pending run.\<close>
fun piece_letters :: "piece \<Rightarrow> nat set" where
 "piece_letters (Node v) = span_letters v"
| "piece_letters (Run d k) = {mark d}"

text \<open>Require all nodes in a span sequence to carry allowed text.\<close>
abbreviation nodes_letters where "nodes_letters xs \<equiv> \<Union> (set (map span_letters xs))"

text \<open>Check every pending piece against the chosen alphabet.\<close>
abbreviation stack_letters where "stack_letters ps \<equiv> \<Union> (set (map piece_letters ps))"

text \<open>Place every combination of run flags in the width-tag alphabet. The simplifier
  applies this rule automatically.\<close>
lemma width_tag [simp]:
 "EndWidth b c d \<in> image (\<lambda>(b,c,d). EndWidth b c d) UNIV"
 by (rule image_eqI[where x="(b,c,d)"]) simp_all

text \<open>Admit the fixed structural markers into the span alphabet. The simplifier applies
  this rule automatically.\<close>
lemma tag_cells [simp]:
 "BeginText \<in> span_alphabet A" "EndPlain \<in> span_alphabet A"
 "EndCode \<in> span_alphabet A" "EndHTML \<in> span_alphabet A"
 "BeginNodes \<in> span_alphabet A" "AddNode \<in> span_alphabet A"
 "BeginStack \<in> span_alphabet A" "AddPiece \<in> span_alphabet A"
 "BeginWidth \<in> span_alphabet A" "IncWidth \<in> span_alphabet A"
 "EndBreak b \<in> span_alphabet A" "EndEmph b \<in> span_alphabet A"
 "EndDirect b \<in> span_alphabet A" "EndIndirect b \<in> span_alphabet A"
 "EndWidth b c d \<in> span_alphabet A"
 "GlyphToken x \<in> span_alphabet A \<longleftrightarrow> x \<in> A" by (auto simp: span_alphabet_def)

text \<open>Restrict the cells emitted for a literal character sequence to the chosen inline
  alphabet. Used in address_cells_alphabet.\<close>
lemma text_cells_alphabet:
 "set xs \<subseteq> A \<Longrightarrow> set (text_cells xs) \<subseteq> span_alphabet A" by (induction xs) auto

text \<open>Restrict the cells emitted for a link address to the chosen inline alphabet. Used
  in enc_span_alphabet.\<close>
lemma address_cells_alphabet:
 assumes h: "address_letters d \<subseteq> A"
 shows "set (address_cells b d) \<subseteq> span_alphabet A"
proof (cases d)
 case (Direct q)
 with h show ?thesis by (cases q) (simp add: text_cells_alphabet)
next
 case (Indirect key)
 with h show ?thesis by (simp add: text_cells_alphabet)
qed

text \<open>Restrict the cells emitted for a framed node sequence to the chosen inline
  alphabet. Used in enc_span_alphabet.\<close>
lemma node_sequence_alphabet:
 assumes ih: "\<And>x. x \<in> set xs \<Longrightarrow> span_letters x \<subseteq> A \<Longrightarrow> set (enc_span x) \<subseteq> span_alphabet A"
     and a: "nodes_letters xs \<subseteq> A"
 shows "set (node_sequence (map enc_span xs)) \<subseteq> span_alphabet A"
 using ih a
proof (induction xs)
 case Nil
 then show ?case by simp
next
 case (Cons x xs)
 have a: "span_letters x \<subseteq> A" "nodes_letters xs \<subseteq> A"
   using Cons.prems(2) by simp_all
 have h: "set (enc_span x) \<subseteq> span_alphabet A" by (rule Cons.prems(1)[OF _ a(1)]) simp
 have t: "set (node_sequence (map enc_span xs)) \<subseteq> span_alphabet A"
   by (rule Cons.IH[OF _ a(2)], rule Cons.prems(1)) simp_all
 show ?case by (simp add: h t)
qed

text \<open>Restrict the cells emitted for an inline tree to the chosen inline alphabet. Used
  in enc_nodes_alphabet.\<close>
lemma enc_span_alphabet:
 assumes h: "span_letters x \<subseteq> A"
 shows "set (enc_span x) \<subseteq> span_alphabet A"
 using h
proof (induction x)
 case (Emphasis b xs)
 have c: "nodes_letters xs \<subseteq> A" using Emphasis.prems by simp
 have h: "set (node_sequence (map enc_span xs)) \<subseteq> span_alphabet A"
   by (rule node_sequence_alphabet[OF _ c], rule Emphasis.IH) assumption+
 show ?case by (simp add: h)
next
 case (Link b d xs)
 have c: "nodes_letters xs \<subseteq> A" "address_letters d \<subseteq> A" using Link.prems by simp_all
 have h: "set (node_sequence (map enc_span xs)) \<subseteq> span_alphabet A"
   by (rule node_sequence_alphabet[OF _ c(1)], rule Link.IH) assumption+
 show ?case by (simp add: h address_cells_alphabet[OF c(2)])
qed (simp_all add: text_cells_alphabet)

text \<open>Restrict the cells emitted for an inline forest to the chosen inline alphabet. Used
  in finish_fieldsL.\<close>
theorem enc_nodes_alphabet:
 "nodes_letters xs \<subseteq> A \<Longrightarrow> set (enc_nodes xs) \<subseteq> span_alphabet A"
 unfolding enc_nodes_def by (rule node_sequence_alphabet) (rule enc_span_alphabet, assumption, assumption)

text \<open>Restrict the cells emitted for a stack of pending pieces to the chosen inline
  alphabet. Used in finish_fieldsL.\<close>
theorem enc_stack_alphabet:
 assumes h: "stack_letters ps \<subseteq> A"
 shows "set (enc_stack ps) \<subseteq> span_alphabet A"
 using h
proof (induction ps)
 case Nil
 then show ?case by simp
next
 case (Cons p ps)
 have a: "piece_letters p \<subseteq> A" "stack_letters ps \<subseteq> A"
    using Cons.prems by simp_all
 have rest: "set (enc_stack ps) \<subseteq> span_alphabet A" by (rule Cons.IH[OF a(2)])
 show ?case
 proof (cases p)
  case (Node v)
  have "span_letters v \<subseteq> A" using a(1) by (simp add: Node)
  then show ?thesis by (simp add: rest Node enc_span_alphabet)
 next
  case (Run d k)
  show ?thesis by (simp add: rest Run set_replicate_conv_if split: if_splits)
 qed
qed

section \<open>Finite delimiter metadata during reductions\<close>

text \<open>Only the residue of the initial width is inspected by the
multiple-of-three test. This quotient commutes with the actual reductions,
including partially consumed runs. Residual widths retain their unary cost
in the stack measure.\<close>

text \<open>Keep only the residue of the original length needed by the rule of three.\<close>
definition compact_delim where
 "compact_delim d = Delim (mark d) (initial d mod 3) (opens d) (closes d)"

text \<open>Reduce delimiter metadata without changing the text of a finished node.\<close>
fun compact_piece :: "piece \<Rightarrow> piece" where
 "compact_piece (Node v) = Node v"
| "compact_piece (Run d k) = Run (compact_delim d) k"

text \<open>Keep the flanking permissions when reducing the stored run length. The simplifier
  applies this rule automatically.\<close>
lemma compact_flags [simp]:
 "mark (compact_delim d) = mark d"
 "closes (compact_delim d) = closes d"
 "initial (compact_delim d) < 3" by (simp_all add: compact_delim_def)

text \<open>Preserve the multiple-of-three test with residue metadata. The simplifier applies
  this rule automatically.\<close>
lemma compact_matches [simp]:
 "(compact_delim a \<sim>\<^sub>d compact_delim b) = (a \<sim>\<^sub>d b)"
 by (simp add: matches_def compact_delim_def mod_add_eq)

text \<open>Recover the same literal text from compact pieces. The simplifier applies this rule
  automatically.\<close>
lemma compact_literal [simp]:
 "literalPiece (compact_piece p) = literalPiece p" by (cases p) simp_all

text \<open>Find the same matching opener after compacting the stack. Used in compact_close.\<close>
lemma compact_nearest:
 "nearest (map compact_piece ps) (compact_delim b) acc =
   map_option (\<lambda>(a,j,body,rs). (compact_delim a,j,body,map compact_piece rs)) (nearest ps b acc)"
proof (induction ps arbitrary: acc)
 case Nil
 then show ?case by simp
next
 case (Cons p ps)
 then show ?case by (cases p) (simp_all split: if_splits)
qed

text \<open>Preserve the outcome of pairing a closing run. Used in compact_reduce.\<close>
lemma compact_close:
 "closeRun n (compact_delim b) k (map compact_piece ps) =
    map compact_piece (closeRun n b k ps)"
proof (induction n arbitrary: k ps)
 case 0
 then show ?case by simp
next
 case (Suc n)
 show ?case
 proof (cases "nearest ps b []")
  case None
  then show ?thesis by (simp add: compact_nearest)
 next
  case (Some x)
  obtain a j body rest where x: "x=(a,j,body,rest)" by (metis prod.exhaust)
  show ?thesis using Some x
    by (simp add: compact_nearest Let_def Suc.IH[symmetric] split: if_splits)
 qed
qed

text \<open>Commute compaction with one reduction step. Used in compact_fold.\<close>
lemma compact_reduce:
 "reduce (map compact_piece ps) (compact_piece p) = map compact_piece (reduce ps p)"
 by (cases p) (simp_all add: compact_close split: if_splits)

text \<open>Extend the single-step correspondence along the reduction fold. Used in
  compact_resolve.\<close>
lemma compact_fold:
 "foldl reduce (map compact_piece s) (map compact_piece ps) =
    map compact_piece (foldl reduce s ps)"
 by (induction ps arbitrary: s) (simp_all add: compact_reduce)

text \<open>Show that compact metadata yields the same final inline nodes. Used in
  reduction_execution.\<close>
theorem compact_resolve: "resolveRuns (map compact_piece ps) = resolveRuns ps"
proof -
 have f: "foldl reduce [] (rev (map compact_piece ps)) = map compact_piece (foldl reduce [] (rev ps))"
   using compact_fold[of "[]" "rev ps"] by (simp add: rev_map)
 have g: "map literalPiece (map compact_piece xs) = map literalPiece xs" for xs
   by (induction xs) simp_all
 show ?thesis unfolding resolveRuns_def by (simp only: f g)
qed

section \<open>Bounded intermediate configurations of emphasis reduction\<close>

text \<open>Scan consumes one pending piece. Close and Find implement a closing
run and the search for a matching opener. Find retains the entire original
stack for the failure case, charging for both copies. Finish emits the final
sequence in reverse order. The remaining run widths and the fuel counter are
charged in unary. All calls between configurations are tail calls.\<close>

text \<open>Expose the stages of delimiter matching as explicit machine states.\<close>
datatype reduction =
    RScan stack stack
  | RClose nat delimiter nat stack stack
  | RFind nat delimiter nat stack stack stack "inline list"
  | RFinish stack "inline list"

text \<open>Identify the completed reduction with its resulting nodes.\<close>
abbreviation RDone where "RDone vs \<equiv> RFinish [] vs"

text \<open>Charge all live parts of a delimiter reduction at once.\<close>
fun reduction_mass :: "reduction \<Rightarrow> nat" where
 "reduction_mass (RScan ps todo) = stack_mass ps + stack_mass todo"
| "reduction_mass (RClose n b k ps todo) = n + Suc k + stack_mass ps + stack_mass todo"
| "reduction_mass (RFind n b k ps todo todoP acc) =
    n + Suc k + stack_mass ps + stack_mass todo + stack_mass todoP + nodes_mass acc"
| "reduction_mass (RFinish ps acc) = stack_mass ps + nodes_mass acc"

text \<open>Handle the opening run found by the backward search.\<close>
definition found_run :: "nat \<Rightarrow> delimiter \<Rightarrow> nat \<Rightarrow> stack \<Rightarrow>
    delimiter \<Rightarrow> nat \<Rightarrow> inline list \<Rightarrow> stack \<Rightarrow> reduction" where
 "found_run n b k todo a j body rest =
   (let strong = (j\<ge>2 \<and> k\<ge>2); w = (if strong then 2 else 1);
        tail = (if j>w then Run a (j-w)#rest else rest);
        reduced = Node (Emphasis strong body)#tail
    in if k>w then RClose n b (k-w) reduced todo else RScan reduced todo)"

text \<open>Move one step through the delimiter matching procedure.\<close>
fun red_next :: "reduction \<Rightarrow> reduction option" where
 "red_next (RScan ps []) = Some (RFinish ps [])"
| "red_next (RScan ps (Node v#todo)) = Some (RScan (Node v#ps) todo)"
| "red_next (RScan ps (Run b k#todo)) =
      Some (if closes b then RClose k b k ps todo else RScan (Run b k#ps) todo)"
| "red_next (RClose 0 b k ps todo) = Some (RScan ps todo)"
| "red_next (RClose (Suc n) b k ps todo) = Some (RFind n b k ps todo ps [])"
| "red_next (RFind n b k ps todo [] acc) = Some (RScan (Run b k#ps) todo)"
| "red_next (RFind n b k ps todo (Node v#rs) acc) = Some (RFind n b k ps todo rs (v#acc))"
| "red_next (RFind n b k ps todo (Run a j#rs) acc) =
      Some (if a \<sim>\<^sub>d b then found_run n b k todo a j acc rs
            else RFind n b k ps todo rs (literalPiece (Run a j)#acc))"
| "red_next (RFinish [] acc) = None"
| "red_next (RFinish (p#ps) acc) = Some (RFinish ps (literalPiece p#acc))"

text \<open>Every state along the reduction fits the indicated mass budget.\<close>

text \<open>Relate successive reduction states under a fixed mass bound.\<close>
inductive red_steps ::
  "nat \<Rightarrow> reduction \<Rightarrow> reduction \<Rightarrow> bool"
  ("_ \<turnstile>\<^sub>R _ \<longrightarrow>\<^sup>* _" [51, 51, 51] 50)
  for B where
  stop:
   "reduction_mass s \<le> B \<Longrightarrow>
    B \<turnstile>\<^sub>R s \<longrightarrow>\<^sup>* s"
| advance:
   "reduction_mass s \<le> B \<Longrightarrow>
    red_next s = Some t \<Longrightarrow>
     B \<turnstile>\<^sub>R t \<longrightarrow>\<^sup>* u \<Longrightarrow>
    B \<turnstile>\<^sub>R s \<longrightarrow>\<^sup>* u"

text \<open>Compare the charge of compact pieces with the original stack. Used in red_close.\<close>
lemma red_find:
 assumes fuel: "n \<le> K" and size: "stack_mass ps + Suc k + stack_mass todo \<le> K"
     and sub: "stack_mass rs + nodes_mass acc \<le> stack_mass ps"
     and cont:
       "(3*K) \<turnstile>\<^sub>R
          (case nearest rs b acc of
              None \<Rightarrow> RScan (Run b k#ps) todo
            | Some (a,j,body,rest) \<Rightarrow> found_run n b k todo a j body rest) \<longrightarrow>\<^sup>* u"
 shows "(3*K) \<turnstile>\<^sub>R (RFind n b k ps todo rs acc) \<longrightarrow>\<^sup>* u"
 using sub cont
proof (induction rs arbitrary: acc)
 case Nil
 have m: "reduction_mass (RFind n b k ps todo [] acc) \<le> 3*K"
   using fuel size Nil.prems(1) by (simp; arith)
 show ?case by (rule red_steps.advance[OF m red_next.simps(6)]) (use Nil.prems(2) in simp)
next
 case (Cons p rs)
 have m: "reduction_mass (RFind n b k ps todo (p#rs) acc) \<le> 3*K"
   using fuel size Cons.prems(1) by (simp; arith)
 have sub': "stack_mass rs + nodes_mass (literalPiece p#acc) \<le> stack_mass ps"
   using Cons.prems(1) by (simp; arith)
 show ?case
 proof (cases p)
  case (Node v)
  have a: "(3*K) \<turnstile>\<^sub>R (RFind n b k ps todo rs (literalPiece p#acc)) \<longrightarrow>\<^sup>* u"
    by (rule Cons.IH[OF sub']) (use Cons.prems(2) in \<open>simp add: Node\<close>)
  show ?thesis by (rule red_steps.advance[OF m _ a]) (simp add: Node)
 next
  case (Run a j)
  show ?thesis
  proof (cases "a \<sim>\<^sub>d b")
   case True
   have r: "(3*K) \<turnstile>\<^sub>R (found_run n b k todo a j acc rs) \<longrightarrow>\<^sup>* u"
     using Cons.prems(2) by (simp add: Run True)
   show ?thesis by (rule red_steps.advance[OF m _ r]) (simp add: Run True)
  next
   case False
   have r: "(3*K) \<turnstile>\<^sub>R (RFind n b k ps todo rs (literalPiece p#acc)) \<longrightarrow>\<^sup>* u"
     by (rule Cons.IH[OF sub']) (use Cons.prems(2) in \<open>simp add: Run False\<close>)
   show ?thesis by (rule red_steps.advance[OF m _ r]) (simp add: Run False)
  qed
 qed
qed

text \<open>Simulate the backward opener search with explicit reduction transitions. Used in
  red_scan.\<close>
lemma red_close:
 assumes fuel: "n \<le> K" and size: "stack_mass ps + Suc k + stack_mass todo \<le> K"
     and cont: "(3*K) \<turnstile>\<^sub>R (RScan (closeRun n b k ps) todo) \<longrightarrow>\<^sup>* u"
 shows "(3*K) \<turnstile>\<^sub>R (RClose n b k ps todo) \<longrightarrow>\<^sup>* u"
 using assms
proof (induction n arbitrary: k ps)
 case 0
 have m: "reduction_mass (RClose 0 b k ps todo) \<le> 3*K"
   using 0(2) by (simp; arith)
 show ?case by (rule red_steps.advance[OF m red_next.simps(4)]) (use 0(3) in simp)
next
 case (Suc n)
 have m: "reduction_mass (RClose (Suc n) b k ps todo) \<le> 3*K"
   using Suc.prems(1,2) by (simp; arith)
 have fuel': "n \<le> K" using Suc.prems(1) by arith
 show ?case
 proof (rule red_steps.advance[OF m red_next.simps(5)], rule red_find[OF fuel' Suc.prems(2)])
  show "stack_mass ps + nodes_mass [] \<le> stack_mass ps" by simp
 next
  show "(3*K) \<turnstile>\<^sub>R
            (case nearest ps b [] of
                None \<Rightarrow> RScan (Run b k#ps) todo
              | Some (a,j,body,rest) \<Rightarrow> found_run n b k todo a j body rest) \<longrightarrow>\<^sup>* u"
  proof (cases "nearest ps b []")
   case None
   then show ?thesis using Suc.prems(3) by simp
  next
   case (Some x)
   obtain a j body rest where x: "x = (a,j,body,rest)" by (metis prod.exhaust)
   let ?w = "if j\<ge>2 \<and> k\<ge>2 then 2 else (1::nat)"
   let ?rs = "Node (Emphasis (j\<ge>2 \<and> k\<ge>2) body) #
     (if j>?w then Run a (j-?w)#rest else rest)"
   have mass: "nodes_mass body + stack_mass rest + Suc j = stack_mass ps"
     using nearest_mass[of ps b "[]" a j body rest] Some x by simp
   have shrink: "stack_mass ?rs \<le> stack_mass ps"
     using mass by (simp split: if_splits; arith)
   have sz: "stack_mass ?rs + Suc (k-?w) + stack_mass todo \<le> K"
     using shrink Suc.prems(2) by arith
   have c: "(3*K) \<turnstile>\<^sub>R (RScan (if k>?w then closeRun n b (k-?w) ?rs else ?rs) todo) \<longrightarrow>\<^sup>* u"
     using Suc.prems(3) by (simp add: Some x Let_def)
   show ?thesis
   proof (cases "k>?w")
    case True
    have cr: "(3*K) \<turnstile>\<^sub>R (RScan (closeRun n b (k-?w) ?rs) todo) \<longrightarrow>\<^sup>* u"
      using c by (simp only: True if_True)
    from Suc.IH[OF fuel' sz cr] show ?thesis by (simp add: Some x found_run_def Let_def True)
   next
    case False
    with c show ?thesis by (simp add: Some x found_run_def Let_def)
   qed
  qed
 qed
qed

text \<open>Simulate the matching of a closing run under the reduction budget. Used in
  red_scan.\<close>
lemma red_finish:
 "stack_mass ps + nodes_mass acc \<le> K \<Longrightarrow>
    (3*K) \<turnstile>\<^sub>R (RFinish ps acc) \<longrightarrow>\<^sup>* (RDone (rev (map literalPiece ps) @ acc))"
proof (induction ps arbitrary: acc)
 case Nil
 have bound: "reduction_mass (RDone acc) \<le> 3*K" using Nil by (simp; arith)
 show ?case using red_steps.stop[OF bound] by simp
next
 case (Cons p ps)
 have m: "reduction_mass (RFinish (p#ps) acc) \<le> 3*K"
   using Cons.prems by (simp; arith)
 have sub: "stack_mass ps + nodes_mass (literalPiece p#acc) \<le> K"
   using Cons.prems by (simp; arith)
 show ?case by (rule red_steps.advance[OF m red_next.simps(10)]) (use Cons.IH[OF sub] in simp)
qed

text \<open>Complete the remaining pieces and recover the literal output. Used in
  reduction_execution.\<close>
lemma red_scan:
 "stack_mass ps + stack_mass todo \<le> K \<Longrightarrow>
    (3*K) \<turnstile>\<^sub>R (RScan ps todo) \<longrightarrow>\<^sup>* (RDone (rev (map literalPiece (foldl reduce ps todo))))"
proof (induction todo arbitrary: ps)
 case Nil
 have m: "reduction_mass (RScan ps []) \<le> 3*K" using Nil.prems by (simp; arith)
 have sz: "stack_mass ps + nodes_mass [] \<le> K" using Nil.prems by simp
 show ?case by (rule red_steps.advance[OF m red_next.simps(1)]) (use red_finish[OF sz] in simp)
next
 case (Cons p todo)
 have m: "reduction_mass (RScan ps (p#todo)) \<le> 3*K" using Cons.prems by (simp; arith)
 have sz: "stack_mass (reduce ps p) + stack_mass todo \<le> K"
   using reduce_mass[of ps p] Cons.prems by (simp; arith)
 let ?u = "RDone (rev (map literalPiece (foldl reduce ps (p#todo))))"
 have r: "(3*K) \<turnstile>\<^sub>R (RScan (reduce ps p) todo) \<longrightarrow>\<^sup>* ?u" using Cons.IH[OF sz] by simp
 show ?case
 proof (cases p)
  case (Node v)
  show ?thesis by (rule red_steps.advance[OF m _ r]) (simp add: Node)
 next
  case (Run b k)
  show ?thesis
  proof (cases "closes b")
   case False
   show ?thesis by (rule red_steps.advance[OF m _ r]) (simp add: Run False)
  next
   case True
   have s: "stack_mass ps + Suc k + stack_mass todo \<le> K"
     using Cons.prems by (simp add: Run; arith)
   have fuel: "k \<le> K" using s by arith
   have c: "(3*K) \<turnstile>\<^sub>R (RScan (closeRun k b k ps) todo) \<longrightarrow>\<^sup>* ?u"
     using r by (simp add: Run True)
   show ?thesis by (rule red_steps.advance[OF m _ red_close[OF fuel s c]]) (simp add: Run True)
  qed
 qed
qed

text \<open>Process all pending pieces using explicit reduction states. Used in
  reduction_execution.\<close>
lemma compact_mass [simp]: "stack_mass (map compact_piece ps) = stack_mass ps"
proof -
 have h: "piece_mass (compact_piece p) = piece_mass p" for p by (cases p) simp_all
 show ?thesis by (induction ps) (simp_all add: h)
qed

text \<open>Keep delimiter metadata finite after one reduction step. Used in builds_reduceL.\<close>
theorem reduction_execution:
 "(3 * stack_mass ps) \<turnstile>\<^sub>R (RScan [] (rev (map compact_piece ps))) \<longrightarrow>\<^sup>* (RDone (resolveRuns ps))"
proof -
 have h: "stack_mass [] + stack_mass (rev (map compact_piece ps)) \<le> stack_mass ps"
   by (simp only: mass_rev compact_mass) simp
 from red_scan[OF h] show ?thesis using compact_resolve[of ps] unfolding resolveRuns_def by simp
qed

section \<open>Metadata and all reachable configurations\<close>

text \<open>Restrict the marker and original length residue to finite choices.\<close>
definition small_d :: "delimiter \<Rightarrow> bool" where
 "small_d d \<longleftrightarrow> (mark d = 42 \<or> mark d = 95) \<and> initial d < 3"

text \<open>Apply the finite metadata condition to one pending piece.\<close>
fun small_p :: "piece \<Rightarrow> bool" where
 "small_p (Node v) = True"
| "small_p (Run d k) = small_d d"

text \<open>Lift the metadata condition to the pending stack.\<close>
abbreviation small_ps where "small_ps ps \<equiv> \<forall>p\<in>set ps. small_p p"

text \<open>Check the metadata in every live field of a reduction.\<close>
fun small_red :: "reduction \<Rightarrow> bool" where
 "small_red (RScan ps todo) = (small_ps ps \<and> small_ps todo)"
| "small_red (RClose n b k ps todo) = (small_d b \<and> small_ps ps \<and> small_ps todo)"
| "small_red (RFind n b k ps todo rs acc) =
    (small_d b \<and> small_ps ps \<and> small_ps todo \<and> small_ps rs)"
| "small_red (RFinish ps acc) = small_ps ps"

text \<open>Retain the conditions needed to continue reduction from an intermediate state. Used
  in red_to_loopL.\<close>
lemma small_red_next:
 "small_red s \<Longrightarrow> red_next s = Some t \<Longrightarrow> small_red t" by (induction s rule: red_next.induct)
    (auto simp: found_run_def Let_def split: if_splits)

text \<open>Express reachability of a later delimiter state.\<close>
inductive red_reaches where
 start: "red_reaches s s"
| more: "red_next s = Some t \<Longrightarrow> red_reaches t u \<Longrightarrow> red_reaches s u"

text \<open>Realize the entire emphasis computation with bounded intermediate storage. Used in
  reduction_prefix_bound.\<close>
lemma red_future:
 "B \<turnstile>\<^sub>R s \<longrightarrow>\<^sup>* u \<Longrightarrow> red_next u = None \<Longrightarrow> red_reaches s t \<Longrightarrow>
    small_red s \<Longrightarrow> small_red t \<and> reduction_mass t \<le> B"
proof (induction rule: red_steps.induct)
 case (stop x)
 from stop.prems(2) show ?case using stop.prems(1,3) stop.hyps by (cases rule: red_reaches.cases) auto
next
 case (advance x y z)
 have sy: "small_red y" by (rule small_red_next[OF advance.prems(3) advance.hyps(2)])
 from advance.prems(2) show ?case
 proof (cases rule: red_reaches.cases)
  case start then show ?thesis using advance.prems(3) advance.hyps(1) by simp
 next
  case (more v)
  then have "red_reaches y t" using advance.hyps(2) by simp
  then show ?thesis using advance.IH[OF advance.prems(1) _ sy] by blast
 qed
qed

text \<open>Control the charge at any prefix of the reduction run. Used in builds_reduceL.\<close>
theorem reduction_prefix_bound:
 assumes marks: "\<And>d k. Run d k \<in> set ps \<Longrightarrow> mark d = 42 \<or> mark d = 95"
     and path: "red_reaches (RScan [] (rev (map compact_piece ps))) r"
 shows "small_red r \<and> reduction_mass r \<le> 3 * stack_mass ps"
proof -
 have small: "small_p (compact_piece p)" if "p\<in>set ps" for p
 proof (cases p)
  case (Node v) then show ?thesis by simp
 next
  case (Run d k)
  then have h: "Run d k \<in> set ps" using that by simp
  show ?thesis using marks[OF h] by (simp add: Run small_d_def)
 qed
 show ?thesis
   by (rule red_future[OF reduction_execution _ path]) (auto simp: small)
qed

section \<open>Reference payloads and the consumed input\<close>

text \<open>The tables are fixed for a run. The constant below pays for the largest
entity expansion and for one entire case-folded label, including its record
marker. This second charge is needed for shortcut references, whose label
is read from the opener rather than from the closing suffix.\<close>

text \<open>Bound the expansion supplied by a fixed dictionary.\<close>
primrec dict_width :: "dictionary \<Rightarrow> nat" where
 "dict_width Vacant = 0"
| "dict_width (Branch l a b v r) = max (length v) (max (dict_width l) (dict_width r))"

text \<open>Set a uniform allowance for reference text from dictionary widths.\<close>
definition refK :: "tables \<Rightarrow> nat" where
 "refK t = Suc (dict_width (entities t) + 2 * (Suc (dict_width (folding t)) * 999))"

text \<open>Provide a positive per-character allowance for reference processing. Used in
  refK_lower.\<close>
lemma refK_pos: "1 \<le> refK t" by (simp add: refK_def)

text \<open>Cover the expansion of one dictionary lookup by the reference allowance. Used in
  entity_space.\<close>
lemma ref_dict_width: "lookupD d k = Some v \<Longrightarrow> length v \<le> dict_width d"
 by (induction d) (auto split: if_splits)

text \<open>Compare remaining reference input with an earlier suffix.\<close>
definition ref_tail :: "glyphs \<Rightarrow> glyphs \<Rightarrow> bool" where
 "ref_tail xs ys = (\<exists>p. xs = p @ ys)"

text \<open>Allow a reference parser to leave all input available. The simplifier applies this
  rule automatically.\<close>
lemma ref_tail_refl [simp]: "ref_tail xs xs" by (simp add: ref_tail_def)

text \<open>Compose suffix guarantees for successive reference fields. Used in ref_tail_gap.\<close>
lemma ref_tail_trans:
 "ref_tail xs ys \<Longrightarrow> ref_tail ys zs \<Longrightarrow> ref_tail xs zs"
 unfolding ref_tail_def by (metis append_assoc)

text \<open>Convert a suffix fact into a nonincrease in length. Used in ref_free.\<close>
lemma ref_tail_len: "ref_tail xs ys \<Longrightarrow> length ys \<le> length xs" by (auto simp: ref_tail_def)

text \<open>Retain a suffix guarantee when a leading character has already been consumed. Used
  in ref_tail_tl.\<close>
lemma ref_tail_head: "ref_tail xs ys \<Longrightarrow> ref_tail (c#xs) ys"
 unfolding ref_tail_def by (metis append_Cons)

text \<open>Keep the tail of a reference field as an admissible remainder. Used in
  enclosed_chargeW.\<close>
lemma ref_tail_tl [simp]: "ref_tail xs (tl xs)" by (cases xs) (auto intro: ref_tail_head)

text \<open>Allow a fixed prefix to be discarded in reference parsing. Used in definition_rawW.\<close>
lemma ref_tail_drop [simp]: "ref_tail xs (drop n xs)"
 unfolding ref_tail_def by (rule exI[of _ "take n xs"]) simp

text \<open>Skip a maximal matching prefix without changing the suffix property. Used in
  prose_chargeW.\<close>
lemma ref_tail_dwhile [simp]: "ref_tail xs (dropWhile P xs)"
 unfolding ref_tail_def by (rule exI[of _ "takeWhile P xs"]) simp

text \<open>Account for skipped whitespace and a possible line break between link fields. Used
  in title_chargeW.\<close>
lemma ref_tail_gap: "ref_tail xs (gap xs)"
 unfolding gap_def Let_def
 by (cases "at0 (dropWhile horizontal xs)=lf")
    (auto intro!: ref_tail_trans[OF ref_tail_dwhile ref_tail_trans[OF ref_tail_tl ref_tail_dwhile]])

text \<open>Control the output of numeric character reference parsing. Used in entity_space.\<close>
lemma numeric_ref:
 "numeric b n xs = Some (v,ys) \<Longrightarrow> ref_tail xs ys \<and> length v=1"
 unfolding numeric_def Let_def
 by (auto split: if_splits intro: ref_tail_trans[OF ref_tail_drop ref_tail_tl])

text \<open>Charge an entity expansion to the text used to recognize it. Used in entity_suffix.\<close>
lemma entity_space:
 assumes h: "entity t xs = Some (v,ys)"
 shows "(\<exists>p. xs=p@ys) \<and> length v \<le> refK t"
proof -
 have "ref_tail xs ys \<and> length v \<le> refK t"
 proof (cases "at0 xs=35")
  case True
  have "ref_tail xs ys \<and> length v=1"
   using h True unfolding entity_def
   by (auto split: if_splits dest!: numeric_ref intro: ref_tail_trans[OF ref_tail_drop] ref_tail_trans[OF ref_tail_tl])
  then show ?thesis using refK_pos[of t] by simp
 next
  case False
  then show ?thesis using h unfolding entity_def Let_def
   by (auto split: if_splits dest!: ref_dict_width
          simp: refK_def intro: ref_tail_trans[OF ref_tail_drop ref_tail_tl])
 qed
 then show ?thesis unfolding ref_tail_def .
qed

text \<open>Show that an entity parser returns an actual suffix. Used in entity_transfer_costL.\<close>
lemma entity_suffix: "entity t xs = Some (v,ys) \<Longrightarrow> \<exists>zs. xs = zs @ ys"
 by (rule conjunct1[OF entity_space])

text \<open>Bound the retained expansion of one entity. Used in entity_value_costL.\<close>
lemma entity_bound: "entity t xs = Some (v,ys) \<Longrightarrow> length v \<le> refK t"
 by (rule conjunct2[OF entity_space])

text \<open>Account for text produced while decoding escapes. Used in unescape_space.\<close>
lemma decodeEsc_space:
 "length (decodeEsc n t xs acc) \<le> length acc + refK t * n"
proof (induction n arbitrary: xs acc)
 case 0
 show ?case by simp
next
 case (Suc n)
 show ?case
 proof (cases xs)
  case Nil
  then show ?thesis by simp
 next
  case (Cons c cs)
  have h1: "length (decodeEsc n t (tl cs) (at0 cs#acc)) \<le> length acc + refK t * Suc n"
    using Suc.IH[of "tl cs" "at0 cs#acc"] refK_pos[of t] by (simp; arith)
  have h2: "length (decodeEsc n t cs (c#acc)) \<le> length acc + refK t * Suc n"
    using Suc.IH[of cs "c#acc"] refK_pos[of t] by (simp; arith)
  have h3: "length (decodeEsc n t ys (rev v@acc)) \<le> length acc + refK t * Suc n"
    if "entity t cs = Some (v,ys)" for v ys
    using Suc.IH[of ys "rev v@acc"] entity_bound[OF that] by (simp; arith)
  show ?thesis unfolding Cons using h1 h2 h3
    by (auto split: if_splits option.splits prod.splits)
 qed
qed

text \<open>Apply the escape estimate to an entire reference field. Used in literal_space.\<close>
lemma unescape_space: "length (unescape t xs) \<le> refK t * length xs"
 using decodeEsc_space[of "length xs" t xs "[]"] by (simp add: unescape_def)

text \<open>Bound the expansion of one case-folded character. Used in ref_fold.\<close>
lemma ref_casefold:
 "length (casefold t c) \<le> Suc (dict_width (folding t))"
 by (auto simp: casefold_def split: if_splits option.splits dest: ref_dict_width)

text \<open>Sum the case-folding charges over an entire label. Used in ref_key.\<close>
lemma ref_fold:
 "length (concat (map (casefold t) xs)) \<le> Suc (dict_width (folding t)) * length xs"
proof (induction xs)
 case Nil
 show ?case by simp
next
 case (Cons c cs)
 show ?case using Cons.IH ref_casefold[of t c] by (simp; arith)
qed

text \<open>Control the size of the label while collapsing whitespace. Used in ref_key.\<close>
lemma ref_collapse:
 "length (collapse xs pending acc) \<le> length acc + 2 * length xs"
proof (induction xs arbitrary: pending acc)
 case Nil
 show ?case by simp
next
 case (Cons c cs)
 show ?case
  using Cons.IH[of "acc \<noteq> []" acc] Cons.IH[of False "c#(if pending then sp#acc else acc)"]
  by (cases pending; simp split: if_splits; arith)
qed

text \<open>Combine the label length limit and dictionary expansion to bound a stored key. Used
  in label_space.\<close>
lemma ref_key:
 assumes "length raw \<le> 999"
 shows "Suc (length (collapse (concat (map (casefold t) raw)) False [])) \<le> refK t"
proof -
 have h: "length (concat (map (casefold t) raw)) \<le> Suc (dict_width (folding t)) * 999"
   by (rule order_trans[OF ref_fold mult_le_mono2[OF assms]])
 show ?thesis using h ref_collapse[of "concat (map (casefold t) raw)" False "[]"]
   unfolding refK_def by (simp only: list.size; arith)
qed

section \<open>Residual suffixes and amortized charges for targets\<close>

text \<open>Charge delimited reference text to the consumed prefix. Used in label_space.\<close>
lemma ref_enclosed:
 assumes "enclosed xs stop banned title esc acc = Some (raw,ys)"
 shows "ref_tail xs ys \<and> Suc (length raw + length ys) = length xs + length acc"
 using assms
proof (induction xs arbitrary: esc acc)
 case Nil
 then show ?case by simp
next
 case (Cons c cs)
 have step: "ref_tail (c#cs) ys \<and> Suc (length raw + length ys) = length (c#cs) + length acc"
   if "enclosed cs stop banned title b (c#acc) = Some (raw,ys)" for b
   using Cons.IH[OF that] by (auto intro: ref_tail_head)
 show ?case using Cons.prems step[of False] step[of "c=slash"]
   by (simp only: enclosed.simps split: if_splits; auto simp: add_ac intro: ref_tail_head)
qed

text \<open>Charge nested destination text to the matching source interval. Used in
  destination_space.\<close>
lemma ref_balanced:
 assumes "balanced xs depth esc acc = Some (raw,ys)"
 shows "ref_tail xs ys \<and> length raw + length ys = length xs + length acc"
 using assms
proof (induction xs arbitrary: depth esc acc)
 case Nil
 then show ?case by (auto split: if_splits)
next
 case (Cons c cs)
 have step: "ref_tail (c#cs) ys \<and> length raw + length ys = length (c#cs) + length acc"
   if "balanced cs k b (c#acc) = Some (raw,ys)" for k b
   using Cons.IH[OF that] by (auto intro: ref_tail_head)
 show ?case using Cons.prems
 proof (cases "esc \<and> punct c")
  case True
  with Cons.prems have "balanced cs depth False (c#acc) = Some (raw,ys)" by simp
  then show ?thesis by (rule step)
 next
  case False
  then show ?thesis
  proof (cases "c \<le> 32 \<or> c=127 \<or> (c=41 \<and> depth=0)")
   case True
   with False Cons.prems show ?thesis by (auto split: if_splits simp: add_ac)
  next
   case False
   with Cons.prems \<open>\<not> (esc \<and> punct c)\<close>
   have "balanced cs (if c=40 then depth+1 else if c=41 then depth-1 else depth)
            (c=slash) (c#acc) = Some (raw,ys)" by simp
   then show ?thesis by (rule step)
  qed
 qed
qed

text \<open>Measure the storage for reference data.\<close>
definition ref_cost :: "tables \<Rightarrow> glyphs \<Rightarrow> glyphs \<Rightarrow> nat \<Rightarrow> bool" where
 "ref_cost t xs ys m = (ref_tail xs ys \<and> m + refK t * length ys \<le> refK t * length xs)"

text \<open>Allow a parser to skip input without retaining any output. Used in ref_cost_before.\<close>
lemma ref_free: "ref_tail xs ys \<Longrightarrow> ref_cost t xs ys 0"
 by (simp add: ref_cost_def mult_le_mono2 ref_tail_len)

text \<open>Combine the charges for consecutive reference fields. Used in ref_cost_before.\<close>
lemma ref_cost_add:
 assumes "ref_cost t xs ys n" "ref_cost t ys zs m"
 shows "ref_cost t xs zs (n+m)"
 using assms unfolding ref_cost_def
 by (intro conjI) (blast intro: ref_tail_trans, arith)

text \<open>Extend a reference estimate to include an earlier input prefix. Used in
  titled_space.\<close>
lemma ref_cost_before:
 "ref_tail xs ys \<Longrightarrow> ref_cost t ys zs m \<Longrightarrow> ref_cost t xs zs m"
 using ref_cost_add[OF ref_free, of xs ys t zs m] by simp

text \<open>Extend the estimate past additional input that need not be stored. Used in
  titled_space.\<close>
lemma ref_cost_after:
 "ref_cost t xs ys m \<Longrightarrow> ref_tail ys zs \<Longrightarrow> ref_cost t xs zs m"
 using ref_cost_add[OF _ ref_free, of t xs ys m zs] by simp

text \<open>Pay for the normalized label from the input used by its parser. Used in
  reference_space.\<close>
lemma label_space:
 assumes h: "label t xs = Some (k,ys)"
 shows "ref_cost t xs ys (Suc (length k)) \<and> Suc (length k) \<le> refK t"
proof -
 obtain raw where r: "enclosed (tl xs) 93 [91] False False [] = Some (raw,ys)"
   "length raw \<le> 999" "k = collapse (concat (map (casefold t) raw)) False []"
   using h by (auto simp: label_def guardP_def Let_def Option.bind_eq_Some_conv
                   split: if_splits)
 have b: "Suc (length k) \<le> refK t" unfolding r(3) by (rule ref_key[OF r(2)])
 have s: "ref_tail xs ys" by (rule ref_tail_trans[OF ref_tail_tl conjunct1[OF ref_enclosed[OF r(1)]]])
 have l: "Suc (length ys) \<le> length xs" using ref_enclosed[OF r(1)] by (simp; arith)
 have "refK t * Suc (length ys) \<le> refK t * length xs" by (rule mult_le_mono2[OF l])
 with s b show ?thesis unfolding ref_cost_def by (simp; arith)
qed

text \<open>Relate the length of raw text to the reference cost allowance. Used in
  enclosed_cost.\<close>
lemma raw_cost:
 assumes "ref_tail xs ys" "length raw + length ys \<le> length xs"
 shows "ref_cost t xs ys (length (unescape t raw))"
proof -
 have "refK t * (length raw + length ys) \<le> refK t * length xs" by (rule mult_le_mono2[OF assms(2)])
 then show ?thesis using unescape_space[of t raw] assms(1)
   by (simp add: ref_cost_def distrib_left; arith)
qed

text \<open>Charge quoted or delimited text to its consumed characters. Used in
  destination_space.\<close>
lemma enclosed_cost:
 assumes e: "enclosed (tl xs) stop banned title False [] = Some (raw,ys)"
 shows "ref_cost t xs ys (length (unescape t raw))"
proof (rule raw_cost)
 show "ref_tail xs ys" by (rule ref_tail_trans[OF ref_tail_tl conjunct1[OF ref_enclosed[OF e]]])
 show "length raw + length ys \<le> length xs" using ref_enclosed[OF e] by (simp; arith)
qed

text \<open>Combine the cost estimates for bare and delimited destinations. Used in
  linkBody_space.\<close>
lemma destination_space:
 assumes h: "destination t xs = Some (url,ys)"
 shows "ref_cost t xs ys (length url)"
proof -
 obtain raw where r: "(if at0 xs=60 then enclosed (tl xs) 62 [60,lf] False False []
     else balanced xs 0 False []) = Some (raw,ys)" "url=unescape t raw"
   using h unfolding destination_def by (auto simp: Option.bind_eq_Some_conv split: if_splits)
 show ?thesis
 proof (cases "at0 xs=60")
  case True
  then show ?thesis using r by (auto intro: enclosed_cost)
 next
  case False
  with r have "balanced xs 0 False []=Some (raw,ys)" by simp
  from ref_balanced[OF this] show ?thesis unfolding r(2) by (auto intro: raw_cost)
 qed
qed

text \<open>Verify that consuming a target terminator leaves a suffix. Used in title_chargeW.\<close>
lemma finish_tail:
 "finish e xs = Some ys \<Longrightarrow> ref_tail xs ys" by (cases e) (auto simp: Let_def split: if_splits
    intro: ref_tail_trans[OF ref_tail_gap ref_tail_tl] ref_tail_trans[OF ref_tail_dwhile ref_tail_tl])

text \<open>Bound the additional text stored for a link title. Used in linkBody_space.\<close>
lemma titled_space:
 assumes h: "titled t e url xs = Some ((u,v),ys)"
 shows "u=url \<and> ref_cost t xs ys (length v)"
proof -
 obtain raw zs q where r: "enclosed (tl (gap xs)) (if q=40 then 41 else q) [q] True False []=Some (raw,zs)"
    "finish e zs = Some ys" "u=url" "v=unescape t raw"
    using h unfolding titled_def Let_def by (auto simp: Option.bind_eq_Some_conv)
 have f: "ref_cost t (gap xs) zs (length (unescape t raw))" by (rule enclosed_cost[OF r(1)])
 show ?thesis unfolding r(3,4) using ref_cost_before[OF ref_tail_gap ref_cost_after[OF f finish_tail[OF r(2)]]] by simp
qed

text \<open>Combine the destination and title charges for a link body. Used in
  inlineTarget_space.\<close>
lemma linkBody_space:
 assumes h: "linkBody t e xs = Some ((u,v),ys)"
 shows "ref_cost t xs ys (length u + length v)"
proof -
 obtain url zs where d: "destination t xs=Some (url,zs)"
   "(titled t e url zs \<oplus>\<^sub>p map_option (\<lambda>zs. ((url,[]),zs)) (finish e zs)) = Some ((u,v),ys)"
   using h unfolding linkBody_def by (auto simp: Option.bind_eq_Some_conv)
 have s: "ref_cost t xs zs (length url)" by (rule destination_space[OF d(1)])
 show ?thesis
 proof (cases "titled t e url zs")
  case None
  with d(2) have "u=url" "v=[]" "finish e zs = Some ys" by (auto simp: retry_def)
  then show ?thesis using ref_cost_after[OF s finish_tail] by simp
 next
  case (Some z)
  with d(2) have "titled t e url zs = Some ((u,v),ys)" by (simp add: retry_def)
  from titled_space[OF this] show ?thesis using s by (auto intro: ref_cost_add)
 qed
qed

text \<open>Extend the link estimate through the enclosing parentheses. Used in linkEnd_space.\<close>
lemma inlineTarget_space:
 assumes h: "inlineTarget t xs = Some ((u,v),ys)"
 shows "ref_cost t xs ys (length u + length v)"
proof -
 have pre: "ref_tail xs (gap (tl xs))" by (rule ref_tail_trans[OF ref_tail_tl ref_tail_gap])
 show ?thesis using h unfolding inlineTarget_def Let_def
    by (auto split: if_splits intro: ref_free[OF ref_tail_trans[OF pre ref_tail_tl]]
         ref_cost_before[OF pre linkBody_space])
qed

section \<open>Reference use and definition tape\<close>

text \<open>Bound the key retained by an indirect reference. Used in linkEnd_space.\<close>
lemma reference_space:
 assumes h: "reference t ks raw xs = Some (d,ys)"
 shows "ref_tail xs ys \<and> address_mass d \<le> refK t"
proof (cases "label t xs")
 case None
 have x: "label t raw \<noteq> None" using h None by (cases "label t raw") (auto simp: reference_def)
 obtain k rs where r: "label t raw = Some (k,rs)" using x by (cases "label t raw") auto
 have eq: "d=Indirect k \<and> ys = (if begins [91,93] xs then drop 2 xs else xs)"
   using h unfolding reference_def None r by (simp add: guardP_def split: if_splits)
 have rank: "Suc (length k) \<le> refK t" by (rule conjunct2[OF label_space[OF r]])
 show ?thesis using eq rank by (auto split: if_splits)
next
 case (Some z)
 obtain k rs where r: "label t xs = Some (k,rs)" using Some by (cases z) auto
 have eq: "d=Indirect k \<and> ys=rs" using h unfolding reference_def r by (simp add: guardP_def split: if_splits)
 show ?thesis using eq label_space[OF r] by (auto simp: ref_cost_def)
qed

text \<open>Cover direct and indirect alternatives under one target estimate. Used in
  linkEnd_suffix.\<close>
lemma linkEnd_space:
 assumes h: "linkEnd t ks raw xs = Some ((d,c),ys)"
 shows "(\<exists>p. xs=p@ys) \<and> address_mass d + refK t * length ys \<le> refK t * Suc (length xs)"
proof (cases "inlineTarget t xs")
 case None
 with h have "reference t ks raw xs = Some (d,ys)" by (auto simp: linkEnd_def retry_def)
 from reference_space[OF this] have e: "ref_tail xs ys" "address_mass d \<le> refK t" by auto
 have "refK t * length ys \<le> refK t * length xs" by (rule mult_le_mono2[OF ref_tail_len[OF e(1)]])
 then show ?thesis using e unfolding ref_tail_def by (simp; arith)
next
 case (Some z)
 with h obtain u v where a: "inlineTarget t xs=Some ((u,v),ys)" "d=Direct (u,v)"
    by (auto simp: linkEnd_def retry_def split: prod.splits)
 show ?thesis using inlineTarget_space[OF a(1)] unfolding a(2) ref_cost_def ref_tail_def by (simp; arith)
qed

text \<open>Recover the unread suffix after recognizing a link end. Used in linkEnd_bound.\<close>
lemma linkEnd_suffix: "linkEnd t ks raw xs = Some ((d,c),ys) \<Longrightarrow> \<exists>zs. xs = zs @ ys"
 by (rule conjunct1[OF linkEnd_space])

text \<open>Bound the address stored when closing a bracket. Used in close_paid.\<close>
lemma linkEnd_bound:
 assumes h: "linkEnd t ks raw xs = Some ((d,c),ys)"
 shows "address_mass d \<le> refK t * Suc (length xs - length ys)"
proof -
 have l: "length ys \<le> length xs" using linkEnd_suffix[OF h] by auto
 have eq: "refK t * Suc (length xs - length ys) + refK t * length ys = refK t * Suc (length xs)"
   by (subst distrib_left[symmetric]) (simp add: l)
 from eq conjunct2[OF linkEnd_space[OF h]] show ?thesis by arith
qed

text \<open>Sum the costs of all ordered reference entries.\<close>
definition tape_mass :: "tape \<Rightarrow> nat" where
 "tape_mass ds = sum_list (map (\<lambda>(k,u,v). Suc (length k + length u + length v)) ds)"

text \<open>Permit reference accumulation in reverse without changing its charge. The
  simplifier applies this rule automatically.\<close>
lemma tape_mass_rev [simp]: "tape_mass (rev ds) = tape_mass ds"
 unfolding tape_mass_def by (rule mass_rev)

text \<open>Initialize the cost of the empty reference tape. The simplifier applies this rule
  automatically.\<close>
lemma tape_mass_nil [simp]: "tape_mass [] = 0" by (simp add: tape_mass_def)

text \<open>Charge the fields of a single definition to its consumed prefix. Used in
  definitions_mass.\<close>
lemma referenceDef_space:
 assumes h: "referenceDef t xs = Some ((key,u,v),ys)"
 shows "ref_cost t xs ys (Suc (length key + length u + length v))"
proof -
 let ?src = "drop (length (runOf sp (take 3 xs))) xs"
 obtain rs where a: "label t ?src = Some (key,rs)"
     "linkBody t LineEnd (gap (tl rs)) = Some ((u,v),ys)"
   using h unfolding referenceDef_def by (auto simp: Option.bind_eq_Some_conv)
 have key: "ref_cost t xs rs (Suc (length key))" by (rule ref_cost_before[OF ref_tail_drop conjunct1[OF label_space[OF a(1)]]])
 have body: "ref_cost t rs ys (length u + length v)"
   by (rule ref_cost_before[OF ref_tail_trans[OF ref_tail_tl ref_tail_gap] linkBody_space[OF a(2)]])
 from ref_cost_add[OF key body] show ?thesis by (simp add: add.assoc)
qed

text \<open>Account for trimmed reference input. Used in definitions_mass.\<close>
lemma ref_trim: "length (trim xs) \<le> length xs"
proof -
 have a: "length (dropWhile white (rev (dropWhile white xs))) \<le> length (rev (dropWhile white xs))"
   by (rule length_dropWhile_le)
 show ?thesis using a length_dropWhile_le[of white xs] by (simp add: trim_def rtrim_def)
qed

text \<open>Sum the cost of successive definitions without charging the same prefix twice. Used
  in collect_space.\<close>
theorem definitions_mass:
 assumes h: "definitions n t ds xs = (ds',ys)"
 shows "tape_mass ds' + refK t * length ys \<le> tape_mass ds + refK t * length xs"
 using h
proof (induction n arbitrary: ds xs)
 case 0
 then show ?case by (auto simp: mult_le_mono2 ref_trim)
next
 case (Suc n)
 show ?case
 proof (cases "referenceDef t xs")
  case None
  with Suc.prems show ?thesis by (auto simp: mult_le_mono2 ref_trim)
 next
  case (Some z)
  obtain k u v rs where z: "z=((k,u,v),rs)" by (metis prod.exhaust)
  have a: "referenceDef t xs = Some ((k,u,v),rs)" using Some z by simp
  have b: "definitions n t ((k,u,v)#ds) rs = (ds',ys)" using a Suc.prems by simp
  have c: "Suc (length k + length u + length v) + refK t * length rs \<le> refK t * length xs"
    using referenceDef_space[OF a] unfolding ref_cost_def by blast
  show ?thesis using Suc.IH[OF b] c by (simp add: tape_mass_def; arith)
 qed
qed

section \<open>Self-delimiting representation of the ordered definition tape\<close>

text \<open>Delimit one field of a reference using an optional character code.\<close>
definition ref_field :: "glyphs \<Rightarrow> nat option list" where
 "ref_field xs = map Some xs @ [None]"

text \<open>Serialize the label, destination and title of each binding in order.\<close>
fun encode_refs :: "tape \<Rightarrow> nat option list" where
 "encode_refs [] = []"
| "encode_refs ((k,u,v)#ds) = ref_field k @ ref_field u @ ref_field v @ encode_refs ds"

text \<open>Cancel one delimited reference field from equal words. The simplifier applies this
  rule automatically.\<close>
lemma field_prefix [simp]:
 "ref_field xs @ a = ref_field ys @ b \<longleftrightarrow> xs=ys \<and> a=b"
 unfolding ref_field_def append_assoc
proof (induction xs arbitrary: ys)
 case Nil
 show ?case by (cases ys) simp_all
next
 case (Cons x xs)
 then show ?case by (cases ys) (simp_all add: conj_assoc)
qed

text \<open>Ensure that even an empty field contributes a separator. The simplifier applies
  this rule automatically.\<close>
lemma ref_field_nonempty [simp]: "ref_field xs \<noteq> []" by (simp add: ref_field_def)

text \<open>Show that different ordered tapes have distinct serializations. Used in
  cursor_code_prefix.\<close>
lemma ref_code_inject:
 "encode_refs ds = encode_refs es \<Longrightarrow> ds=es"
proof (induction ds arbitrary: es)
 case Nil
 then show ?case by (cases es) (auto simp: split_paired_all)
next
 case (Cons d ds)
 note h=Cons.prems and ih=Cons.IH
 obtain x y z where d: "d=(x,y,z)" by (metis prod.exhaust)
 show ?case
 proof (cases es)
  case Nil
  with d Cons.prems show ?thesis by simp
 next
  case (Cons w ws)
  obtain a b c where w: "w=(a,b,c)" by (metis prod.exhaust)
  with d Cons h have eq: "x=a \<and> y=b \<and> z=c \<and> encode_refs ds=encode_refs ws" by simp
  with ih d w Cons show ?thesis by auto
 qed
qed

text \<open>Compare the length of a serialized tape with its mass. Used in cursor_code_size.\<close>
lemma ref_code_length: "length (encode_refs ds) \<le> 3 * tape_mass ds"
proof (induction ds)
 case Nil
 show ?case by simp
next
 case (Cons d ds)
 obtain x y z where d: "d=(x,y,z)" by (metis prod.exhaust)
 show ?case using Cons.IH by (simp add: d ref_field_def tape_mass_def; arith)
qed

text \<open>Collect characters that dictionary lookups may introduce.\<close>
primrec dict_chars :: "dictionary \<Rightarrow> nat set" where
 "dict_chars Vacant = {}"
| "dict_chars (Branch l a b v r) = set v \<union> dict_chars l \<union> dict_chars r"

text \<open>Combine source characters with those introduced by decoding.\<close>
definition ref_chars :: "tables \<Rightarrow> nat set" where
 "ref_chars t = {..1114111} \<union> dict_chars (folding t) \<union> dict_chars (entities t)"

text \<open>Include the field separator in the reference alphabet.\<close>
definition ref_alphabet :: "tables \<Rightarrow> nat option set" where
 "ref_alphabet t = insert None (Some ` (ref_chars t))"

text \<open>Bound the set of possible characters contributed by a dictionary. The simplifier
  applies this rule automatically.\<close>
lemma dict_chars_finite [simp]: "finite (dict_chars d)" by (induction d) simp_all

text \<open>Combine Unicode and dictionary characters into a finite set. Used in storeL_bound.\<close>
lemma finite_ref_chars [simp]: "finite (ref_chars t)" by (simp add: ref_chars_def)

text \<open>Extend the finite reference alphabet with a field separator. Used in
  builds_rev_refsL.\<close>
lemma finite_ref_alphabet [simp]: "finite (ref_alphabet t)"
 by (simp add: ref_alphabet_def ref_chars_def)

text \<open>Constrain the characters returned by a dictionary query. Used in ref_entity_chars.\<close>
lemma ref_lookup_chars: "lookupD d k = Some x \<Longrightarrow> set x \<subseteq> dict_chars d"
 by (induction d) (auto split: if_splits)

text \<open>Require a word to contain only permitted reference characters.\<close>
abbreviation valid_ref_word where "valid_ref_word t xs \<equiv> set xs \<subseteq> ref_chars t"

text \<open>Apply the character restrictions to all stored reference bindings.\<close>
abbreviation tape_valid where "tape_valid t ds \<equiv> set (encode_refs ds) \<subseteq> ref_alphabet t"

text \<open>Include every permitted Unicode input character in the reference set. Used in
  leaf_lf_char.\<close>
lemma ref_chars_unicode: "{..1114111} \<subseteq> ref_chars t" by (auto simp: ref_chars_def)

text \<open>Restrict a suffix of an admissible word to the same alphabet. Used in ref_word_tl.\<close>
lemma ref_word_tail:
 "ref_tail xs ys \<Longrightarrow> valid_ref_word t xs \<Longrightarrow> valid_ref_word t ys" by (auto simp: ref_tail_def)

text \<open>Preserve word validity after one character. Used in ref_decode_chars.\<close>
lemma ref_word_tl: "valid_ref_word t xs \<Longrightarrow> valid_ref_word t (tl xs)"
 by (rule ref_word_tail[OF ref_tail_tl])

text \<open>Keep the remaining reference word valid after whitespace. Used in ref_title_chars.\<close>
lemma ref_word_gap: "valid_ref_word t xs \<Longrightarrow> valid_ref_word t (gap xs)"
 by (rule ref_word_tail[OF ref_tail_gap])

text \<open>Handle the empty-input default as an admissible character. Used in
  ref_decode_chars.\<close>
lemma ref_word_at0: "valid_ref_word t xs \<Longrightarrow> at0 xs \<in> ref_chars t"
 by (cases xs) (auto simp: ref_chars_def)

text \<open>Check the alphabet of a decoded numeric reference. Used in ref_entity_chars.\<close>
lemma ref_numeric_chars:
 "numeric base limit xs = Some (v,ys) \<Longrightarrow> valid_ref_word t v"
 by (auto simp: numeric_def Let_def ref_chars_def scalar_range split: if_splits)

text \<open>Check the expansion of a named or numeric entity. Used in entity_value_costL.\<close>
lemma ref_entity_chars:
 "entity t xs = Some (v,ys) \<Longrightarrow> valid_ref_word t v"
proof (cases "at0 xs=35")
 case True
 then show "entity t xs = Some (v,ys) \<Longrightarrow> valid_ref_word t v"
   by (auto simp: entity_def split: if_splits dest!: ref_numeric_chars[where t=t])
next
 case False
 then show "entity t xs = Some (v,ys) \<Longrightarrow> valid_ref_word t v"
   by (auto simp: entity_def Let_def ref_chars_def split: if_splits dest!: ref_lookup_chars)
qed

text \<open>Preserve the permitted alphabet through the escape decoder. Used in
  ref_unescape_chars.\<close>
lemma ref_decode_chars:
 assumes "valid_ref_word t xs" "valid_ref_word t acc"
 shows "valid_ref_word t (decodeEsc n t xs acc)"
 using assms
proof (induction n arbitrary: xs acc)
 case 0
 then show ?case by simp
next
 case (Suc n)
 show ?case
 proof (cases xs)
  case Nil
  then show ?thesis using Suc.prems by simp
 next
  case (Cons c cs)
  have cs: "valid_ref_word t cs" "c \<in> ref_chars t" using Suc.prems Cons by auto
  have h1: "valid_ref_word t (decodeEsc n t (tl cs) (at0 cs#acc))"
    by (rule Suc.IH[OF ref_word_tl[OF cs(1)]]) (simp add: ref_word_at0[OF cs(1)] Suc.prems)
  have h2: "valid_ref_word t (decodeEsc n t cs (c#acc))"
    by (rule Suc.IH[OF cs(1)]) (simp add: cs Suc.prems)
  have h3: "valid_ref_word t (decodeEsc n t ys (rev v@acc))"
    if "entity t cs = Some (v,ys)" for v ys
  proof -
   have "ref_tail cs ys" unfolding ref_tail_def by (rule entity_suffix[OF that])
   then show ?thesis by (rule Suc.IH[OF ref_word_tail[OF _ cs(1)]]) (simp add: ref_entity_chars[OF that] Suc.prems)
  qed
  show ?thesis unfolding Cons using h1 h2 h3 by (auto split: if_splits option.splits prod.splits)
 qed
qed

text \<open>Extend escape preservation to an entire unescaped field. Used in oalpha_fence.\<close>
lemma ref_unescape_chars:
 "valid_ref_word t xs \<Longrightarrow> valid_ref_word t (unescape t xs)"
 unfolding unescape_def by (rule ref_decode_chars) simp_all

text \<open>Control the characters introduced by Unicode case folding. Used in ref_label_chars.\<close>
lemma ref_fold_chars:
 "c \<in> ref_chars t \<Longrightarrow> valid_ref_word t (casefold t c)"
 by (auto simp: casefold_def lower_def ref_chars_def split: if_splits option.splits dest!: ref_lookup_chars)

text \<open>Account for spaces introduced during label normalization. Used in ref_label_chars.\<close>
lemma ref_collapse_chars:
 assumes "valid_ref_word t xs" "valid_ref_word t acc"
 shows "valid_ref_word t (collapse xs pending acc)"
 using assms
proof (induction xs arbitrary: acc pending)
 case Nil
 then show ?case by simp
next
 case (Cons c cs)
 have sp: "sp \<in> ref_chars t" by (simp add: ref_chars_def)
 have cs: "valid_ref_word t cs" and c: "c \<in> ref_chars t" using Cons.prems by auto
 have x: "valid_ref_word t (collapse cs (acc\<noteq>[]) acc)" by (rule Cons.IH[OF cs Cons.prems(2)])
 have y: "valid_ref_word t (collapse cs False (c#(if pending then sp#acc else acc)))"
   by (rule Cons.IH[OF cs]) (cases pending; simp add: sp c Cons.prems)
 show ?case by (simp only: collapse.simps; split if_split; simp only: x y; blast)
qed

text \<open>Check the alphabet of text read between delimiters. Used in ref_label_chars.\<close>
lemma ref_enclosed_chars:
 assumes "enclosed xs stop banned title esc acc = Some (raw,ys)"
      "valid_ref_word t xs" "valid_ref_word t acc"
 shows "valid_ref_word t raw"
 using assms
proof (induction xs arbitrary: acc esc)
 case Nil
 then show ?case by simp
next
 case (Cons c cs)
 have cs: "valid_ref_word t cs" and a: "valid_ref_word t (c#acc)" using Cons.prems by auto
 have step: "valid_ref_word t raw" if "enclosed cs stop banned title b (c#acc)=Some (raw,ys)" for b
   by (rule Cons.IH[OF that cs a])
 show ?case using Cons.prems(1,3) step[of False] step[of "c=slash"]
   by (simp only: enclosed.simps split: if_splits; auto)
qed

text \<open>Check the text retained while balancing parentheses. Used in ref_destination_chars.\<close>
lemma ref_balanced_chars:
 assumes "balanced xs depth esc acc = Some (raw,ys)"
     "valid_ref_word t xs" "valid_ref_word t acc"
 shows "valid_ref_word t raw"
 using assms
proof (induction xs arbitrary: acc esc depth)
 case Nil
 then show ?case by (auto split: if_splits)
next
 case (Cons c cs)
 have cs: "valid_ref_word t cs" and a: "valid_ref_word t (c#acc)" using Cons.prems by auto
 have step: "valid_ref_word t raw" if "balanced cs k b (c#acc)=Some (raw,ys)" for k b
   by (rule Cons.IH[OF that cs a])
 show ?case using Cons.prems(1,3) step[of depth False] step[of "if c=40 then depth+1 else if c=41 then depth-1 else depth" "c=slash"]
   by (simp only: balanced.simps split: if_splits; auto)
qed

text \<open>Check the final normalized label against the reference alphabet. Used in
  ref_def_chars.\<close>
lemma ref_label_chars:
 assumes h: "label t xs = Some (k,ys)" and s: "valid_ref_word t xs"
 shows "valid_ref_word t k"
proof -
 obtain raw where r: "enclosed (tl xs) 93 [91] False False [] = Some (raw,ys)"
   "k = collapse (concat (map (casefold t) raw)) False []"
   using h by (auto simp: label_def guardP_def Let_def Option.bind_eq_Some_conv
                   split: if_splits)
 have v: "valid_ref_word t raw" by (rule ref_enclosed_chars[OF r(1) ref_word_tl[OF s]]) simp
 have chars: "valid_ref_word t (concat (map (casefold t) raw))"
   using v by (auto dest: ref_fold_chars[where t=t])
 show ?thesis unfolding r(2) by (rule ref_collapse_chars[OF chars]) simp
qed

text \<open>Preserve admissible characters in the selected destination. Used in ref_body_chars.\<close>
lemma ref_destination_chars:
 assumes h: "destination t xs = Some (url,ys)" and s: "valid_ref_word t xs"
 shows "valid_ref_word t url"
proof -
 obtain raw where r: "(if at0 xs=60 then enclosed (tl xs) 62 [60,lf] False False []
     else balanced xs 0 False []) = Some (raw,ys)" "url=unescape t raw"
   using h unfolding destination_def by (auto simp: Option.bind_eq_Some_conv split: if_splits)
 have "valid_ref_word t raw" using r(1) s ref_word_tl[OF s]
   by (cases "at0 xs=60") (auto dest!: ref_enclosed_chars[where t=t] ref_balanced_chars[where t=t])
 then show ?thesis unfolding r(2) by (rule ref_unescape_chars)
qed

text \<open>Check the characters retained for a title. Used in ref_body_chars.\<close>
lemma ref_title_chars:
 assumes h: "titled t e url xs = Some ((u,v),ys)" and s: "valid_ref_word t xs"
 shows "u=url \<and> valid_ref_word t v"
proof -
 obtain raw zs q where r: "enclosed (tl (gap xs)) (if q=40 then 41 else q) [q] True False []=Some (raw,zs)"
    "u=url" "v=unescape t raw"
    using h unfolding titled_def Let_def by (auto simp: Option.bind_eq_Some_conv)
 have "valid_ref_word t raw"
   by (rule ref_enclosed_chars[OF r(1) ref_word_tl[OF ref_word_gap[OF s]]]) simp
 then show ?thesis unfolding r(2,3) by (simp add: ref_unescape_chars)
qed

text \<open>Combine the character constraints of destination and title. Used in ref_def_chars.\<close>
lemma ref_body_chars:
 assumes h: "linkBody t e xs = Some ((u,v),ys)" and s: "valid_ref_word t xs"
 shows "valid_ref_word t u \<and> valid_ref_word t v"
proof -
 obtain url zs where d: "destination t xs=Some (url,zs)"
   "(titled t e url zs \<oplus>\<^sub>p map_option (\<lambda>zs. ((url,[]),zs)) (finish e zs)) = Some ((u,v),ys)"
   using h unfolding linkBody_def by (auto simp: Option.bind_eq_Some_conv)
 have a: "valid_ref_word t url" by (rule ref_destination_chars[OF d(1) s])
 have b: "valid_ref_word t zs" by (rule ref_word_tail[OF _ s]) (use destination_space[OF d(1)] in \<open>auto simp: ref_cost_def\<close>)
 show ?thesis
 proof (cases "titled t e url zs")
  case None
  with d(2) a show ?thesis by (auto simp: retry_def)
 next
  case (Some z)
  with d(2) have "titled t e url zs = Some ((u,v),ys)" by (simp add: retry_def)
  from ref_title_chars[OF this b] a show ?thesis by simp
 qed
qed

text \<open>Check all components of one parsed reference definition. Used in
  definitions_alphabet.\<close>
lemma ref_def_chars:
 assumes h: "referenceDef t xs = Some ((key,u,v),ys)" and s: "valid_ref_word t xs"
 shows "valid_ref_word t key \<and> valid_ref_word t u \<and> valid_ref_word t v \<and> valid_ref_word t ys"
proof -
 let ?src = "drop (length (runOf sp (take 3 xs))) xs"
 obtain rs where a: "label t ?src = Some (key,rs)"
     "linkBody t LineEnd (gap (tl rs)) = Some ((u,v),ys)"
   using h unfolding referenceDef_def by (auto simp: Option.bind_eq_Some_conv)
 have src: "valid_ref_word t ?src" by (rule ref_word_tail[OF ref_tail_drop s])
 have key: "valid_ref_word t key" by (rule ref_label_chars[OF a(1) src])
 have rs: "valid_ref_word t rs" by (rule ref_word_tail[OF _ src]) (use label_space[OF a(1)] in \<open>auto simp: ref_cost_def\<close>)
 have tail: "valid_ref_word t ys" by (rule ref_word_tail[OF _ s]) (use referenceDef_space[OF h] in \<open>auto simp: ref_cost_def\<close>)
 show ?thesis using key tail ref_body_chars[OF a(2) ref_word_gap[OF ref_word_tl[OF rs]]] by blast
qed

text \<open>Preserve valid field symbols when adding an entry to the encoded tape. Used in
  definitions_alphabet.\<close>
lemma ref_code_cons:
 assumes "valid_ref_word t k" "valid_ref_word t u" "valid_ref_word t v"
   "set (encode_refs ds) \<subseteq> ref_alphabet t"
 shows "set (encode_refs ((k,u,v)#ds)) \<subseteq> ref_alphabet t"
 using assms by (auto simp: ref_field_def ref_alphabet_def)

text \<open>Restrict the serialized definitions to the reference alphabet. Used in
  definitions_valid.\<close>
theorem definitions_alphabet:
 assumes h: "definitions n t ds xs = (ds',ys)"
    and q: "valid_ref_word t xs" "set (encode_refs ds) \<subseteq> ref_alphabet t"
 shows "set (encode_refs ds') \<subseteq> ref_alphabet t"
 using h q
proof (induction n arbitrary: ds xs)
 case 0
 then show ?case by auto
next
 case (Suc n)
 show ?case
 proof (cases "referenceDef t xs")
  case None
  with Suc.prems show ?thesis by auto
 next
  case (Some z)
  obtain k u v rs where z: "z=((k,u,v),rs)" by (metis prod.exhaust)
  have a: "referenceDef t xs = Some ((k,u,v),rs)" using Some z by simp
  have b: "definitions n t ((k,u,v)#ds) rs = (ds',ys)" using a Suc.prems by simp
  have ch: "valid_ref_word t k" "valid_ref_word t u" "valid_ref_word t v" "valid_ref_word t rs"
    using ref_def_chars[OF a Suc.prems(2)] by blast+
  show ?thesis by (rule Suc.IH[OF b ch(4) ref_code_cons[OF ch(1,2,3) Suc.prems(3)]])
 qed
qed

text \<open>Check the stored key of an indirect link. Used in ref_linkEnd_chars.\<close>
lemma ref_reference_chars:
 assumes h: "reference t ks raw xs = Some (d,ys)" and v: "valid_ref_word t raw" "valid_ref_word t xs"
 shows "\<exists>k. d = Indirect k \<and> valid_ref_word t k"
proof (cases "label t xs")
 case None
 have x: "label t raw \<noteq> None" using h None by (cases "label t raw") (auto simp: reference_def)
 obtain k rs where r: "label t raw = Some (k,rs)" using x by (cases "label t raw") auto
 have eq: "d=Indirect k" using h unfolding reference_def None r by (simp add: guardP_def split: if_splits)
 show ?thesis using eq ref_label_chars[OF r v(1)] by blast
next
 case (Some z)
 obtain k rs where r: "label t xs = Some (k,rs)" using Some by (cases z) auto
 have eq: "d=Indirect k" using h unfolding reference_def r by (simp add: guardP_def split: if_splits)
 show ?thesis using eq ref_label_chars[OF r v(2)] by blast
qed

text \<open>Combine the character guarantees of direct and reference links. Used in
  ref_link_letters.\<close>
lemma ref_linkEnd_chars:
 assumes h: "linkEnd t ks raw xs = Some ((d,c),ys)" and v: "valid_ref_word t raw" "valid_ref_word t xs"
 shows "(case d of Direct (u,v) \<Rightarrow> valid_ref_word t u \<and> valid_ref_word t v | Indirect k \<Rightarrow> valid_ref_word t k)"
proof (cases "inlineTarget t xs")
 case None
 with h have "reference t ks raw xs = Some (d,ys)" by (auto simp: linkEnd_def retry_def)
 from ref_reference_chars[OF this v] show ?thesis by auto
next
 case (Some z)
 with h obtain u w where a: "inlineTarget t xs=Some ((u,w),ys)" "d=Direct (u,w)"
    by (auto simp: linkEnd_def retry_def split: prod.splits)
 have s: "valid_ref_word t (gap (tl xs))" by (rule ref_word_gap[OF ref_word_tl[OF v(2)]])
 show ?thesis using a(1) unfolding a(2) inlineTarget_def Let_def
    by (auto split: if_splits dest: ref_body_chars[OF _ s])
qed

text \<open>Split serialization at a concatenation of reference tapes. Used in
  ref_code_set_rev.\<close>
lemma ref_code_append:
 "encode_refs (ds@es) = encode_refs ds @ encode_refs es"
proof (induction ds)
 case Nil
 show ?case by simp
next
 case (Cons d ds)
 obtain x y z where d: "d=(x,y,z)" by (metis prod.exhaust)
 show ?case by (simp add: d Cons.IH)
qed

text \<open>Show that reversing the entries does not change the set of stored symbols. Used in
  tape_valid_rev.\<close>
lemma ref_code_set_rev:
 "set (encode_refs (rev ds)) = set (encode_refs ds)"
proof (induction ds)
 case Nil
 show ?case by simp
next
 case (Cons d ds)
 obtain x y z where d: "d=(x,y,z)" by (metis prod.exhaust)
 show ?case by (auto simp: d Cons.IH ref_code_append)
qed

text \<open>Preserve validity when reversing the definition accumulator. The simplifier applies
  this rule automatically.\<close>
lemma tape_valid_rev [simp]: "tape_valid t (rev ds) = tape_valid t ds"
 by (simp add: ref_code_set_rev)

text \<open>Initialize the validity proof for an empty reference tape. The simplifier applies
  this rule automatically.\<close>
lemma tape_valid_nil [simp]: "tape_valid t []" by simp

text \<open>Preserve the character restriction under trimming. Used in definitions_valid.\<close>
lemma ref_valid_trim:
 assumes "valid_ref_word t xs"
 shows "valid_ref_word t (trim xs)"
proof -
 have d: "valid_ref_word t (dropWhile white xs)" by (rule ref_word_tail[OF ref_tail_dwhile assms])
 have r: "valid_ref_word t (rev (dropWhile white xs))" using d by simp
 have q: "valid_ref_word t (dropWhile white (rev (dropWhile white xs)))"
   by (rule ref_word_tail[OF ref_tail_dwhile r])
 show ?thesis using q by (simp add: trim_def rtrim_def)
qed

text \<open>Obtain the required validity invariant for the collected definitions. Used in
  collect_valid.\<close>
lemma definitions_valid:
 assumes s: "set xs \<subseteq> ref_chars t" and d: "tape_valid t ds" and h: "definitions n t ds xs = (env,tx)"
 shows "set tx \<subseteq> ref_chars t \<and> tape_valid t env"
proof -
 have a: "tape_valid t env" by (rule definitions_alphabet[OF h s d])
 have "valid_ref_word t tx" using h s
 proof (induction n arbitrary: ds xs)
  case 0
  then show ?case by (simp; metis ref_valid_trim)
 next
  case (Suc n)
  show ?case
  proof (cases "referenceDef t xs")
   case None
   with Suc.prems ref_valid_trim[OF Suc.prems(2)] show ?thesis by auto
  next
   case (Some z)
   obtain k u v rs where z: "z=((k,u,v),rs)" by (metis prod.exhaust)
   have b: "referenceDef t xs = Some ((k,u,v),rs)" using Some z by simp
   have c: "definitions n t ((k,u,v)#ds) rs = (env,tx)" using b Suc.prems by simp
   show ?thesis by (rule Suc.IH[OF c]) (use ref_def_chars[OF b Suc.prems(2)] in blast)
  qed
 qed
 then show ?thesis using a by blast
qed

section \<open>Progress of the inline recognizers\<close>

text \<open>Express that a parser returned a suffix of its input.\<close>
definition iRest :: "glyphs \<Rightarrow> glyphs \<Rightarrow> bool" where
 "iRest xs ys \<longleftrightarrow> (\<exists>zs. xs = zs @ ys)"

text \<open>Allow an empty lexical match to preserve all input. The simplifier applies this
  rule automatically.\<close>
lemma iRest_self [simp]: "iRest xs xs"
 unfolding iRest_def by (rule exI[of _ "[]"]) simp

text \<open>Recognize the suffix after dropping a fixed number of characters. Used in iRest_tl.\<close>
lemma iRest_drop [simp]: "iRest xs (drop k xs)"
 unfolding iRest_def by (rule exI[of _ "take k xs"]) simp

text \<open>Recognize the suffix after a maximal matching run. Used in space_paid.\<close>
lemma iRest_dropWhile [simp]: "iRest xs (dropWhile p xs)"
 unfolding iRest_def by (rule exI[of _ "takeWhile p xs"]) simp

text \<open>Allow the scanner to discard a single character. Used in iRest_autoLink.\<close>
lemma iRest_tl [simp]: "iRest xs (tl xs)"
 using iRest_drop[of xs 1] by (simp add: drop_Suc)

text \<open>Turn the suffix relation into a length inequality. Used in scan_mass.\<close>
lemma iRest_mono: "iRest xs ys \<Longrightarrow> length ys \<le> length xs"
 unfolding iRest_def by auto

text \<open>Compose the remainders of successive inline parsers. Used in iRest_repeat.\<close>
lemma iRest_trans: "iRest xs ys \<Longrightarrow> iRest ys zs \<Longrightarrow> iRest xs zs"
 unfolding iRest_def by (metis append.assoc)

text \<open>Extend a suffix proof past a consumed leading character. Used in iRest_through.\<close>
lemma iRest_Cons: "iRest xs ys \<Longrightarrow> iRest (x#xs) ys"
 unfolding iRest_def by (metis append_Cons)

text \<open>Locate the unread suffix after scanning through a terminator. Used in
  iRest_pattern.\<close>
lemma iRest_through: "through xs stop = Some ys \<Longrightarrow> iRest xs ys"
 by (induction xs) (auto split: if_splits intro: iRest_Cons)

text \<open>Preserve the suffix relation over repeated lexical matches. Used in iRest_pattern.\<close>
lemma iRest_repeat:
 assumes h: "\<And>u v. f u = Some v \<Longrightarrow> iRest u v"
 shows "iRest xs (repeatP n f xs)"
proof (induction n arbitrary: xs)
 case 0 show ?case by simp
next
 case (Suc n)
 show ?case
 proof (cases "f xs")
  case None then show ?thesis by simp
 next
  case (Some ys)
  then show ?thesis using iRest_trans[OF h[OF Some] Suc.IH] by simp
 qed
qed

text \<open>Establish the suffix guarantee for the whole pattern interpreter. Used in
  C_patternL.\<close>
lemma iRest_pattern: "readP p xs = Some ys \<Longrightarrow> iRest xs ys"
proof (induction p arbitrary: xs ys)
 case (Lit x) then show ?case by (auto split: if_splits)
next
 case (Test a) then show ?case by (auto split: list.splits if_splits intro: iRest_Cons)
next
 case (ThenP p q)
 obtain mid where a: "readP p xs = Some mid" and b: "readP q mid = Some ys"
   using ThenP.prems by (cases "readP p xs") auto
 show ?case by (rule iRest_trans[OF ThenP.IH(1)[OF a] ThenP.IH(2)[OF b]])
next
 case (EitherP p q)
 have "readP p xs = Some ys \<or> readP q xs = Some ys"
   using EitherP.prems by (cases "readP p xs") (simp_all add: retry_def)
 then show ?case using EitherP.IH by blast
next
 case (StarP p)
 then show ?case by (auto intro: iRest_repeat)
next
 case (Through stop)
 then show ?case by (auto intro: iRest_through)
qed

text \<open>Require a successful lexical match on nonempty input to consume its first
  character.\<close>
definition headed :: "pattern \<Rightarrow> bool" where
 "headed p \<longleftrightarrow> (\<forall>c cs ys. readP p (c#cs) = Some ys \<longrightarrow> iRest cs ys)"

text \<open>Transfer initial consumption through sequential matching. Used in headed_html.\<close>
lemma headed_then: "headed p \<Longrightarrow> headed (p \<diamond> q)"
 unfolding headed_def
proof (intro allI impI)
 fix c cs ys
 assume p: "\<forall>c cs ys. readP p (c # cs) = Some ys \<longrightarrow> iRest cs ys"
 assume h: "readP (p \<diamond> q) (c#cs) = Some ys"
 obtain mid where a: "readP p (c#cs) = Some mid" and b: "readP q mid = Some ys"
   using h by (cases "readP p (c#cs)") auto
 have "iRest cs mid" using p a by blast
 then show "iRest cs ys" using iRest_pattern[OF b] by (rule iRest_trans)
qed

text \<open>Require both alternatives of a choice to consume their leading character on
  success. Used in headed_html.\<close>
lemma headed_choice:
 "headed p \<Longrightarrow> headed q \<Longrightarrow> headed (p \<oplus>\<^sub>l q)"
 unfolding headed_def by (auto simp: retry_def split: option.splits)

text \<open>Use a nonempty literal to establish lexical progress. Used in headed_html.\<close>
lemma headed_lit: "headed (Lit (a#xs))"
 unfolding headed_def by (auto split: if_splits)

text \<open>Show that successful raw HTML recognition consumes a leading character. Used in
  html_suffix.\<close>
lemma headed_html: "headed htmlP"
 unfolding htmlP_def openTag_def closeTag_def ascii_def list.map
 by (intro headed_choice headed_then headed_lit)

text \<open>Recover the suffix after a successful HTML match. Used in angle_paid.\<close>
lemma html_suffix:
 "readP htmlP (60#cs) = Some ys \<Longrightarrow> iRest cs ys"
 using headed_html unfolding headed_def by blast

text \<open>Check the suffix left by a backtick search. Used in code_paid.\<close>
lemma iRest_seek:
 "seekTicks xs w k acc = Some (body,ys) \<Longrightarrow>
    iRest xs ys \<and> length body + length ys \<le> length xs + length acc"
proof (induction xs arbitrary: k acc)
 case Nil then show ?case by (auto split: if_splits)
next
 case (Cons c cs)
 show ?case
 proof (cases "c=tick")
  case True
  with Cons.prems have h: "seekTicks cs w (k+1) (c#acc) = Some (body,ys)" by simp
  show ?thesis using Cons.IH[OF h] by (auto intro: iRest_Cons)
 next
  case False
  show ?thesis
  proof (cases "k=w")
   case True with False Cons.prems show ?thesis by (auto; arith)
  next
   case False
   then have h: "seekTicks cs w 0 ((if c=lf then sp else c)#acc) = Some (body,ys)"
     using Cons.prems \<open>c\<noteq>tick\<close> by simp
   show ?thesis using Cons.IH[OF h] by (auto intro: iRest_Cons)
  qed
 qed
qed

text \<open>Preserve the suffix relation after autolink recognition. Used in angle_paid.\<close>
lemma iRest_autoLink:
 assumes h: "autoLink cs = Some ((url,body),ys)"
 shows "iRest cs ys \<and> length url + length body \<le> 7 + 2 * (length cs - length ys)"
proof -
 let ?b = "takeWhile (\<lambda>c. 32<c \<and> \<not> has [60,62,127] c) cs"
 let ?r = "drop (length ?b) cs"
 have suffix: "iRest cs (tl ?r)" by (rule iRest_trans[OF iRest_drop iRest_tl])
 have l: "length ?b \<le> length cs" by (rule length_takeWhile_le)
 have u: "length ?b \<le> length cs - length (tl ?r)" using l by (simp; arith)
 have a: "body=?b \<and> ys=tl ?r \<and> (url=?b \<or> url=ascii ''mailto:'' @ ?b)"
   using h by (auto simp: autoLink_def Let_def split: if_splits)
 have m: "length (ascii ''mailto:'') = 7" by (simp add: ascii_def)
 show ?thesis using a u suffix by (elim conjE disjE; simp only: m length_append; arith)
qed

section \<open>Charging new nodes to the consumed prefix\<close>

text \<open>Choose the scanner allowance from fixed dictionary and parsing costs.\<close>
definition inlineK :: "tables \<Rightarrow> nat" where
 "inlineK t = 10 + refK t"

text \<open>Pay for scanner growth using the portion of input consumed by a step.\<close>
definition paid :: "tables \<Rightarrow> glyphs \<Rightarrow> scanner \<Rightarrow> scanner \<Rightarrow> bool" where
 "paid t cs s r \<longleftrightarrow> iRest cs (suffixI r) \<and>
   stack_mass (pieces r) \<le> stack_mass (pieces s) +
     inlineK t * Suc (length cs - length (suffixI r))"

text \<open>Combine a suffix fact and a storage estimate into a scanner charge. Used in
  push_paid.\<close>
lemma chargeI:
 assumes "iRest cs (suffixI r)"
     "stack_mass (pieces r) \<le> stack_mass (pieces s) + 10 +
       2 * (length cs - length (suffixI r)) + refK t * Suc (length cs - length (suffixI r))"
 shows "paid t cs s r"
 using assms by (simp add: paid_def inlineK_def add_mult_distrib; arith)

text \<open>Account for pushing a piece onto the pending stack. Used in plain_paid.\<close>
lemma push_paid:
 assumes "iRest cs ys" "piece_mass p \<le> 10 + 2 * (length cs - length ys)"
 shows "paid t cs s (pushPiece s p c ys)"
 by (rule chargeI; use assms in \<open>simp_all add: pushPiece_def; arith\<close>)

text \<open>Pay for ordinary text from the maximal run consumed. Used in angle_paid.\<close>
lemma plain_paid: "paid t cs s (plainStep s c cs)"
 unfolding plainStep_def Let_def
 by (rule push_paid; use length_takeWhile_le[of ordinary cs] in \<open>simp_all; arith\<close>)

text \<open>Charge a delimiter record to its marker run. Used in next_paid.\<close>
lemma marker_paid: "paid t cs s (markerStep t s c (c#cs))"
 unfolding markerStep_def Let_def
 by (rule push_paid; use length_takeWhile_le[of "(=) c" cs] in \<open>simp_all; arith\<close>)

text \<open>Pay for a code span or unmatched backticks from their source. Used in next_paid.\<close>
lemma code_paid: "paid t cs s (codeStep s (tick#cs))"
proof -
 let ?w = "length (runOf tick cs)"
 let ?ys = "drop ?w cs"
 have w: "?w \<le> length cs" by (rule length_takeWhile_le)
 show ?thesis
 proof (cases "seekTicks ?ys (Suc ?w) 0 []")
  case None
  have "paid t cs s (emitI s (Plain (tick#runOf tick cs)) tick ?ys)"
    by (rule push_paid; use w in \<open>simp_all; arith\<close>)
  then show ?thesis by (simp add: codeStep_def Let_def None)
 next
  case (Some pair)
  obtain body ys where e: "pair=(body,ys)" by (cases pair)
  have h: "seekTicks ?ys (Suc ?w) 0 [] = Some (body,ys)" using e Some by simp
  have r: "iRest cs ys" using iRest_seek[OF h] by (auto intro: iRest_trans[OF iRest_drop])
  have a: "length (padCode body) \<le> length body" by (simp add: padCode_def)
  have b: "length body + length ys \<le> length cs" using iRest_seek[OF h] by (simp; arith)
  have "paid t cs s (emitI s (InlineCode (padCode body)) tick ys)"
    by (rule push_paid[OF r]) (use a b in \<open>simp; arith\<close>)
  then show ?thesis by (simp add: codeStep_def Let_def h)
 qed
qed

text \<open>Cover HTML, autolink and literal cases at a less-than sign. Used in next_paid.\<close>
lemma angle_paid: "paid t cs s (angleStep s cs)"
proof (cases "autoLink cs")
 case None
 show ?thesis
 proof (cases "readP htmlP (60#cs)")
  case None then show ?thesis using \<open>autoLink cs = None\<close> by (simp add: angleStep_def plain_paid)
 next
  case (Some ys)
  have "paid t cs s (emitI s (InlineHTML (take (Suc (length cs)-length ys) (60#cs))) 62 ys)"
    by (rule push_paid[OF html_suffix[OF Some]]) (simp; arith)
  then show ?thesis by (simp add: angleStep_def None Some)
 qed
next
 case (Some pair)
 obtain url body ys where e: "pair=((url,body),ys)" by (metis prod.exhaust)
 have h: "autoLink cs = Some ((url,body),ys)" using Some e by simp
 have r: "iRest cs ys" and b: "length url + length body \<le> 7 + 2 * (length cs - length ys)"
   using iRest_autoLink[OF h] by auto
 have "paid t cs s (emitI s (Link False (Direct (url,[])) [Plain body]) 62 ys)"
   by (rule push_paid[OF r]) (use b in \<open>simp; arith\<close>)
 then show ?thesis by (simp add: h angleStep_def)
qed

text \<open>Pay for the text or break retained after whitespace. Used in next_paid.\<close>
lemma space_paid: "c=lf \<or> c=sp \<Longrightarrow> paid t cs s (spaceStep s (c#cs))"
proof (elim disjE)
 assume "c=lf"
 have "paid t cs s (emitI s (Break False) lf (dropWhile horizontal cs))"
   by (rule push_paid) simp_all
 then show ?thesis by (simp add: \<open>c=lf\<close> spaceStep_def Let_def)
next
 assume "c=sp"
 let ?pad = "runOf sp cs"
 let ?ys = "drop (length ?pad) cs"
 have a: "iRest cs (dropWhile horizontal (tl ?ys))"
   by (rule iRest_trans[OF iRest_drop iRest_trans[OF iRest_tl iRest_dropWhile]])
 have b: "paid t cs s (emitI s (Break v) lf (dropWhile horizontal (tl ?ys)))" for v
   by (rule push_paid[OF a]) simp
 have d: "paid t cs s (emitI s (Plain (sp#?pad)) sp ?ys)"
   by (rule push_paid; use length_takeWhile_le[of "(=) sp" cs] in \<open>simp_all; arith\<close>)
 show ?thesis by (simp add: \<open>c=sp\<close> spaceStep_def Let_def b d split: if_splits)
qed

text \<open>Estimate the body removed from the stack when a link closes. Used in close_paid.\<close>
lemma close_body_mass:
 "nodes_mass (resolveRuns (take (n-1) ps)) + stack_mass (drop n ps) \<le> stack_mass ps"
proof -
 have h: "stack_mass (take (n-1) ps) + stack_mass (drop n ps) \<le> stack_mass ps"
 proof (cases n)
  case 0 then show ?thesis by simp
 next
  case (Suc k)
  have eq: "stack_mass (take k ps) + stack_mass (drop k ps) = stack_mass ps"
    using sum_list_append[of "map piece_mass (take k ps)" "map piece_mass (drop k ps)"]
    by (simp only: map_append[symmetric] append_take_drop_id)
  have "stack_mass (tl (drop k ps)) \<le> stack_mass (drop k ps)" by (cases "drop k ps") simp_all
  then show ?thesis using eq by (simp add: Suc drop_Suc drop_tl; arith)
 qed
 show ?thesis using resolve_mass[of "take (n-1) ps"] h by arith
qed

text \<open>Account for the new link while releasing its saved body. Used in next_paid.\<close>
lemma close_paid: "paid t cs s (closeBracket t ks s cs)"
proof -
 have lit: "paid t cs s (emitI s (Plain [93]) 93 cs)" by (rule push_paid) simp_all
 have unlinked: "paid t cs s (Scan cs 93 (Node (Plain [93])#pieces s) (Suc (heightI s)) bs e)" for bs e
   by (rule chargeI) simp_all
 have linked: "paid t cs s (Scan ys c (Node (Link img d (resolveRuns (take (heightI s-k-1) (pieces s))))
                # drop (heightI s-k) (pieces s)) h bs e)"
   if a: "linkEnd t ks raw cs = Some ((d,c),ys)" for ys c img d k h bs e raw
 proof -
  have r: "iRest cs ys" using linkEnd_suffix[OF a] by (simp add: iRest_def)
  show ?thesis
    by (rule chargeI; use r close_body_mass[of "heightI s-k" "pieces s"] linkEnd_bound[OF a]
          in \<open>simp; arith\<close>)
 qed
 show ?thesis
   by (auto simp: closeBracket_def Let_def lit unlinked split: list.splits bracket.splits if_splits option.splits prod.splits; rule linked[simplified]; assumption)
qed

text \<open>Pay for a new bracket checkpoint at its opening character. Used in next_paid.\<close>
lemma open_paid: "iRest cs (tl xs) \<Longrightarrow> paid t cs s (openBracket s img xs)"
 by (rule chargeI; cases img; simp_all add: openBracket_def Let_def)

text \<open>Charge an entity expansion to the inline source. Used in next_paid.\<close>
lemma entity_paid:
 "entity t cs = Some (v,ys) \<Longrightarrow> paid t cs s (emitI s (Plain v) 59 ys)"
 by (rule chargeI; auto simp: iRest_def pushPiece_def dest: entity_suffix entity_bound; arith)

text \<open>Combine the charges of every inline dispatch branch. Used in nextInline_suffix.\<close>
lemma next_paid: "paid t cs s (nextInline t ks s c cs)"
proof -
 have escape: "paid t cs s (emitI s (Break True) lf (dropWhile horizontal (tl cs)))"
   by (rule push_paid[OF iRest_trans[OF iRest_tl iRest_dropWhile]]) simp
 have punct: "paid t cs s (emitI s (Plain [at0 cs]) (at0 cs) (tl cs))" by (rule push_paid) simp_all
 have ent: "paid t cs s (case entity t cs of None \<Rightarrow> plainStep s 38 cs | Some (v,ys) \<Rightarrow> emitI s (Plain v) 59 ys)"
   by (auto split: option.splits prod.splits simp: plain_paid intro: entity_paid)
 show ?thesis
   unfolding nextInline_def
   by (auto split: if_splits intro: escape punct ent code_paid angle_paid marker_paid open_paid close_paid space_paid plain_paid)
qed

text \<open>Show that each inline step leaves a suffix of the input after its first character.
  Used in next_fieldsL.\<close>
theorem nextInline_suffix:
 "\<exists>zs. cs = zs @ suffixI (nextInline t ks s c cs)"
 using next_paid[of t cs s ks c] unfolding paid_def iRest_def by blast

text \<open>Recover progress in the form needed by scanner iteration. Used in scan_mass.\<close>
lemma next_rest: "iRest cs (suffixI (nextInline t ks s c cs))"
 unfolding iRest_def by (rule nextInline_suffix)

text \<open>Accumulate step charges across the whole scan. Used in length_enc_scanner.\<close>
theorem scan_mass:
 "stack_mass (pieces (scanState n t ks s)) + inlineK t * length (suffixI (scanState n t ks s))
  \<le> stack_mass (pieces s) + inlineK t * length (suffixI s)"
proof (induction n arbitrary: s)
 case 0 then show ?case by simp
next
 case (Suc n)
 show ?case
 proof (cases "suffixI s")
  case Nil then show ?thesis by simp
 next
  case (Cons c cs)
  let ?r = "nextInline t ks s c cs"
  have len: "length (suffixI ?r) \<le> length cs" by (rule iRest_mono[OF next_rest])
  have eq: "inlineK t * Suc (length cs - length (suffixI ?r)) + inlineK t * length (suffixI ?r) =
            inlineK t * Suc (length cs)" by (subst distrib_left[symmetric]) (simp add: len)
  have h: "stack_mass (pieces ?r) \<le> stack_mass (pieces s) + inlineK t * Suc (length cs - length (suffixI ?r))"
    using next_paid[of t cs s ks c] unfolding paid_def by blast
  have "stack_mass (pieces (scanState n t ks ?r)) + inlineK t * length (suffixI (scanState n t ks ?r))
        \<le> stack_mass (pieces s) + inlineK t * Suc (length cs)"
    using Suc.IH[of ?r] eq h by arith
  then show ?thesis by (simp add: Cons)
 qed
qed

text \<open>Bound the completed inline forest after resolving delimiters. Used in
  printed_length.\<close>
theorem inlines_mass: "nodes_mass (inlines t ks xs) \<le> inlineK t * length xs"
proof -
 let ?s = "Scan xs lf [] 0 [] 0"
 have h: "stack_mass (scan (length xs) t ks ?s) \<le> inlineK t * length xs"
    using scan_mass[of "length xs" t ks ?s] by (simp add: scan_state_projection; arith)
 show ?thesis unfolding inlines_def by (rule order_trans[OF resolve_mass h])
qed

section \<open>The character alphabet is fixed across all inline reductions\<close>

text \<open>Constrain pending pieces for the scanner preservation argument.\<close>
abbreviation valid_stack where "valid_stack A ps \<equiv> stack_letters ps \<subseteq> A"

text \<open>Constrain finished inline nodes before they are serialized.\<close>
abbreviation valid_nodes where "valid_nodes A vs \<equiv> nodes_letters vs \<subseteq> A"

text \<open>Control the characters produced when an unmatched run becomes literal. Used in
  red_letters_next.\<close>
lemma literal_letters: "piece_letters p \<subseteq> A \<Longrightarrow> span_letters (literalPiece p) \<subseteq> A" by (cases p) auto

text \<open>Keep the characters in all parts of a reduction inside the chosen alphabet.\<close>
fun red_letters :: "nat set \<Rightarrow> reduction \<Rightarrow> bool" where
 "red_letters A (RScan ps todo) = (valid_stack A ps \<and> valid_stack A todo)"
| "red_letters A (RClose n b k ps todo) = (mark b \<in> A \<and> valid_stack A ps \<and> valid_stack A todo)"
| "red_letters A (RFind n b k ps todo rs acc) = (mark b \<in> A \<and> valid_stack A ps \<and>
     valid_stack A todo \<and> valid_stack A rs \<and> valid_nodes A acc)"
| "red_letters A (RFinish ps acc) = (valid_stack A ps \<and> valid_nodes A acc)"

text \<open>Preserve allowed characters in one delimiter reduction. Used in red_letters_keep.\<close>
lemma red_letters_next:
 "red_letters A s \<Longrightarrow> red_next s = Some t \<Longrightarrow> red_letters A t"
 apply (induction s rule: red_next.induct)
 apply (auto simp: found_run_def Let_def split: if_splits)
 by (blast dest: literal_letters)

text \<open>Lift character preservation along the reduction run. Used in reduce_letters.\<close>
lemma red_letters_keep:
 "B \<turnstile>\<^sub>R s \<longrightarrow>\<^sup>* u \<Longrightarrow> red_letters A s \<Longrightarrow> red_letters A u"
 by (induction rule: red_steps.induct) (blast intro: red_letters_next)+

text \<open>Restrict the text produced by emphasis matching. Used in finish_fieldsL.\<close>
lemma reduce_letters: "valid_stack A ps \<Longrightarrow> valid_nodes A (resolveRuns ps)"
proof -
 assume h: "valid_stack A ps"
 have c: "piece_letters (compact_piece p) = piece_letters p" for p by (cases p) simp_all
 have m: "stack_letters (map compact_piece ps) = stack_letters ps"
   by (induction ps) (simp_all add: c)
 have init: "red_letters A (RScan [] (rev (map compact_piece ps)))"
   proof -
   have e: "stack_letters (rev (map compact_piece ps)) = stack_letters (map compact_piece ps)"
      by (simp only: rev_map[symmetric] set_rev)
   show ?thesis by (simp only: red_letters.simps e m h) (simp add: h)
  qed
 from red_letters_keep[OF reduction_execution init] show ?thesis by simp
qed

section \<open>Alphabet preservation at every scanner step\<close>

text \<open>Collect the characters of the raw suffix saved by an opening bracket.\<close>
fun raw_chars :: "bracket \<Rightarrow> nat set" where
 "raw_chars (Bracket raw k img stamp) = set raw"

text \<open>Include every character that can remain live in the scanner.\<close>
definition live_chars :: "tables \<Rightarrow> scanner \<Rightarrow> bool" where
 "live_chars t s \<longleftrightarrow> valid_stack (ref_chars t) (pieces s) \<and>
           (\<forall>b\<in>set (brackets s). raw_chars b \<subseteq> ref_chars t)"

text \<open>Admit the fixed characters needed by inline parsing. Used in live_open.\<close>
lemma ref_const: "c \<le> 1114111 \<Longrightarrow> c \<in> ref_chars t" by (rule subsetD[OF ref_chars_unicode]) simp

text \<open>Keep the live alphabet invariant when pushing a piece. Used in live_close.\<close>
lemma live_push:
 "live_chars t s \<Longrightarrow> piece_letters p \<subseteq> ref_chars t \<Longrightarrow> live_chars t (pushPiece s p c ys)"
 by (simp add: live_chars_def pushPiece_def)

text \<open>Check the stored state at an opening bracket. Used in live_next.\<close>
lemma live_open:
 "live_chars t s \<Longrightarrow> valid_ref_word t xs \<Longrightarrow> live_chars t (openBracket s img xs)"
 by (cases img) (auto simp: live_chars_def openBracket_def Let_def intro: ref_const)

text \<open>Constrain characters contributed by a link address. Used in live_close.\<close>
lemma ref_link_letters:
 "linkEnd t ks raw xs = Some ((d,c),ys) \<Longrightarrow> valid_ref_word t raw \<Longrightarrow>
      valid_ref_word t xs \<Longrightarrow> address_letters d \<subseteq> ref_chars t"
 by (drule (2) ref_linkEnd_chars) (auto split: address.splits prod.splits)

text \<open>Restrict a prefix of a valid pending stack to the same alphabet. Used in
  activePieces_domainW.\<close>
lemma stack_take_letters: "valid_stack A ps \<Longrightarrow> valid_stack A (take n ps)"
 by (auto dest: in_set_takeD)

text \<open>Restrict a suffix of a valid pending stack to the same alphabet. Used in
  live_close.\<close>
lemma stack_drop_letters: "valid_stack A ps \<Longrightarrow> valid_stack A (drop n ps)"
 by (auto dest: in_set_dropD)

text \<open>Preserve live characters when closing a bracket. Used in live_next.\<close>
lemma live_close:
 assumes h: "live_chars t s" and cs: "valid_ref_word t xs"
 shows "live_chars t (closeBracket t ks s xs)"
proof -
 have stk: "valid_stack (ref_chars t) (pieces s)"
    and bs: "\<forall>b\<in>set (brackets s). raw_chars b \<subseteq> ref_chars t"
    using h unfolding live_chars_def by auto
 have rs: "valid_nodes (ref_chars t) (resolveRuns (take n (pieces s)))" for n
    by (rule reduce_letters[OF stack_take_letters[OF stk]])
 have dr: "valid_stack (ref_chars t) (drop n (pieces s))" for n
    by (rule stack_drop_letters[OF stk])
 have liter: "live_chars t (emitI s (Plain [93]) 93 xs)"
    by (rule live_push[OF h]) (auto intro: ref_const)
 show ?thesis
 proof (cases "brackets s")
  case Nil then show ?thesis by (simp add: closeBracket_def liter)
 next
  case (Cons b older)
  obtain raw k img stamp where e: "b=Bracket raw k img stamp" by (cases b)
  have raw: "valid_ref_word t raw" and older: "\<forall>b\<in>set older. raw_chars b \<subseteq> ref_chars t"
    using bs by (simp_all add: Cons e)
  have unlinked: "live_chars t (Scan xs 93 (Node (Plain [93])#pieces s) (Suc (heightI s)) older (epoch s))"
    using stk older by (auto simp: live_chars_def intro: ref_const)
  have linked: "live_chars t (Scan ys c (Node (Link img d (resolveRuns (take n (pieces s))))
                 # drop m (pieces s)) q older r)" if a: "linkEnd t ks raw xs = Some ((d,c),ys)" for ys c d n m q r img
     using ref_link_letters[OF a raw cs] rs[of n] dr[of m] older by (auto simp: live_chars_def)
  show ?thesis
    by (auto simp: closeBracket_def Cons e Let_def unlinked split: if_splits option.splits prod.splits; rule linked; assumption)
 qed
qed

text \<open>Check the characters accumulated by the ordinary text branch. Used in live_angle.\<close>
lemma live_plain: "live_chars t s \<Longrightarrow> valid_ref_word t (c#cs) \<Longrightarrow> live_chars t (plainStep s c cs)"
 unfolding plainStep_def Let_def
 by (rule live_push; auto dest: set_takeWhileD)

text \<open>Check the marker run added by emphasis dispatch. Used in live_next.\<close>
lemma live_marker: "live_chars t s \<Longrightarrow> c \<in> ref_chars t \<Longrightarrow> live_chars t (markerStep t s c xs)"
 unfolding markerStep_def Let_def
 by (rule live_push; simp add: classify_def Let_def)

text \<open>Restrict the text extracted by the closing backtick search. Used in live_code.\<close>
lemma seek_letters:
 "seekTicks xs w k acc = Some (body,ys) \<Longrightarrow> valid_ref_word t xs \<Longrightarrow>
     valid_ref_word t acc \<Longrightarrow> valid_ref_word t body"
proof (induction xs arbitrary: k acc)
 case Nil
 have h: "valid_ref_word t (drop k acc)" by (rule subset_trans[OF set_drop_subset Nil.prems(3)])
 have z: "body = rev (drop k acc)" using Nil.prems(1) by (auto split: if_splits)
 show ?case by (simp add: z h)
next
 case (Cons c cs)
 have ok: "valid_ref_word t cs" "valid_ref_word t (c#acc)" using Cons.prems(2,3) by auto
 have ok': "valid_ref_word t ((if c=lf then sp else c)#acc)" using ok by (auto intro: ref_const)
 show ?case
 proof (cases "c=tick")
  case True
  have a: "seekTicks cs w (k+1) (c#acc) = Some (body,ys)" using True Cons.prems(1) by simp
  show ?thesis by (rule Cons.IH[OF a ok(1) ok(2)])
 next
  case False
  show ?thesis
  proof (cases "k=w")
   case True
   have h: "valid_ref_word t (drop k acc)" by (rule subset_trans[OF set_drop_subset Cons.prems(3)])
   have z: "body = rev (drop k acc)" using False True Cons.prems(1) by simp
   show ?thesis by (simp add: z h)
  next
   case False
   have a: "seekTicks cs w 0 ((if c=lf then sp else c)#acc) = Some (body,ys)"
      using False \<open>c\<noteq>tick\<close> Cons.prems(1) by simp
   show ?thesis by (rule Cons.IH[OF a ok(1) ok'])
  qed
 qed
qed

text \<open>Preserve live characters in the code span branch. Used in live_next.\<close>
lemma live_code:
 assumes h: "live_chars t s" and xs: "valid_ref_word t xs"
 shows "live_chars t (codeStep s xs)"
proof -
 let ?ticks = "runOf tick xs"
 let ?w = "length ?ticks"
 let ?ys = "drop ?w xs"
 have ct: "valid_ref_word t ?ticks" using xs by (auto dest!: set_takeWhileD)
 have cr: "valid_ref_word t ?ys" by (rule subset_trans[OF set_drop_subset xs])
 show ?thesis
 proof (cases "seekTicks ?ys ?w 0 []")
  case None
  have "live_chars t (emitI s (Plain ?ticks) tick ?ys)"
    by (rule live_push[OF h]) (simp only: piece_letters.simps span_letters.simps ct)
  then show ?thesis by (simp add: codeStep_def Let_def None)
 next
  case (Some pair)
  obtain body ys where e: "pair=(body,ys)" by (cases pair)
  have a: "seekTicks ?ys ?w 0 [] = Some (body,ys)" using Some e by simp
  have b: "valid_ref_word t body" by (rule seek_letters[OF a cr]) simp
  have p: "valid_ref_word t (padCode body)"
     using b by (cases body) (auto simp: padCode_def split: if_splits dest: in_set_butlastD)
  have "live_chars t (emitI s (InlineCode (padCode body)) tick ys)"
    by (rule live_push[OF h]) (simp only: piece_letters.simps span_letters.simps p)
  then show ?thesis by (simp add: codeStep_def Let_def a)
 qed
qed

text \<open>Check the characters introduced by whitespace handling. Used in live_next.\<close>
lemma live_space:
 assumes h: "live_chars t s" and xs: "valid_ref_word t xs"
 shows "live_chars t (spaceStep s xs)"
proof -
 have a: "valid_ref_word t (runOf sp xs)" using xs by (auto dest!: set_takeWhileD)
 have lit: "live_chars t (emitI s (Plain (runOf sp xs)) sp ys)" for ys
   by (rule live_push[OF h]) (simp only: piece_letters.simps span_letters.simps a)
 have br: "live_chars t (emitI s (Break b) lf ys)" for b ys by (rule live_push[OF h]) simp
 show ?thesis unfolding spaceStep_def Let_def
   by (simp add: lit br split: if_split)
qed

text \<open>Restrict the text of a successful autolink. Used in live_angle.\<close>
lemma auto_letters:
 assumes xs: "valid_ref_word t cs" and h: "autoLink cs = Some ((url,body),ys)"
 shows "valid_ref_word t url \<and> valid_ref_word t body"
proof -
 let ?b = "takeWhile (\<lambda>c. 32<c \<and> \<not> has [60,62,127] c) cs"
 have b: "valid_ref_word t ?b" using xs by (auto dest!: set_takeWhileD)
 have a: "body=?b \<and> (url=?b \<or> url=ascii ''mailto:'' @ ?b)"
   using h by (auto simp: autoLink_def Let_def split: if_splits)
 have char_ok: "nat_of_char c \<le> 1114111" for c unfolding nat_of_char_def using nat_of_char_less_256[of c] by arith
 have m: "valid_ref_word t (ascii ''mailto:'')"
    by (rule subset_trans[OF _ ref_chars_unicode]) (simp add: ascii_def char_ok)
 show ?thesis using a b m by auto
qed

text \<open>Check all cases beginning with an angle bracket. Used in live_next.\<close>
lemma live_angle:
 assumes h: "live_chars t s" and cs: "valid_ref_word t cs"
 shows "live_chars t (angleStep s cs)"
proof -
 have w: "valid_ref_word t (60#cs)" using cs by (auto intro: ref_const)
 have plain: "live_chars t (plainStep s 60 cs)" by (rule live_plain[OF h w])
 have html: "live_chars t (emitI s (InlineHTML (take n (60#cs))) 62 ys)" for n ys
   by (rule live_push[OF h]) (simp only: piece_letters.simps span_letters.simps; rule subset_trans[OF set_take_subset w])
 have link: "live_chars t (emitI s (Link False (Direct (url,[])) [Plain body]) 62 ys)"
   if "autoLink cs = Some ((url,body),ys)" for url body ys
   by (rule live_push[OF h]) (use auto_letters[OF cs that] in auto)
 show ?thesis by (auto simp: angleStep_def plain html split: option.splits prod.splits intro: link)
qed

text \<open>Combine the character invariants for a single inline step. Used in live_scan.\<close>
lemma live_next:
 assumes h: "live_chars t s" and w: "valid_ref_word t (c#cs)"
 shows "live_chars t (nextInline t ks s c cs)"
proof -
 have cs: "valid_ref_word t cs" and c: "c\<in>ref_chars t" using w by auto
 have a: "at0 cs \<in> ref_chars t" using cs by (cases cs) (auto intro: ref_const)
 have escape: "live_chars t (emitI s (Break True) lf (dropWhile horizontal (tl cs)))"
   by (rule live_push[OF h]) simp
 have punct: "live_chars t (emitI s (Plain [at0 cs]) (at0 cs) (tl cs))"
   by (rule live_push[OF h]) (simp add: a)
 have plain: "live_chars t (plainStep s c cs)" by (rule live_plain[OF h w])
 have ep: "live_chars t (emitI s (Plain v) 59 ys)" if "entity t cs = Some (v,ys)" for v ys
   by (rule live_push[OF h]) (simp only: piece_letters.simps span_letters.simps ref_entity_chars[OF that])
 have ent: "live_chars t (case entity t cs of None \<Rightarrow> plainStep s c cs | Some (v,ys) \<Rightarrow> emitI s (Plain v) 59 ys)"
   by (auto split: option.splits prod.splits simp: plain intro: ep)
 have cond: "live_chars t x \<Longrightarrow> live_chars t y \<Longrightarrow> live_chars t (if b then x else y)" for b x y
   by (cases b) simp_all
 show ?thesis
   unfolding nextInline_def
   by (intro cond escape punct ent plain live_code[OF h w] live_angle[OF h cs]
         live_marker[OF h c] live_open[OF h w] live_open[OF h cs] live_close[OF h cs] live_space[OF h w])
qed

text \<open>Iterate character preservation over live scanner states. Used in scan_letters.\<close>
lemma live_scan:
 assumes h: "live_chars t s" and v: "valid_ref_word t (suffixI s)"
 shows "live_chars t (scanState n t ks s)"
 using h v
proof (induction n arbitrary: s)
 case 0 then show ?case by simp
next
 case (Suc n)
 show ?case
 proof (cases "suffixI s")
  case Nil then show ?thesis using Suc.prems(1) by simp
 next
  case (Cons c cs)
  have w: "valid_ref_word t (c#cs)" using Suc.prems(2) Cons by simp
  obtain zs where z: "cs = zs @ suffixI (nextInline t ks s c cs)"
     using nextInline_suffix[of cs t ks s c] by blast
  have v': "valid_ref_word t (suffixI (nextInline t ks s c cs))"
    using w by (subst (asm) z) auto
  show ?thesis using Suc.IH[OF live_next[OF Suc.prems(1) w] v'] by (simp add: Cons)
 qed
qed

text \<open>Transfer the live-state guarantee to the final piece stack. Used in finish_fieldsL.\<close>
theorem scan_letters:
 assumes h: "valid_ref_word t xs"
 shows "stack_letters (pieces (scanState n t ks (Scan xs lf [] 0 [] 0))) \<subseteq> ref_chars t"
proof -
 have "live_chars t (scanState n t ks (Scan xs lf [] 0 [] 0))"
   by (rule live_scan) (simp_all add: live_chars_def h)
 then show ?thesis unfolding live_chars_def by blast
qed

text \<open>Restrict the finished inline tree to the reference alphabet. Used in valid_printed.\<close>
theorem inlines_letters:
 assumes h: "valid_ref_word t xs"
 shows "nodes_letters (inlines t ks xs) \<subseteq> ref_chars t"
 unfolding inlines_def
 by (rule reduce_letters) (use scan_letters[OF h, of "length xs" ks] in \<open>simp add: scan_state_projection\<close>)

end
