theory Inline_Rules
imports CommonMark_LBT.Classical_CommonMark Wire Block_Rules
begin

text \<open>Implement one inline decision on the active scanner fields. The source and relative
  counters recover the visible openings while older records remain untouched.\<close>

section \<open>A scanner with explicit source suffixes\<close>

text \<open>Represent an opener by its suffix, saved height, image flag and epoch.\<close>
type_synonym bracketStateW = "glyphs \<times> nat \<times> bool \<times> nat"

text \<open>Group scanner fields in the form required by the local inline implementation.\<close>
type_synonym frontStateW = "glyphs \<times> nat \<times> span_cell list \<times> nat \<times> bracketStateW list \<times> nat"

text \<open>Supply definitions and the shared source alongside the active scanner.\<close>
type_synonym frontInputW = "nat option list \<times> glyphs \<times> scanner"

text \<open>Project the four fields of a saved opening bracket.\<close>
fun bracketState :: "bracket \<Rightarrow> bracketStateW" where
 "bracketState (Bracket ys h img e) = (ys,h,img,e)"

text \<open>Expose a scanner as a tuple with encoded pieces and explicit opening records.\<close>
definition frontState :: "scanner \<Rightarrow> frontStateW" where
 "frontState s = (suffixI s, prior s, enc_stack (pieces s), heightI s,
                  map bracketState (brackets s), epoch s)"

text \<open>Recover a reachable full scan from which the visible scanner was obtained. Used in
  front_bracketsW.\<close>
lemma front_originW:
 assumes h: "frontDomainL t (d,x,s)"
 obtains i where "i < length x" "s = truncateL (scanned t (map fst (unpack_refs d)) x i)"
   "set d \<subseteq> ref_alphabet t" "valid_ref_word t x"
proof -
 obtain i e js where i: "i < length x" "s = truncateL (scanned t (map fst (unpack_refs d)) x i)"
    and r: "reachableL t (ScannerStore d e x (()#js)
      (enc_scanner x (scanned t (map fst (unpack_refs d)) x i)))"
   using h unfolding frontDomainL_def nextDomainL_def case_prod_conv Let_def by blast
 show thesis by (rule that[OF i]) (use reachableL_valid[OF r] in simp_all)
qed

text \<open>Limit one step to introducing at most one new bracket record. Used in
  front_bracketsW.\<close>
lemma advance_bracketsW:
 "length (brackets (advanceI t ks s)) \<le> Suc (length (brackets s))"
proof -
 have push: "brackets (pushPiece s p a rs) = brackets s" for p a rs
   by (simp add: pushPiece_def)
 have plain: "brackets (plainStep s c cs) = brackets s" for c cs
   by (simp add: plainStep_def Let_def push)
 have marker: "brackets (markerStep t s c cs) = brackets s" for c cs
   by (simp add: markerStep_def Let_def push)
 have space: "brackets (spaceStep s cs) = brackets s" for cs
   by (simp add: spaceStep_def Let_def push split: if_splits)
 have code_arm: "brackets (codeStep s cs) = brackets s" for cs
   by (simp add: codeStep_def Let_def push split: option.splits prod.splits)
 have angle: "brackets (angleStep s cs) = brackets s" for cs
   by (simp add: angleStep_def Let_def push plain split: option.splits prod.splits)
 have close_arm: "length (brackets (closeBracket t ks s cs)) \<le> Suc (length (brackets s))" for cs
   by (auto simp: closeBracket_def push Let_def split: list.splits bracket.splits option.splits prod.splits)
 have nxt: "length (brackets (nextInline t ks s c cs)) \<le> Suc (length (brackets s))" for c cs
   by (simp add: nextInline_def push plain marker space code_arm angle openBracket_def
       Let_def close_arm split: if_splits option.splits prod.splits)
 show ?thesis by (cases "suffixI s") (simp_all add: advanceI_def nxt)
qed

text \<open>Bound the openings retained in the truncated view before dispatch. Used in
  builds_frontTickL.\<close>
lemma front_bracketsW:
 assumes h: "frontDomainL t (d,x,s)"
 shows "length (brackets (advanceI t (map fst (unpack_refs d)) s)) \<le> 3"
proof -
 obtain i where eq: "s = truncateL (scanned t (map fst (unpack_refs d)) x i)"
   using h by (elim front_originW)
 show ?thesis by (rule order_trans[OF advance_bracketsW]) (simp add: truncateL_def eq)
qed

text \<open>Separate the stored counters and span fields of the scanner. Used in
  front_scannerW.\<close>
lemma scanner_fieldsW:
 assumes h: "set (enc_scanner x u) \<subseteq> scanner_cells t"
     and pr: "prior s = prior u" and pc: "pieces s = pieces u"
 shows "set (enc_scanner x s) \<subseteq> scanner_cells t"
 using h by (auto simp: enc_scanner_def scanner_cells_def pr pc)

text \<open>Recover the visible fields from the full scanner representation. Used in
  builds_frontTickL.\<close>
lemma front_scannerW:
 assumes h: "frontDomainL t (d,x,s)"
 shows "set (enc_scanner x (advanceI t (map fst (unpack_refs d)) s)) \<subseteq> scanner_cells t"
proof -
 let ?ks = "map fst (unpack_refs d)"
 obtain i where i: "i < length x" and s: "s = truncateL (scanned t ?ks x i)"
   and x: "valid_ref_word t x" using h by (elim front_originW)
 let ?u = "scanned t ?ks x i"
 have good: "read_brackets x (bracket_code x ?u) = bracket_view ?u"
   by (rule scanner_bracket_bound(1)[OF nextInline_suffix less_imp_le[OF i]]) simp
 have act: "front_scan x (squash x ?u) = s"
   unfolding s truncateL_def by (rule read_front_scan[OF good])
 have same: "prior (advanceI t ?ks s) = prior (scanned t ?ks x (Suc i)) \<and>
             pieces (advanceI t ?ks s) = pieces (scanned t ?ks x (Suc i))"
   using compact_next_projection[OF good, where t=t and ks="?ks"]
   by (simp only: compact_next_def Let_def act scan_last, simp add: squash_def)
 show ?thesis by (rule scanner_fieldsW[OF enc_scanner_alphabet[OF x]
                     conjunct1[OF same] conjunct2[OF same]])
qed

text \<open>Begin the structural encoding of span_cell so bounded programs can pass values of
  this type through the common tree interface.\<close>
instantiation span_cell :: coded
begin

text \<open>Assign each span cell a tree representation for structural processing.\<close>
definition wire_span_cell where
 "wire (c::span_cell) = (case c of GlyphToken x \<Rightarrow> doneL (wire x)
   | _ \<Rightarrow> moreL (symbolL (span_alphabet {}) c))"

text \<open>Register the encoding of span_cell for type inference when wire is applied to a
  value of this type.\<close>
instance ..
end

text \<open>Expose the character payload of a glyph cell in the tree code. Used in
  inj_wire_span.\<close>
lemma wire_glyph [simp]: "wire (GlyphToken x) = doneL (wire x)" by (simp add: wire_span_cell_def)

text \<open>Distinguish structural span tags from encoded glyphs. Used in inj_wire_span.\<close>
lemma wire_nonglyph: "c \<in> span_alphabet {} \<Longrightarrow> wire c = moreL (symbolL (span_alphabet {}) c)"
 by (cases c) (auto simp: wire_span_cell_def span_alphabet_def)

text \<open>Separate arbitrary character values from the finite structural span cases. Used in
  inj_wire_span.\<close>
lemma span_casesW: "(\<exists>n. c = GlyphToken n) \<or> c \<in> span_alphabet {}"
 by (cases c) (auto simp: span_alphabet_def image_iff)

text \<open>Recover the original span symbol from its structural representation. Used in
  span_membershipW.\<close>
lemma inj_wire_span: "inj (wire :: span_cell \<Rightarrow> datumL)"
proof (rule injI)
 fix x y :: span_cell
 assume e: "wire x = wire y"
 have fin: "finite (span_alphabet {})" by (rule finite_span_alphabet) simp
 have clash: "wire (GlyphToken n) \<noteq> wire z" if a: "z \<in> span_alphabet {}" for z n
  by (simp only: wire_glyph wire_nonglyph[OF a] datumL.inject datumL.distinct, simp)
 have same: "wire (GlyphToken n) = wire (GlyphToken m) \<Longrightarrow> n=m" for n m
  by (simp add: inj_eq[OF inj_wire_nat])
 have reg: "x=y" if a: "x \<in> span_alphabet {}" "y \<in> span_alphabet {}"
   using e unfolding wire_nonglyph[OF a(1)] wire_nonglyph[OF a(2)]
    by (auto intro: inj_onD[OF inj_symbolL[OF fin] _ a(1) a(2)])
 show "x=y" using e span_casesW[of x] span_casesW[of y] by (metis reg same clash)
qed

text \<open>Construct the glyph-cell representation for an inline character. The wire method
  applies this rule to matching goals.\<close>
lemma C_glyph [wired]: "A \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. GlyphToken (f s))"
 by (simp only: wire_glyph, rule builds_fork[OF builds_nil])

section \<open>Local scanner expressions\<close>

text \<open>Express bounded computability of a scanner through the code of its visible fields.\<close>
abbreviation D where "D A s \<equiv> A \<turnstile>\<^sub>C (\<lambda>x. frontState (s x))"

text \<open>Project the unread suffix from a computable scanner. The wire method applies this
  rule to matching goals.\<close>
lemma D_suffixI [wired]: "D A s \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>x. suffixI (s x))"
 unfolding frontState_def by (drule C_fst) simp

text \<open>Recover the preceding character used by flanking tests. The wire method applies
  this rule to matching goals.\<close>
lemma D_prior [wired]: "D A s \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>x. prior (s x))"
 unfolding frontState_def by (drule C_snd, drule C_fst) simp

text \<open>Extract the cell code of the pending piece stack. The wire method applies this rule
  to matching goals.\<close>
lemma D_pieces [wired]: "D A s \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>x. enc_stack (pieces (s x)))"
 unfolding frontState_def by (drule C_snd, drule C_snd, drule C_fst) simp

text \<open>Read the current piece height for relative bracket coordinates. The wire method
  applies this rule to matching goals.\<close>
lemma D_heightI [wired]: "D A s \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>x. heightI (s x))"
 unfolding frontState_def by (drule C_snd, drule C_snd, drule C_snd, drule C_fst) simp

text \<open>Expose the saved openings as a list of structural records. The wire method applies
  this rule to matching goals.\<close>
lemma D_brackets [wired]: "D A s \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>x. map bracketState (brackets (s x)))"
 unfolding frontState_def by (drule C_snd, drule C_snd, drule C_snd, drule C_snd, drule C_fst) simp

text \<open>Read the epoch used to disable earlier link openers. The wire method applies this
  rule to matching goals.\<close>
lemma D_epoch [wired]: "D A s \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>x. epoch (s x))"
 unfolding frontState_def by (drule C_snd, drule C_snd, drule C_snd, drule C_snd, drule C_snd) simp

text \<open>Assemble a scanner implementation from programs for its component fields. The wire
  method applies this rule to matching goals.\<close>
lemma D_Scan [wired]:
 "A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C c \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. enc_stack (ps s)) \<Longrightarrow> A \<turnstile>\<^sub>C h \<Longrightarrow>
   A \<turnstile>\<^sub>C (\<lambda>s. map bracketState (bs s)) \<Longrightarrow> A \<turnstile>\<^sub>C e \<Longrightarrow>
   D A (\<lambda>s. Scan (xs s) (c s) (ps s) (h s) (bs s) (e s))"
 unfolding frontState_def scanner.sel by wire

text \<open>Choose between two scanner computations by a computed condition. Used in
  D_case_option.\<close>
lemma D_if [wired]:
 "A \<turnstile>\<^sub>C b \<Longrightarrow> D A f \<Longrightarrow> D A g \<Longrightarrow> D A (\<lambda>x. if b x then f x else g x)"
 by (simp only: if_distrib[of frontState]) wire

text \<open>Carry the scanner implementation through pair elimination. The wire method applies
  this rule to matching goals.\<close>
lemma D_case_prod [wired]:
 assumes "D A (\<lambda>x. f x (fst (p x)) (snd (p x)))"
 shows "D A (\<lambda>x. case p x of (a,b) \<Rightarrow> f x a b)"
 unfolding case_prod_beta by (rule assms)

text \<open>Carry the scanner implementation through the cases of an optional value. The wire
  method applies this rule to matching goals.\<close>
lemma D_case_option [wired]:
 assumes "A \<turnstile>\<^sub>C u" "D A z" "D A (\<lambda>s. f s (the (u s)))"
 shows "D A (\<lambda>s. case u s of None \<Rightarrow> z s | Some x \<Rightarrow> f s x)"
 by (rule builds_change[OF D_if[OF C_none[OF assms(1)] assms(2,3)]],
     rename_tac s, case_tac "u s") simp_all

text \<open>Allow a local binding in a scanner rule by expanding its body. The wire method
  applies this rule to matching goals.\<close>
lemma D_Let [wired]: "D A (\<lambda>x. f x (g x)) \<Longrightarrow> D A (\<lambda>x. let v=g x in f x v)"
 unfolding Let_def by assumption

section \<open>Extending the postfix piece stream\<close>

text \<open>Identify the cells contributed by one pending piece.\<close>
fun pieceCellsW where
 "pieceCellsW (Node v) = enc_span v @ [AddPiece]"
| "pieceCellsW (Run d k) =
   BeginWidth # replicate k IncWidth @ [EndWidth (mark d=42) (opens d) (closes d)]"

text \<open>Separate the contribution of the leading piece in the encoded stack. Used in
  C_stack_consW.\<close>
lemma stack_consW: "enc_stack (p#ps) = enc_stack ps @ pieceCellsW p" by (cases p) simp_all

text \<open>Construct the code obtained by prepending a pending piece. The wire method applies
  this rule to matching goals.\<close>
lemma C_stack_consW [wired]:
 "A \<turnstile>\<^sub>C (\<lambda>x. pieceCellsW (p x)) \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>x. enc_stack (ps x)) \<Longrightarrow>
  A \<turnstile>\<^sub>C (\<lambda>x. enc_stack (p x#ps x))"
 unfolding stack_consW by wire

text \<open>Embed a completed inline node into the representation of pending pieces. Used in
  D_emitI.\<close>
lemma C_piece_node [wired]:
 "A \<turnstile>\<^sub>C (\<lambda>x. enc_span (v x)) \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>x. pieceCellsW (Node (v x)))"
 unfolding pieceCellsW.simps by wire

text \<open>Produce the sequence of glyph cells for a computed text field. The wire method
  applies this rule to matching goals.\<close>
lemma C_text_cells [wired]: "A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>x. text_cells (xs x))"
proof -
 have eq: "text_cells ys = BeginText # map GlyphToken (rev ys)" for ys
    by (induction ys) simp_all
 show "A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>x. text_cells (xs x))" unfolding eq by wire
qed

text \<open>Construct the code of an ordinary text span. The wire method applies this rule to
  matching goals.\<close>
lemma C_enc_plain [wired]: "A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>x. enc_span (Plain (xs x)))"
 unfolding enc_span.simps by wire

text \<open>Construct the code of an inline code span. The wire method applies this rule to
  matching goals.\<close>
lemma C_enc_code [wired]: "A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>x. enc_span (InlineCode (xs x)))"
 unfolding enc_span.simps by wire

text \<open>Construct the code of a raw inline HTML span. The wire method applies this rule to
  matching goals.\<close>
lemma C_enc_html [wired]: "A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>x. enc_span (InlineHTML (xs x)))"
 unfolding enc_span.simps by wire

text \<open>Implement a fixed two-entry table by testing the Boolean argument. Used in
  C_enc_break.\<close>
lemma C_bool_tableW:
 assumes b: "A \<turnstile>\<^sub>C b"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. f (b s::bool))"
 by (rule builds_change[OF C_if[OF b C_const[where a="f True"] C_const[where a="f False"]]],
     rename_tac s, case_tac "b s") simp_all

text \<open>Select a hard or soft break cell from its flag. The wire method applies this rule
  to matching goals.\<close>
lemma C_enc_break [wired]: "A \<turnstile>\<^sub>C b \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. enc_span (Break (b s)))"
 by (rule C_bool_tableW[where f="\<lambda>b. enc_span (Break b)"])

text \<open>Build the EndWidth tag from the three computed flags that terminate the width
  field. The wire method applies this rule to matching goals.\<close>
lemma C_widthW [wired]:
 assumes a: "A \<turnstile>\<^sub>C a" and b: "A \<turnstile>\<^sub>C b" and c: "A \<turnstile>\<^sub>C c"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. EndWidth (a s) (b s) (c s))"
proof -
 have one: "A \<turnstile>\<^sub>C (\<lambda>s. EndWidth i j (c s))" for i j by (rule C_bool_tableW[OF c])
 have two: "A \<turnstile>\<^sub>C (\<lambda>s. EndWidth i (b s) (c s))" for i
   by (rule builds_change[OF C_if[OF b one[of i True] one[of i False]]],
       rename_tac s, case_tac "b s") simp_all
 show ?thesis by (rule builds_change[OF C_if[OF a two[of True] two[of False]]],
        rename_tac s, case_tac "a s") simp_all
qed

text \<open>Update the scanner after pushing a new pending piece. Used in D_emitI.\<close>
lemma D_pushPiece [wired]:
 "D A s \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>x. pieceCellsW (p x)) \<Longrightarrow> A \<turnstile>\<^sub>C c \<Longrightarrow> A \<turnstile>\<^sub>C xs \<Longrightarrow>
   D A (\<lambda>x. pushPiece (s x) (p x) (c x) (xs x))"
 unfolding pushPiece_def by wire

text \<open>Implement emission of a completed node into the scanner. The wire method applies
  this rule to matching goals.\<close>
lemma D_emitI [wired]:
 "D A s \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>x. enc_span (v x)) \<Longrightarrow> A \<turnstile>\<^sub>C c \<Longrightarrow> A \<turnstile>\<^sub>C xs \<Longrightarrow>
   D A (\<lambda>x. emitI (s x) (v x) (c x) (xs x))"
 by (rule D_pushPiece, assumption, rule C_piece_node, assumption+)

section \<open>Plain text, spacing, delimiters and opening brackets\<close>

text \<open>Recognize an initial run of the selected character. The wire method applies this
  rule to matching goals.\<close>
lemma C_runOfW [wired]:
 "A \<turnstile>\<^sub>C c \<Longrightarrow> A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. runOf (c s) (xs s))" by (rule C_takeWhile[where p="(=)"]) wire+

text \<open>Compute a flanking decision from the neighboring Unicode classes. The wire method
  applies this rule to matching goals.\<close>
lemma C_flank [wired]:
 "A \<turnstile>\<^sub>C a \<Longrightarrow> A \<turnstile>\<^sub>C b \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. flank t (a s) (b s))"
 unfolding flank_def by wire

text \<open>Assemble the delimiter metadata and pending width of a run. The wire method applies
  this rule to matching goals.\<close>
lemma C_run_pieceW [wired]:
 "A \<turnstile>\<^sub>C a \<Longrightarrow> A \<turnstile>\<^sub>C c \<Longrightarrow> A \<turnstile>\<^sub>C b \<Longrightarrow> A \<turnstile>\<^sub>C n \<Longrightarrow> A \<turnstile>\<^sub>C k \<Longrightarrow>
  A \<turnstile>\<^sub>C (\<lambda>s. pieceCellsW (Run (classify t (a s) (c s) (b s) (n s)) (k s)))"
 unfolding classify_def Let_def pieceCellsW.simps delimiter.sel by wire

text \<open>Consume a plain text run and update the visible scanner. The wire method applies
  this rule to matching goals.\<close>
lemma D_plainStep [wired]:
 "D A s \<Longrightarrow> A \<turnstile>\<^sub>C c \<Longrightarrow> A \<turnstile>\<^sub>C cs \<Longrightarrow> D A (\<lambda>x. plainStep (s x) (c x) (cs x))"
 unfolding plainStep_def Let_def by wire

text \<open>Handle spaces and possible breaks with a bounded scanner update. The wire method
  applies this rule to matching goals.\<close>
lemma D_spaceStep [wired]:
 "D A s \<Longrightarrow> A \<turnstile>\<^sub>C xs \<Longrightarrow> D A (\<lambda>x. spaceStep (s x) (xs x))"
 unfolding spaceStep_def Let_def by wire

text \<open>Classify a marker run and push its compact representation. The wire method applies
  this rule to matching goals.\<close>
lemma D_markerStep [wired]:
 "D A s \<Longrightarrow> A \<turnstile>\<^sub>C c \<Longrightarrow> A \<turnstile>\<^sub>C xs \<Longrightarrow> D A (\<lambda>x. markerStep t (s x) (c x) (xs x))"
 unfolding markerStep_def Let_def by wire

text \<open>Add one opening record to a computed list of saved bracket states. The wire method
  applies this rule to matching goals.\<close>
lemma C_bracket_consW [wired]:
 "A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C k \<Longrightarrow> A \<turnstile>\<^sub>C img \<Longrightarrow> A \<turnstile>\<^sub>C e \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. map bracketState (bs s)) \<Longrightarrow>
  A \<turnstile>\<^sub>C (\<lambda>s. map bracketState (Bracket (xs s) (k s) (img s) (e s) # bs s))"
 unfolding list.map bracketState.simps by wire

text \<open>Save the current suffix, height and epoch when opening a bracket. The wire method
  applies this rule to matching goals.\<close>
lemma D_openBracket [wired]:
 "D A s \<Longrightarrow> A \<turnstile>\<^sub>C img \<Longrightarrow> A \<turnstile>\<^sub>C xs \<Longrightarrow> D A (\<lambda>x. openBracket (s x) (img x) (xs x))"
 unfolding openBracket_def Let_def by wire

section \<open>The backtick search\<close>

text \<open>Each iteration removes one scalar and puts one scalar onto a
reversed accumulator. The tick counter gains at most one unary unit.
Replacing line feed by space also has a fixed maximum cost.\<close>

text \<open>Keep the data needed while searching for a closing backtick run.\<close>
type_synonym tickStateW = "glyphs \<times> nat \<times> nat \<times> glyphs"

text \<open>Inspect the next run and either finish the search or advance its state.\<close>
definition tickStepW :: "tickStateW \<Rightarrow> glyphs reading + tickStateW" where
 "tickStepW u =
    (let xs=fst u; w=fst (snd u); k=fst (snd (snd u)); acc=snd (snd (snd u)) in
       case xs of
         [] \<Rightarrow> Inl (if k=w then Some (rev (drop k acc),[]) else None)
       | c#cs \<Rightarrow> (if c=tick then Inr (cs,w,Suc k,c#acc)
                  else if k=w then Inl (Some (rev (drop k acc),c#cs))
                  else Inr (cs,w,0,(if c=lf then sp else c)#acc)))"

text \<open>Realize a code span search by iterating the backtick transition.\<close>
definition ticksW :: "tickStateW \<Rightarrow> glyphs reading" where
 "ticksW u = seekTicks (fst u) (fst (snd u)) (fst (snd (snd u))) (snd (snd (snd u)))"

text \<open>Keep the answer of the backtick search unchanged when advancing its state. Used in
  C_ticksW.\<close>
lemma tickStepW_result:
 "(case tickStepW u of Inl y \<Rightarrow> y | Inr z \<Rightarrow> ticksW z) = ticksW u"
 unfolding tickStepW_def Let_def ticksW_def
 by (cases "fst u") (simp_all split: if_splits)

text \<open>Establish strict progress of the backtick loop. Used in C_ticksW.\<close>
lemma tickStepW_less:
 "tickStepW u = Inr z \<Longrightarrow> length (fst z) < length (fst u)"
 by (auto simp: tickStepW_def Let_def split: if_splits list.splits)

text \<open>Bound the code of a backtick continuation by the available search allowance. Used
  in C_ticksW.\<close>
lemma tickStepW_size:
 assumes h: "tickStepW u = Inr z"
 shows "\<parallel>wire z\<parallel> \<le> \<parallel>wire u\<parallel> + (2 + \<parallel>wire sp\<parallel>)"
proof -
 obtain xs w k acc where u: "u=(xs,w,k,acc)" by (cases u) auto
 obtain c cs where xs: "xs = c#cs" using h by (cases xs) (auto simp: u tickStepW_def)
 show ?thesis using h
   by (auto simp: u xs tickStepW_def Let_def split: if_splits; arith)
qed

text \<open>Iterate the explicit backtick search within its size allowance. Used in
  C_seekTicks.\<close>
lemma C_ticksW: "wire \<turnstile>\<^sub>C ticksW"
 by (rule C_tail_list[OF _ tickStepW_result tickStepW_less tickStepW_size])
    (unfold tickStepW_def Let_def, wire)

text \<open>Transfer the search implementation to the grammar operation for matching ticks. The
  wire method applies this rule to matching goals.\<close>
lemma C_seekTicks [wired]:
 assumes "A \<turnstile>\<^sub>C xs" "A \<turnstile>\<^sub>C w" "A \<turnstile>\<^sub>C k" "A \<turnstile>\<^sub>C acc"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. seekTicks (xs s) (w s) (k s) (acc s))"
 using C_comp[OF C_pair[OF assms(1) C_pair[OF assms(2) C_pair[OF assms(3,4)]]] C_ticksW]
 by (simp only: ticksW_def fst_conv snd_conv)

text \<open>Remove one space at each end of a padded code span only if the body contains a
  nonspace character. The wire method applies this rule to matching goals.\<close>
lemma C_padCode [wired]: "A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. padCode (xs s))"
proof -
 have trim: "butlast ys = rev (tl (rev ys))" for ys :: glyphs by (induction ys rule: rev_induct) simp_all
 show "A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. padCode (xs s))" unfolding padCode_def trim by wire
qed

text \<open>Compile the choice between a successful code span and literal backticks. The wire
  method applies this rule to matching goals.\<close>
lemma D_codeStep [wired]:
 "D A s \<Longrightarrow> A \<turnstile>\<^sub>C xs \<Longrightarrow> D A (\<lambda>x. codeStep (s x) (xs x))"
 unfolding codeStep_def Let_def by wire

section \<open>Autolinks and inline HTML\<close>

text \<open>Construct the stored span for a recognized autolink. The wire method applies this
  rule to matching goals.\<close>
lemma C_autoLink_spanW [wired]:
 "A \<turnstile>\<^sub>C url \<Longrightarrow> A \<turnstile>\<^sub>C body \<Longrightarrow>
  A \<turnstile>\<^sub>C (\<lambda>s. enc_span (Link False (Direct (url s,[])) [Plain (body s)]))"
 unfolding enc_span.simps list.map node_sequence.simps address_cells.simps by wire

text \<open>Implement dispatch among an autolink, HTML and a literal angle bracket. The wire
  method applies this rule to matching goals.\<close>
theorem D_angleStep [wired]:
 "D A s \<Longrightarrow> A \<turnstile>\<^sub>C cs \<Longrightarrow> D A (\<lambda>x. angleStep (s x) (cs x))"
 unfolding angleStep_def by wire

section \<open>Link destinations and reference lookup\<close>

text \<open>Use a flag to distinguish a direct target from an indirect key in a shared tuple.\<close>
fun addressW :: "address \<Rightarrow> bool \<times> glyphs \<times> glyphs" where
 "addressW (Direct (u,v)) = (True,u,v)"
| "addressW (Indirect k) = (False,k,[])"

text \<open>Begin the structural encoding of address so bounded programs can pass values of
  this type through the common tree interface.\<close>
instantiation address :: coded
begin

text \<open>Represent addresses by that tuple for bounded link processing.\<close>
definition wire_address_def: "wire (d::address) = wire (addressW d)"

text \<open>Register the encoding of address for type inference when wire is applied to a value
  of this type.\<close>
instance ..
end

text \<open>Represent a direct address using the two fields of its target. The wire method
  applies this rule to matching goals.\<close>
lemma C_Direct [wired]: "A \<turnstile>\<^sub>C d \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. Direct (d s))"
proof -
 assume h: "A \<turnstile>\<^sub>C d"
 have p: "A \<turnstile>\<^sub>C (\<lambda>s. (True,d s))" using h by wire
 show ?thesis by (rule builds_change[OF p]) (metis addressW.simps(1) prod.exhaust wire_address_def)
qed

text \<open>Represent an indirect address using the normalized reference key. The wire method
  applies this rule to matching goals.\<close>
lemma C_Indirect [wired]: "A \<turnstile>\<^sub>C k \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. Indirect (k s))"
 unfolding wire_address_def addressW.simps by wire

text \<open>Recognize a reference by parsing its label and checking the available keys. The
  wire method applies this rule to matching goals.\<close>
lemma C_reference [wired]:
 "A \<turnstile>\<^sub>C ks \<Longrightarrow> A \<turnstile>\<^sub>C raw \<Longrightarrow> A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. reference t (ks s) (raw s) (xs s))"
 unfolding reference_def by wire

text \<open>Try the direct link target before falling back to a reference. The wire method
  applies this rule to matching goals.\<close>
lemma C_linkEnd [wired]:
 "A \<turnstile>\<^sub>C ks \<Longrightarrow> A \<turnstile>\<^sub>C raw \<Longrightarrow> A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. linkEnd t (ks s) (raw s) (xs s))"
 unfolding linkEnd_def by wire

text \<open>Serialize the selected link address into span cells. The wire method applies this
  rule to matching goals.\<close>
lemma C_address_cells [wired]:
 assumes "A \<turnstile>\<^sub>C b" "A \<turnstile>\<^sub>C d"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. address_cells (b s) (d s))"
proof -
 have code: "A \<turnstile>\<^sub>C (\<lambda>s. addressW (d s))" using assms(2) unfolding wire_address_def .
 let ?addr = "\<lambda>s. case addressW (d s) of (dir,u,v) \<Rightarrow>
    text_cells u @ (if dir then text_cells v @ [if b s then EndDirect True else EndDirect False]
        else [if b s then EndIndirect True else EndIndirect False])"
 have p: "A \<turnstile>\<^sub>C ?addr" using assms(1) code by wire
 show ?thesis
 proof (rule builds_change[OF p])
  fix s
  show "True \<Longrightarrow> wire (?addr s) = wire (address_cells (b s) (d s))"
   by (cases "b s"; cases "d s") (auto simp: split_beta split: prod.splits)
 qed
qed

section \<open>Delimiting whole pieces in a postfix word\<close>

text \<open>A node ends with AddPiece and a run ends with EndWidth.
Neither constructor occurs in nested inline content. Thus reversing the
word after its initial BeginStack exposes each piece by its first cell.\<close>

text \<open>Recognize cells that precede the next pending-piece boundary.\<close>
fun insidePieceW :: "span_cell \<Rightarrow> bool" where
 "insidePieceW AddPiece = False"
| "insidePieceW (EndWidth _ _ _) = False"
| "insidePieceW _ = True"

text \<open>Characterize the cells that can appear in a serialized span. Used in
  C_insidePieceW.\<close>
lemma span_membershipW:
 assumes "finite (S::span_cell set)"
 shows "wire \<turnstile>\<^sub>C (\<lambda>c. c\<in>S)"
 using assms
proof (induction S rule: finite_induct)
 case empty
 show ?case by (simp add: builds_nil)
next
 case (insert a S)
 have eq: "wire \<turnstile>\<^sub>C (\<lambda>c. c=a)"
   apply (rule builds_equal[OF builds_id, where a="wire a"])
   subgoal by (rule builds_replace[OF builds_const[where a="wire True"]])
      (simp add: inj_eq[OF inj_wire_span])
   by (rule builds_replace[OF builds_const[where a="wire False"]]) (simp add: inj_eq[OF inj_wire_span])
 show ?case using C_or[OF eq insert.IH] by simp
qed

text \<open>Test for the interior of a piece when locating a stack cut. Used in C_popPiecesW.\<close>
lemma C_insidePieceW: "wire \<turnstile>\<^sub>C insidePieceW"
proof -
 let ?S = "insert AddPiece ((\<lambda>(b,c,d). EndWidth b c d) ` UNIV)"
 have fin: "finite ?S" by simp
 have eq: "insidePieceW c = (c\<notin>?S)" for c by (cases c) auto
 show ?thesis by (rule builds_replace[OF C_not[OF span_membershipW[OF fin]]]) (simp only: eq)
qed

text \<open>Specify the admissible structure of a serialized inline span.\<close>
definition spanGoodW where
 "spanGoodW A xs = ((\<forall>c\<in>set xs. insidePieceW c) \<and> set xs \<subseteq> span_alphabet A)"

text \<open>Reduce span validity to the conditions for individual cell constructors. The
  simplifier applies this rule automatically.\<close>
lemma spanGoodW_simps [simp]:
 "spanGoodW A []"
 "spanGoodW A (x#xs) = (insidePieceW x \<and> x \<in> span_alphabet A \<and> spanGoodW A xs)"
 "spanGoodW A (xs @ ys) = (spanGoodW A xs \<and> spanGoodW A ys)" by (auto simp: spanGoodW_def)

text \<open>Check the cell condition for encoded text. The simplifier applies this rule
  automatically.\<close>
lemma spanGoodW_text [simp]: "spanGoodW A (text_cells xs) = (set xs \<subseteq> A)" by (induction xs) auto

text \<open>Check the cell condition for a link target or key. The simplifier applies this rule
  automatically.\<close>
lemma spanGoodW_address [simp]:
 "spanGoodW A (address_cells b d) = (address_letters d \<subseteq> A)"
 by (cases d, rename_tac p, case_tac p) auto

text \<open>Propagate the cell condition across a sequence of adjacent nodes. Used in
  spanGoodW_span.\<close>
lemma spanGoodW_nodes:
 assumes "\<And>x. x\<in>set xs \<Longrightarrow> spanGoodW A (enc_span x) = (span_letters x \<subseteq> A)"
 shows "spanGoodW A (node_sequence (map enc_span xs)) = (nodes_letters xs \<subseteq> A)"
 using assms by (induction xs) auto

text \<open>Check the complete code of one inline span. Used in inside_spanW.\<close>
lemma spanGoodW_span:
 "spanGoodW A (enc_span v) = (span_letters v \<subseteq> A)"
proof (induction v)
 case (Emphasis b xs)
 show ?case by (simp add: spanGoodW_nodes[OF Emphasis.IH])
next
 case (Link b d xs)
 show ?case by (auto simp: spanGoodW_nodes[OF Link.IH])
qed simp_all

text \<open>Exclude a piece boundary from the interior of an encoded span. Used in
  span_alphabet_invW.\<close>
lemma inside_spanW: "\<forall>c\<in>set (enc_span v). insidePieceW c"
 using spanGoodW_span[where A=UNIV and v=v] unfolding spanGoodW_def by simp

text \<open>Recover the character restrictions implied by membership in the span alphabet. Used
  in resolve_lettersW.\<close>
lemma span_alphabet_invW:
 "set (enc_span v) \<subseteq> span_alphabet A \<Longrightarrow> span_letters v \<subseteq> A"
 using spanGoodW_span[of A v] inside_spanW[of v] unfolding spanGoodW_def by blast

text \<open>Lay out piece codes in the order used when popping a link body.\<close>
fun stackBodyW where
 "stackBodyW [] = []"
| "stackBodyW (p#ps) = rev (pieceCellsW p) @ stackBodyW ps"

text \<open>Separate the stack framing from the encoded piece bodies. Used in C_enc_dropW.\<close>
lemma enc_stack_bodyW: "enc_stack ps = BeginStack # rev (stackBodyW ps)"
 by (induction ps) (simp_all add: stack_consW del: enc_stack.simps(2))

text \<open>Locate the boundary between two successive piece bodies. Used in strip_inputW.\<close>
lemma stackBodyW_boundary:
 "dropWhile insidePieceW (stackBodyW ps) = stackBodyW ps"
 by (cases ps, simp, rename_tac p rs, case_tac p) simp_all

text \<open>Remove framing from a stored input while keeping its payload. Used in strip_pieceW.\<close>
lemma strip_inputW:
 assumes "\<forall>c\<in>set xs. insidePieceW c"
 shows "dropWhile insidePieceW (rev xs @ stackBodyW ps) = stackBodyW ps"
proof -
 have gen: "dropWhile insidePieceW (ys @ stackBodyW ps) = stackBodyW ps"
    if "\<forall>c\<in>set ys. insidePieceW c" for ys
    using that by (induction ys) (auto simp: stackBodyW_boundary)
 show ?thesis by (rule gen) (use assms in simp)
qed

text \<open>Strip exactly the cells of a single piece. Used in popPiecesW_correct.\<close>
lemma strip_pieceW:
 "dropWhile insidePieceW (tl (stackBodyW (p#ps))) = stackBodyW ps"
proof (cases p)
 case (Node v)
 show ?thesis by (simp add: Node strip_inputW[OF inside_spanW])
next
 case (Run d k)
 have h: "\<forall>c\<in>set (BeginWidth # replicate k IncWidth). insidePieceW c" by auto
 show ?thesis using strip_inputW[OF h, where ps=ps] by (simp add: Run)
qed

section \<open>Cutting an encoded stack at a computed piece count\<close>

text \<open>Remove complete pieces up to a saved stack height.\<close>
primrec popPiecesW where
 "popPiecesW 0 w = w"
| "popPiecesW (Suc n) w = popPiecesW n (dropWhile insidePieceW (tl w))"

text \<open>Identify the remaining stack after popping the specified number of pieces. Used in
  C_enc_dropW.\<close>
lemma popPiecesW_correct:
 "popPiecesW n (stackBodyW ps) = stackBodyW (drop n ps)"
proof (induction n arbitrary: ps)
 case 0 then show ?case by simp
next
 case (Suc n)
 show ?case
 proof (cases ps)
  case Nil
  show ?thesis using Suc.IH[of "[]"] by (simp add: Nil)
 next
  case (Cons p rs)
  show ?thesis unfolding Cons popPiecesW.simps strip_pieceW Suc.IH by simp
 qed
qed

text \<open>Charge each iteration of the piece removal loop to the consumed cells. Used in
  C_popPiecesW.\<close>
lemma popPieceW_cost:
 "\<parallel>wire (dropWhile insidePieceW (tl w))\<parallel> \<le> \<parallel>wire w\<parallel>"
proof -
 have le: "\<parallel>wire (dropWhile insidePieceW xs)\<parallel> \<le> \<parallel>wire xs\<parallel>" for xs
   by (induction xs) (auto split: if_splits)
 show ?thesis using le[of "tl w"] by (cases w) simp_all
qed

text \<open>Remove the requested number of complete pieces from encoded storage. The wire
  method applies this rule to matching goals.\<close>
lemma C_popPiecesW [wired]:
 assumes "A \<turnstile>\<^sub>C n" "A \<turnstile>\<^sub>C w"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. popPiecesW (n s) (w s))"
proof -
 let ?step = "\<lambda>u::nat \<times> span_cell list.
    if fst u=0 then Inl (snd u) else Inr (fst u-1, dropWhile insidePieceW (tl (snd u)))"
 have body: "wire \<turnstile>\<^sub>C ?step" by (wire C_insidePieceW)
 have exec: "wire \<turnstile>\<^sub>C (\<lambda>u. popPiecesW (fst u) (snd u))"
 proof (rule C_tail_decreasing[OF body])
  fix u :: "nat \<times> span_cell list"
  show "(case ?step u of Inl y \<Rightarrow> y | Inr v \<Rightarrow> popPiecesW (fst v) (snd v)) =
      popPiecesW (fst u) (snd u)" by (cases "fst u") simp_all
 next
  fix u z :: "nat \<times> span_cell list"
  obtain m xs where u: "u=(m,xs)" by (cases u)
  show "?step u=Inr z \<Longrightarrow> \<parallel>wire z\<parallel> < \<parallel>wire u\<parallel>"
   using popPieceW_cost[of xs] by (cases m) (auto simp: u)
 qed
 show ?thesis using C_comp[OF C_pair[OF assms] exec] by simp
qed

text \<open>Obtain the encoding of a stack suffix after dropping pieces. The wire method
  applies this rule to matching goals.\<close>
lemma C_enc_dropW [wired]:
 assumes n: "A \<turnstile>\<^sub>C n" and stack: "A \<turnstile>\<^sub>C (\<lambda>s. enc_stack (ps s))"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. enc_stack (drop (n s) (ps s)))"
proof -
 have body: "A \<turnstile>\<^sub>C (\<lambda>s. stackBodyW (ps s))"
    using C_rev[OF C_tl[OF stack]] by (simp add: enc_stack_bodyW)
 have rest: "A \<turnstile>\<^sub>C (\<lambda>s. BeginStack # rev (popPiecesW (n s) (stackBodyW (ps s))))" by (wire body n)
 show ?thesis using rest by (simp only: popPiecesW_correct enc_stack_bodyW)
qed

text \<open>Relate a cut in the serialized stack to the corresponding split of pending pieces.
  Used in enc_takeW.\<close>
lemma stack_cutW:
 "stackBodyW ps = stackBodyW (take n ps) @ stackBodyW (drop n ps)"
proof (induction n arbitrary: ps)
 case 0 show ?case by simp
next
 case (Suc n)
 show ?case
 proof (cases ps)
  case Nil show ?thesis by (simp add: Nil)
 next
  case (Cons p rs)
  show ?thesis by (simp add: Cons, subst Suc.IH[of rs], simp)
 qed
qed

text \<open>Recover the code for a prefix of pieces using the position of the cut. Used in
  C_enc_takeW.\<close>
lemma enc_takeW:
 "enc_stack (take n ps) = BeginStack # drop (length (enc_stack (drop n ps))) (enc_stack ps)"
proof -
 have h: "rev (stackBodyW ps) = rev (stackBodyW (drop n ps)) @ rev (stackBodyW (take n ps))"
    by (subst stack_cutW[of ps n]) simp
 show ?thesis unfolding enc_stack_bodyW by (subst h) simp
qed

text \<open>Select the code of an initial segment of pending pieces. The wire method applies
  this rule to matching goals.\<close>
lemma C_enc_takeW [wired]:
 "A \<turnstile>\<^sub>C n \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. enc_stack (ps s)) \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. enc_stack (take (n s) (ps s)))"
 unfolding enc_takeW by wire

section \<open>Changing the alphabet around emphasis resolution\<close>

text \<open>Check the alphabet needed for resolving the selected pieces. Used in
  builds_resolvedW.\<close>
lemma resolve_lettersW:
 "resolveDomainL t ps \<Longrightarrow> stack_letters ps \<subseteq> ref_chars t"
proof (induction ps)
 case Nil then show ?case by simp
next
 case (Cons p ps)
 have tail: "resolveDomainL t ps" using Cons.prems by (auto simp: resolveDomainL_def)
 have head: "piece_letters p \<subseteq> ref_chars t"
 proof (cases p)
  case (Node v)
  have "set (enc_span v) \<subseteq> span_alphabet (ref_chars t)"
    using Cons.prems by (auto simp: resolveDomainL_def Node)
  then show ?thesis by (simp add: Node span_alphabet_invW)
 next
  case (Run d k)
  have mark: "mark d = 42 \<or> mark d = 95" using Cons.prems by (auto simp: resolveDomainL_def Run)
  show ?thesis using mark by (auto simp: Run ref_chars_def)
 qed
 show ?case using head Cons.IH[OF tail] by simp
qed

text \<open>Adapt delimiter resolution to the structural codes for pending pieces and finished
  nodes. Used in builds_frontTickL.\<close>
theorem builds_resolvedW:
 "(resolveDomainL t) \<turnstile>\<^sub>L (\<lambda>ps. wire (enc_stack ps)) \<longmapsto> (\<lambda>ps. wire (enc_nodes (resolveRuns ps)))"
proof -
 let ?S = "span_alphabet (ref_chars t)"
 let ?A = "\<lambda>ps. wire (enc_stack ps)"
 have fin: "finite ?S" by (rule finite_span_alphabet[OF finite_ref_chars])
 have a: "(\<lambda>c. c\<in>?S) \<turnstile>\<^sub>L wire \<longmapsto> (symbolL ?S)"
   by (rule builds_finite[OF fin inj_on_subset[OF inj_wire_span]]) simp
 have b: "(\<lambda>c. c\<in>?S) \<turnstile>\<^sub>L (symbolL ?S) \<longmapsto> wire" by (rule builds_finite[OF fin inj_symbolL[OF fin]])
 have read: "(resolveDomainL t) \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>ps. spansL t (enc_stack ps))"
   unfolding wire_list_def by (rule builds_listL[OF builds_id a]) (auto simp: resolveDomainL_def)
 have resolved: "(resolveDomainL t) \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>ps. spansL t (enc_nodes (resolveRuns ps)))"
   by (rule builds_seq[where f="\<lambda>ps. ps", OF read builds_resolveRuns]) simp
 have ok: "set (enc_nodes (resolveRuns ps)) \<subseteq> ?S" if "resolveDomainL t ps" for ps
   by (rule enc_nodes_alphabet[OF reduce_letters[OF resolve_lettersW[OF that]]])
 show ?thesis
   apply (subst wire_list_def[of "enc_nodes _"])
   by (rule builds_listL[OF resolved b]) (use ok in blast)
qed

section \<open>Computing the active bracket body and replacing a stack segment\<close>

text \<open>Recover the checkpoint height of the active opener.\<close>
definition openHeightW where
 "openHeightW s = fst (snd (hd (map bracketState (brackets s))))"

text \<open>Select only the pieces inside the bracket pair.\<close>
definition activePiecesW where
 "activePiecesW s = take (heightI s - openHeightW s - 1) (pieces s)"

text \<open>Resolve emphasis within the active link description.\<close>
abbreviation bodyW where "bodyW s \<equiv> resolveRuns (activePiecesW s)"

text \<open>Read the saved height of the active bracket opener. The wire method applies this
  rule to matching goals.\<close>
lemma D_heightW [wired]: "D A s \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>x. openHeightW (s x))"
 unfolding openHeightW_def by wire

text \<open>Isolate the encoded pieces belonging to the active bracket body. Used in
  builds_frontTickL.\<close>
lemma D_activeW [wired]: "D A s \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>x. enc_stack (activePiecesW (s x)))"
 unfolding activePiecesW_def by wire

text \<open>Assemble the encoded link or image from its target and resolved children. The wire
  method applies this rule to matching goals.\<close>
lemma C_enc_linkW [wired]:
 "A \<turnstile>\<^sub>C b \<Longrightarrow> A \<turnstile>\<^sub>C d \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. enc_nodes (body s)) \<Longrightarrow>
    A \<turnstile>\<^sub>C (\<lambda>s. enc_span (Link (b s) (d s) (body s)))"
 by (simp only: enc_span.simps enc_nodes_def[symmetric]) wire

text \<open>Express closing a bracket using operations on the visible fields.\<close>
definition closeW where
 "closeW t ks s xs =
    (let bs = map bracketState (brackets s); ps = pieces s; h = heightI s; e = epoch s;
         b = hd bs; raw = fst b; k = openHeightW s; img = fst (snd (snd b));
         stamp = snd (snd (snd b)); older = tl (brackets s)
     in if bs=[] then emitI s (Plain [93]) 93 xs
        else case (if img \<or> stamp=e then linkEnd t ks raw xs else None) of
          None \<Rightarrow> Scan xs 93 (Node (Plain [93])#ps) (Suc h) older e
        | Some ((dest,c),ys) \<Rightarrow>
            Scan ys c (Node (Link img dest (bodyW s)) # drop (h-k) ps)
               (Suc k) older (if img then e else Suc e))"

text \<open>Show that operating on the visible link body agrees with the ordinary
  closing-bracket rule. Used in D_closeBracket.\<close>
lemma closeW_correct: "closeW t ks s xs = closeBracket t ks s xs"
 unfolding closeW_def closeBracket_def activePiecesW_def openHeightW_def Let_def
 by (cases "brackets s") (simp, case_tac a, auto split: option.splits prod.splits if_splits)

text \<open>Project the older bracket records after removing the active opener. The wire method
  applies this rule to matching goals.\<close>
lemma C_olderW [wired]:
 "D A s \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>x. map bracketState (tl (brackets (s x))))" by (simp only: map_tl) wire

text \<open>Compile bracket closure under the supplied implementation of the link body. The
  wire method applies this rule to matching goals.\<close>
lemma D_closeBracket [wired]:
 "A \<turnstile>\<^sub>C ks \<Longrightarrow> D A s \<Longrightarrow> A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>x. enc_nodes (bodyW (s x))) \<Longrightarrow>
    D A (\<lambda>x. closeBracket t (ks x) (s x) (xs x))"
 unfolding closeW_correct[symmetric] closeW_def by wire

text \<open>Combine the scanner branches into a bounded inline dispatch. The wire method
  applies this rule to matching goals.\<close>
lemma D_nextInline [wired]:
 "A \<turnstile>\<^sub>C ks \<Longrightarrow> D A s \<Longrightarrow> A \<turnstile>\<^sub>C c \<Longrightarrow> A \<turnstile>\<^sub>C cs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>x. enc_nodes (bodyW (s x))) \<Longrightarrow>
    D A (\<lambda>x. nextInline t (ks x) (s x) (c x) (cs x))"
 unfolding nextInline_def by wire

text \<open>Lift inline dispatch to the case where input can also be exhausted. Used in
  builds_frontTickL.\<close>
lemma D_advanceI [wired]:
 assumes "A \<turnstile>\<^sub>C ks" "D A s" "A \<turnstile>\<^sub>C (\<lambda>x. enc_nodes (bodyW (s x)))"
 shows "D A (\<lambda>x. advanceI t (ks x) (s x))"
proof -
 have h: "advanceI t k u = (if suffixI u = [] then u
   else nextInline t k u (hd (suffixI u)) (tl (suffixI u)))" for k u
   by (cases "suffixI u") (simp_all add: advanceI_def)
 show ?thesis unfolding h using assms by wire
qed

section \<open>Reading the absolute fields of the three visible records\<close>

text \<open>Each record encodes three differences followed by the image flag.
Counting a given token through the end of a record recovers the cumulative
difference from the cursor origin. The last flag belongs to that record.\<close>

text \<open>Collect selected contributions from a scanner word.\<close>
abbreviation selectW where
 "selectW f \<equiv> mealyL (\<lambda>(_::unit) c. ((),f c)) (\<lambda>_. []) ()"

text \<open>Emit a single counting unit on a match with the requested bracket symbol.\<close>
abbreviation unitsW :: "bracket_cell \<Rightarrow> scanner_cell \<Rightarrow> unit list" where
 "unitsW b c \<equiv> if c = Inr (Inl b) then [()] else []"

text \<open>Count occurrences of a chosen counter symbol in a scanner record.\<close>
definition countW :: "bracket_cell \<Rightarrow> scanner_cell list \<Rightarrow> nat" where
 "countW b z = length (selectW (unitsW b) z)"

text \<open>Extract the indicator distinguishing an image from a link opener.\<close>
fun imageFlagW :: "scanner_cell \<Rightarrow> bool list" where
 "imageFlagW (Inr (Inl (BracketFlag b))) = [b]"
| "imageFlagW _ = []"

text \<open>Recover the preceding character from the scanner prefix.\<close>
fun priorW :: "scanner_cell \<Rightarrow> nat list" where
 "priorW (Inl n) = [n]"
| "priorW _ = []"

text \<open>Project the bracket flags needed to reconstruct saved records.\<close>
abbreviation flagsW where "flagsW \<equiv> selectW imageFlagW"

text \<open>Update the selected counter according to one scanner cell. Used in countW_run.\<close>
lemma countW_step:
 "countW c (d#zs) = (if d = Inr (Inl c) then 1 else 0) + countW c zs"
 by (simp add: countW_def split: if_splits)

text \<open>Count a whole unary run of bracket symbols. Used in record_countersW.\<close>
lemma countW_run:
 "countW c (bracketLettersL (replicate n d) @ zs) = (if c = d then n else 0) + countW c zs"
 by (induction n) (simp_all add: countW_step split: if_splits)

text \<open>Show that unary counter symbols do not contribute image flags when reading a
  bracket chain. Used in record_countersW.\<close>
lemma flagsW_run:
 "flagsW (bracketLettersL (replicate n AdvanceRaw) @ zs) = flagsW zs"
 "flagsW (bracketLettersL (replicate n LowerHeight) @ zs) = flagsW zs"
 "flagsW (bracketLettersL (replicate n LowerEpoch) @ zs) = flagsW zs" by (induction n) simp_all

text \<open>Exclude span payloads from the bracket counter calculations. The simplifier applies
  this rule automatically.\<close>
lemma ignore_spansW [simp]:
 "countW c (spanLettersL vs) = 0"
 "flagsW (spanLettersL vs) = []" by (induction vs) (simp_all add: countW_step countW_def)

text \<open>Concatenate relative bracket records and span cells to describe the scanner suffix
  after the preceding character.\<close>
abbreviation recordWordW where
 "recordWordW r h e bs vs \<equiv> bracketLettersL (store_chain r h e bs) @ spanLettersL vs"

text \<open>Recover source distance, saved height and epoch from one record. Used in
  flagsW_length.\<close>
lemma record_countersW:
 "countW AdvanceRaw (recordWordW r h e (Bracket ys k img j # bs) vs) =
    length ys - r + countW AdvanceRaw (recordWordW (length ys) k j bs vs)"
 "countW LowerHeight (recordWordW r h e (Bracket ys k img j # bs) vs) =
    h - k + countW LowerHeight (recordWordW (length ys) k j bs vs)"
 "countW LowerEpoch (recordWordW r h e (Bracket ys k img j # bs) vs) =
    e - j + countW LowerEpoch (recordWordW (length ys) k j bs vs)"
 "flagsW (recordWordW r h e (Bracket ys k img j # bs) vs) =
    img # flagsW (recordWordW (length ys) k j bs vs)"
 by (simp_all only: store_chain.simps map_append append_assoc list.map append_Cons flagsW_run countW_run countW_step, simp_all)

text \<open>Relate the number of retained flags to the number of represented openings. Used in
  read_recordW.\<close>
lemma flagsW_length:
 "length (flagsW (recordWordW r h e bs vs)) = length bs" by (induction bs arbitrary: r h e)
    (simp, rename_tac b bs r h e, case_tac b, simp only: record_countersW length_Cons)

text \<open>Recover one bracket from its relative source position, height and epoch, using the
  stored image flag.\<close>
definition recordW :: "glyphs \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> scanner_cell list \<Rightarrow> bracketStateW" where
 "recordW x r h e z = (drop (length x - (r + countW AdvanceRaw z)) x,
    h - countW LowerHeight z, hd (rev (flagsW z)), e - countW LowerEpoch z)"

text \<open>Recover the last bracket of a nonempty chain from the sums of the relative counters
  and its image flag. Used in visible_correctW.\<close>
lemma read_recordW:
 assumes "bracket_chain x r h e bs" "bs \<noteq> []"
 shows "recordW x r h e (recordWordW r h e bs vs) = bracketState (last bs)"
 using assms
proof (induction bs arbitrary: r h e)
 case Nil then show ?case by simp
next
 case (Cons b bs)
 obtain ys k img j where b: "b = Bracket ys k img j" by (cases b) simp
 have hh: "r \<le> length ys" "k \<le> h" "j \<le> e" "drop (length x - length ys) x = ys"
     "bracket_chain x (length ys) k j bs" using Cons.prems(1) by (simp_all add: b)
 have raw: "r + (length ys - r + n) = length ys + n" for n using hh(1) by arith
 have low: "h - (h-k+n) = k-n" "e - (e-j+n) = j-n" for n using hh(2,3) by arith+
 show ?case
 proof (cases "bs = []")
   case True
   show ?thesis
     unfolding b recordW_def record_countersW raw low
     by (simp add: True hh(4))
 next
   case False
   let ?w = "recordWordW (length ys) k j bs vs"
   have ne: "rev (flagsW ?w) \<noteq> []" using flagsW_length[of "length ys" k j bs vs] False by auto
   have f: "hd (rev (flagsW ?w) @ [img]) = hd (rev (flagsW ?w))"
     using ne by (cases "rev (flagsW ?w)") simp_all
   show ?thesis unfolding b recordW_def record_countersW raw low
     using Cons.IH[OF hh(5) False, unfolded recordW_def] by (simp only: rev.simps f last.simps False if_False)
 qed
qed

text \<open>Restrict a valid chain of opening records to an initial segment. Used in
  front_dataW.\<close>
lemma prefix_chainW:
 "bracket_chain x r h e bs \<Longrightarrow> bracket_chain x r h e (take n bs)"
proof (induction bs arbitrary: r h e n)
 case Nil then show ?case by simp
next
 case (Cons b bs)
 then show ?case by (cases b; cases n) auto
qed

text \<open>Recover the active counter data from a source-relative scanner view. Used in
  decodeFrontW_correct.\<close>
lemma front_dataW:
 assumes p: "frontDomainL t (d,x,s)"
 shows "set d \<subseteq> ref_alphabet t" "set x \<subseteq> ref_chars t" "set (enc_scanner x s) \<subseteq> scanner_cells t"
       "bracket_chain x 0 (length x) (length x) (bracket_view s)" "length (brackets s) \<le> 2"
proof -
 let ?ks = "map fst (unpack_refs d)"
 obtain i where i: "i < length x" and s: "s = truncateL (scanned t ?ks x i)"
     and d: "set d \<subseteq> ref_alphabet t" and x: "valid_ref_word t x" using p by (elim front_originW)
 let ?u = "scanned t ?ks x i"
 show "set d \<subseteq> ref_alphabet t" "set x \<subseteq> ref_chars t" using d x by simp_all
 show "length (brackets s) \<le> 2" by (simp add: s truncateL_def)
 show "set (enc_scanner x s) \<subseteq> scanner_cells t"
   by (rule scanner_fieldsW[where u="?u", OF enc_scanner_alphabet[OF x]])
      (simp_all add: s truncateL_def)
 have start: "bracket_inv x 0 (Scan x lf [] 0 [] 0)" by (simp add: bracket_inv_def)
 have inv: "bracket_inv x i ?u"
   using scanner_chain_all[OF nextInline_suffix start, where n=i and t=t and ks="?ks"] by simp
 have suf: "\<exists>pre. x = pre @ suffixI ?u" using inv unfolding bracket_inv_def by blast
 have full: "bracket_chain x 0 (length x) (length x) (bracket_view ?u)"
   using inv i suffix_component[OF suf] unfolding bracket_inv_def by (simp; arith)
 show "bracket_chain x 0 (length x) (length x) (bracket_view s)"
   using prefix_chainW[OF full, where n="Suc 2"] by (simp add: s truncateL_def)
qed

text \<open>Read the relative counters of a selected prefix to reconstruct one visible record.\<close>
abbreviation visibleW where
 "visibleW x q z \<equiv> recordW x 0 (length x) (length x) (viewL True q z)"

text \<open>Identify the cells retained by projecting the scanner word. Used in
  visible_correctW.\<close>
lemma view_scannerW:
 "viewL True q (enc_scanner x s) =
    Inl (prior s) # recordWordW 0 (length x) (length x)
       (take (numViewL q) (bracket_view s)) (enc_stack (pieces s))"
 unfolding enc_scanner_def bracket_code_def
 by (simp only: map_append map_map comp_def mealyL.simps viewStepL.simps fst_conv snd_conv
       if_True append_Cons append_Nil front_chainL)

text \<open>Reconstruct the visible record from the projected cells. Used in
  decodeFrontW_correct.\<close>
lemma visible_correctW:
 assumes c: "bracket_chain x 0 (length x) (length x) (bracket_view s)"
   and q: "q \<noteq> View0"
 shows "visibleW x q (enc_scanner x s) = bracketState (last (take (numViewL q) (bracket_view s)))"
proof -
 have ne: "take (numViewL q) (bracket_view s) \<noteq> []" using q by (cases q) simp_all
 have skip: "recordW x r h e (Inl a#z) = recordW x r h e z" for r h e a z
   by (simp add: recordW_def countW_step)
 show ?thesis unfolding view_scannerW skip by (rule read_recordW[OF prefix_chainW[OF c] ne])
qed

text \<open>Relate the extracted flags to the visible saved openings. Used in
  decodeFrontW_correct.\<close>
lemma scanner_flagsW:
 "length (flagsW (enc_scanner x s)) = Suc (length (brackets s))"
 unfolding enc_scanner_def bracket_code_def
 by (simp only: map_append map_map comp_def mealyL.simps imageFlagW.simps fst_conv snd_conv
       append_Nil flagsW_length length_Cons)

text \<open>Recover the visible scanner state from its source and stored cells.\<close>
definition decodeFrontW :: "glyphs \<Rightarrow> scanner_cell list \<Rightarrow> frontStateW" where
 "decodeFrontW x z =
    (let a = visibleW x View1 z
     in (fst a,hd (selectW priorW z),spanStreamL z,fst (snd a),
         take (length (flagsW z) - 1) [visibleW x View2 z, visibleW x View3 z],
         snd (snd (snd a))))"

text \<open>Justify inspecting only the first two saved records on input. Used in
  decodeFrontW_correct.\<close>
lemma two_visibleW:
 assumes "length bs \<le> 2"
 shows "take (length bs) [bracketState (last (take 2 (a#bs))),
           bracketState (last (take 3 (a#bs)))] = map bracketState bs"
 using assms
proof (cases bs)
 case Nil then show ?thesis by simp
next
 case (Cons b cs)
 then have "cs=[] \<or> (\<exists>c. cs=[c])" using assms by (cases cs) auto
 then show ?thesis by (auto simp: Cons numeral_2_eq_2)
qed

text \<open>Recover the visible semantic scanner from the encoded arguments. Used in
  builds_frontArgsW.\<close>
theorem decodeFrontW_correct:
 assumes h: "frontDomainL t (d,x,s)"
 shows "decodeFrontW x (enc_scanner x s) = frontState s"
proof -
 note inv = front_dataW[OF h]
 have get: "visibleW x q (enc_scanner x s) =
            bracketState (last (take (numViewL q) (bracket_view s)))" if "q \<noteq> View0" for q
   by (rule visible_correctW[OF inv(4) that])
 have prior: "hd (selectW priorW (enc_scanner x s)) = prior s" by (simp add: enc_scanner_def)
 have first: "visibleW x View1 (enc_scanner x s) = (suffixI s,heightI s,False,epoch s)"
   by (subst get) simp_all
 have view: "View2 \<noteq> View0" "View3 \<noteq> View0" "numViewL View2 = 2" "numViewL View3 = 3" by simp_all
 have rest: "take (length (brackets s))
    [visibleW x View2 (enc_scanner x s), visibleW x View3 (enc_scanner x s)] =
    map bracketState (brackets s)"
   unfolding get[OF view(1)] get[OF view(2)] view(3,4) by (rule two_visibleW[OF inv(5)])
 show ?thesis by (simp add: decodeFrontW_def Let_def frontState_def first prior
    spanStreamL_scanner scanner_flagsW rest)
qed

section \<open>Programs for the bracket projections\<close>

text \<open>Preserve membership in the scanner alphabet when selecting a view. Used in
  C_visibleW.\<close>
lemma view_subsetW: "set (viewL True q z) \<subseteq> set z"
proof (induction z arbitrary: q)
 case Nil then show ?case by simp
next
 case (Cons c z)
 have keep: "set (snd (viewStepL True q c)) \<subseteq> {c}"
 proof (cases c)
   case (Inl n) then show ?thesis by simp
 next
   case (Inr z) then show ?thesis by (cases z) (auto split: if_splits)
 qed
 show ?case using keep Cons.IH[of "fst (viewStepL True q c)"]
   by (simp only: mealyL.simps set_append list.set, blast)
qed

text \<open>Select contributions from the scanner word by a bounded list pass. Used in
  C_visibleW.\<close>
lemma C_selectW:
 assumes word: "(\<lambda>_. True) \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>u. scanCodeL t (z u))"
     and valid: "\<And>u. set (z u) \<subseteq> scanner_cells t"
 shows "A \<turnstile>\<^sub>C (\<lambda>u. selectW f (z u))"
 unfolding wire_list_def
 by (rule builds_seq[where f=z, OF word builds_mealy[OF scanner_cells_finite
        inj_symbolL[OF scanner_cells_finite]]]) (simp_all add: valid)

text \<open>Reconstruct a visible opening record from the relative counters. Used in
  C_decodeFrontW.\<close>
lemma C_visibleW:
 assumes word: "(\<lambda>_. True) \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>u. scanCodeL t (z u))"
     and valid: "\<And>u. set (z u) \<subseteq> scanner_cells t"
     and src: "A \<turnstile>\<^sub>C x"
 shows "A \<turnstile>\<^sub>C (\<lambda>u. visibleW (x u) q (z u))"
proof -
 let ?view = "\<lambda>u. viewL True q (z u)"
 have prefix: "(\<lambda>_. True) \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>u. scanCodeL t (?view u))"
   by (rule builds_seq[where f=z, OF word builds_mealy[OF scanner_cells_finite
        inj_symbolL[OF scanner_cells_finite] viewCountL_finite]]) (simp add: valid)
 have range: "set (?view u) \<subseteq> scanner_cells t" for u
   by (rule subset_trans[OF view_subsetW valid])
 have n: "A \<turnstile>\<^sub>C (\<lambda>u. countW c (?view u))" for c
   unfolding countW_def by (rule C_length[OF C_selectW[OF prefix range]])
 have img: "A \<turnstile>\<^sub>C (\<lambda>u. hd (rev (flagsW (?view u))))"
   by (rule C_hd[OF C_rev[OF C_selectW[OF prefix range]]])
 note size = C_length[OF src]
 show ?thesis unfolding recordW_def add_0_left
   by (rule C_pair[OF C_drop[OF C_minus[OF size n] src]
       C_pair[OF C_minus[OF size n] C_pair[OF img C_minus[OF size n]]]])
qed

text \<open>Decode all fields required to execute an inline step on the visible front. Used in
  builds_frontArgsW.\<close>
lemma C_decodeFrontW:
 assumes word: "(\<lambda>_. True) \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>u. scanCodeL t (z u))"
     and valid: "\<And>u. set (z u) \<subseteq> scanner_cells t"
     and src: "A \<turnstile>\<^sub>C x"
 shows "A \<turnstile>\<^sub>C (\<lambda>u. decodeFrontW (x u) (z u))"
proof -
 have fields: "A \<turnstile>\<^sub>C (\<lambda>u. visibleW (x u) q (z u))" for q
   by (rule C_visibleW[OF word valid src])
 have n: "A \<turnstile>\<^sub>C (\<lambda>u. length (flagsW (z u)) - 1)"
   by (rule C_minus[OF C_length[OF C_selectW[OF word valid]] C_const])
 have opened: "A \<turnstile>\<^sub>C (\<lambda>u. take (length (flagsW (z u)) - 1)
      [visibleW (x u) View2 (z u),visibleW (x u) View3 (z u)])"
   by (rule C_take[OF n C_cons[OF fields C_cons[OF fields C_const]]])
 have prev: "A \<turnstile>\<^sub>C (\<lambda>u. hd (selectW priorW (z u)))" by (rule C_hd[OF C_selectW[OF word valid]])
 have spans: "A \<turnstile>\<^sub>C (\<lambda>u. spanStreamL (z u))"
   unfolding wire_list_def
   by (rule builds_seq[where f=z, OF word builds_mealy[OF scanner_cells_finite
        inj_symbolL[OF scanner_cells_finite]]]) (simp_all add: valid)
 note first = fields[of View1]
 show ?thesis unfolding decodeFrontW_def Let_def
   by (rule C_pair[OF C_fst[OF first] C_pair[OF prev C_pair[OF spans
       C_pair[OF C_fst[OF C_snd[OF first]] C_pair[OF opened C_snd[OF C_snd[OF C_snd[OF first]]]]]]]])
qed

text \<open>Convert between structural symbol codes and the codes chosen for a finite alphabet.
  Used in builds_frontArgsW.\<close>
lemma C_symbol_listW:
 assumes finite: "finite S"
     and cells: "(\<lambda>_. True) \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>u. listL (symbolL S) (ys u))"
     and ok: "\<And>u. set (ys u) \<subseteq> S"
 shows "A \<turnstile>\<^sub>C ys"
 unfolding wire_list_def
 by (rule builds_listL[OF cells builds_finite[OF finite inj_symbolL[OF finite]]])
    (use ok in auto)

text \<open>Use a total coded operation on the restricted domain of a program construction.
  Used in builds_frontArgsW.\<close>
lemma builds_onW:
 fixes A B :: "'a \<Rightarrow> datumL"
 assumes run: "\<And>g::'a \<Rightarrow> 'a. (\<And>s. P (g s)) \<Longrightarrow>
   (\<lambda>_. True) \<turnstile>\<^sub>L (\<lambda>s. A (g s)) \<longmapsto> (\<lambda>s. B (g s))"
 shows "P \<turnstile>\<^sub>L A \<longmapsto> B"
proof (cases "\<exists>s. P s")
 case False
 show ?thesis by (rule buildsI[where p=IdL and c=1]) (use False in blast)
next
 case True
 then obtain a where a: "P a" by blast
 let ?g = "\<lambda>s. if P s then s else a"
 have p: "P (?g s)" for s using a by simp
 show ?thesis by (rule builds_cong[OF run[where g="?g", OF p], where f=id]) simp_all
qed

text \<open>Recover the source, reference fields and visible scanner from encoded front
  arguments. Used in builds_frontTickL.\<close>
theorem builds_frontArgsW:
 "(frontDomainL t) \<turnstile>\<^sub>L (frontArgsL t) \<longmapsto> (\<lambda>(d,x,s). wire (d,x,frontState s))"
proof (rule builds_onW)
 fix g :: "frontInputW \<Rightarrow> frontInputW"
 assume q: "\<And>s. frontDomainL t (g s)"
 let ?A = "\<lambda>u. frontArgsL t (g u)"
 let ?d = "\<lambda>u. fst (g u)"
 let ?x = "\<lambda>u. fst (snd (g u))"
 let ?s = "\<lambda>u. snd (snd (g u))"
 let ?z = "\<lambda>u. enc_scanner (?x u) (?s u)"
 have h: "frontDomainL t (?d u,?x u,?s u)" for u using q[of u] by simp
 note valid = front_dataW[OF h]
 have raw: "(\<lambda>_. True) \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>u. PairL (listL (symbolL (ref_alphabet t)) (?d u))
       (PairL (listL (symbolL (ref_chars t)) (?x u)) (scanCodeL t (?z u))))"
   by (rule scanner_resultL[OF builds_id])
      (simp add: frontArgsL_def scannerArgsL_def split: prod.splits)
 note dx = builds_right[OF raw]
 have refs: "?A \<turnstile>\<^sub>C ?d" by (rule C_symbol_listW[OF finite_ref_alphabet builds_left[OF raw] valid(1)])
 have src: "?A \<turnstile>\<^sub>C ?x" by (rule C_symbol_listW[OF finite_ref_chars builds_left[OF dx] valid(2)])
 note read = C_decodeFrontW[OF builds_right[OF dx] valid(3) src]
 show "(\<lambda>_. True) \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>u. case g u of (d,x,s) \<Rightarrow> wire (d,x,frontState s))"
   by (rule scanner_resultL[OF C_pair[OF refs C_pair[OF src read]]])
      (simp only: decodeFrontW_correct[OF h] case_prod_unfold)
qed

section \<open>Returning the local scanner result\<close>

text \<open>The cursor and the few opening brackets inspected by an inline
transition carry explicit suffixes. Re-encoding them needs only the length
of each suffix, the two counters and a Boolean image flag.\<close>

text \<open>Compute the size of the record sequence to emit after an update. Used in
  emit_chainW.\<close>
lemma emit_lengthW:
 assumes x: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. wire (x s))"
 shows "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. wire (length (x s)))"
 by (rule builds_seq[where B=wire and f=x and Q="\<lambda>_. True" and C="\<lambda>y. wire (length y)",
           OF x C_length[OF C_id]]) simp

text \<open>Recover the relative difference represented by the output counter. Used in
  emit_chainW.\<close>
lemma emit_diffW:
 fixes m n :: "'s \<Rightarrow> nat"
 assumes m: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. wire (m s))"
     and n: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. wire (n s))"
 shows "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. listL g (replicate (m s - n s) c))"
proof -
 have arg: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. wire (m s,n s))" by (simp only: wire_eqs, rule builds_fork[OF m n])
 have sub: "wire \<turnstile>\<^sub>C (\<lambda>p::nat \<times> nat. fst p - snd p)"
   by (rule C_minus[OF C_fst[OF C_id] C_snd[OF C_id]])
 have num: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. wire (m s - n s))"
   using builds_seq[where B=wire and f="\<lambda>s. (m s,n s)" and Q="\<lambda>_. True", OF arg sub] by simp
 show ?thesis using builds_repeated[OF num[unfolded wire_nat_def], where b=c and g=g] by simp
qed

text \<open>Write the image indicator for a new bracket record. Used in emit_chainW.\<close>
lemma emit_flagW:
 assumes h: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. wire (imageFlag s))"
 shows "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. g (BracketFlag (imageFlag s)))"
proof -
 have inj: "inj (wire::bool \<Rightarrow> datumL)" by (rule injI, rename_tac x y, case_tac x, case_tac y) auto
 have tab: "(\<lambda>b. b\<in>UNIV) \<turnstile>\<^sub>L wire \<longmapsto> (\<lambda>b. g (BracketFlag b))" by (rule builds_finite[OF _ inj]) simp
 show ?thesis by (rule builds_seq[where f=imageFlag and B=wire, OF h tab]) simp
qed

text \<open>Assemble the relative records into a valid output chain. Used in builds_emitW.\<close>
lemma emit_chainW:
 assumes r: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. wire (r s))"
     and h: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. wire (h s))"
     and e: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. wire (e s))"
     and bs: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. wire (map bracketState (bs s)))"
     and bound: "\<And>s. P s \<Longrightarrow> length (bs s) \<le> n"
 shows "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. listL g (store_chain (r s) (h s) (e s) (bs s)))"
 using assms
proof (induction n arbitrary: P r h e bs)
 case 0
 show ?case by (rule builds_replace[OF builds_nil]) (use 0(5) in auto)
next
 case (Suc n)
 let ?Q = "\<lambda>s. P s \<and> wire (map bracketState (bs s)) \<noteq> NilL"
 let ?x = "\<lambda>s. bracketState (hd (bs s))"
 let ?r = "\<lambda>s. length (fst (?x s))"
 let ?h = "\<lambda>s. fst (snd (?x s))"
 let ?b = "\<lambda>s. fst (snd (snd (?x s)))"
 let ?e = "\<lambda>s. snd (snd (snd (?x s)))"
 let ?tail = "\<lambda>s. tl (bs s)"
 show ?case
 proof (rule builds_test[OF Suc.prems(4)])
  have split: "?Q \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. PairL (wire (?x s)) (wire (map bracketState (?tail s))))"
    apply (rule builds_replace[OF builds_weaken[OF Suc.prems(4)]])
    subgoal by simp
    by (rename_tac s, case_tac "bs s") simp_all
  have x: "?Q \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. PairL (wire (fst (?x s)))
        (PairL (wire (?h s)) (PairL (wire (?b s)) (wire (?e s)))))"
    using builds_left[OF split] by (simp only: wire_prod_def)
  note rr = emit_lengthW[OF builds_left[OF x]]
  note hh = builds_left[OF builds_right[OF x]]
  note flags = builds_left[OF builds_right[OF builds_right[OF x]]]
  note ee = builds_right[OF builds_right[OF builds_right[OF x]]]
  have tail: "?Q \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. listL g (store_chain (?r s) (?h s) (?e s) (?tail s)))"
    by (rule Suc.IH[OF rr hh ee builds_right[OF split]]) (use Suc.prems(5) in fastforce)
  have run: "?Q \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. listL g
       (replicate (?r s - r s) AdvanceRaw @ replicate (h s - ?h s) LowerHeight @
        replicate (e s - ?e s) LowerEpoch @
        BracketFlag (?b s) # store_chain (?r s) (?h s) (?e s) (?tail s)))"
    apply (rule builds_append, rule emit_diffW[OF rr builds_weaken[OF Suc.prems(1)]])
    subgoal by simp
    apply (rule builds_append, rule emit_diffW[OF builds_weaken[OF Suc.prems(2)] hh])
    subgoal by simp
    apply (rule builds_append, rule emit_diffW[OF builds_weaken[OF Suc.prems(3)] ee])
    subgoal by simp
    by (simp only: listL.simps, rule builds_fork[OF emit_flagW[OF flags] tail])
  show "?Q \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. listL g (store_chain (r s) (h s) (e s) (bs s)))"
    apply (rule builds_replace[OF run])
    subgoal for s
      apply (cases "bs s")
      subgoal by simp
      subgoal for a as by (cases a) simp
      done
    done
 next
  show "(\<lambda>s. P s \<and> wire (map bracketState (bs s)) = NilL) \<turnstile>\<^sub>L A \<longmapsto>
       (\<lambda>s. listL g (store_chain (r s) (h s) (e s) (bs s)))"
    by (rule builds_replace[OF builds_nil], rename_tac s, case_tac "bs s") simp_all
 qed
qed

section \<open>Recovering the two output words\<close>

text \<open>The local action returns a prefix up to the most recent openers
and a separate stream of span cells. The caller can therefore splice
the untouched older openers between them. The two table lookups below
are restricted to the alphabets of the fixed document machine.\<close>

text \<open>Supply the preceding character of the updated scanner. Used in builds_emitW.\<close>
lemma emit_priorW:
 assumes arg: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. wire (prior (u s)))"
     and ok: "\<And>s. P s \<Longrightarrow> set (enc_scanner (x s) (u s)) \<subseteq> scanner_cells t"
 shows "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. symbolL (scanner_cells t) (Inl (prior (u s))))"
proof -
 have tab: "(\<lambda>c. c\<in>ref_chars t) \<turnstile>\<^sub>L wire \<longmapsto> (\<lambda>c. symbolL (scanner_cells t) (Inl c))"
   by (rule builds_finite[OF finite_ref_chars inj_on_subset[OF inj_wire_nat]]) simp
 show ?thesis
 proof (rule builds_seq[where f="\<lambda>s. prior (u s)" and B=wire, OF arg tab])
  fix s assume p: "P s"
  have "Inl (prior (u s)) \<in> scanner_cells t" using ok[OF p] by (simp add: enc_scanner_def)
  then show "prior (u s) \<in> ref_chars t" by (auto simp: scanner_cells_def)
 qed
qed

text \<open>Write the encoded pending span stack after the bracket data. Used in builds_emitW.\<close>
lemma emit_spansW:
 assumes arg: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. wire (enc_stack (pieces (u s))))"
     and ok: "\<And>s. P s \<Longrightarrow> set (enc_scanner (x s) (u s)) \<subseteq> scanner_cells t"
 shows "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. scanCodeL t (frontPiecesL (u s)))"
proof -
 have tab: "(\<lambda>c. c\<in>span_alphabet (ref_chars t)) \<turnstile>\<^sub>L wire \<longmapsto>
                    (\<lambda>c. symbolL (scanner_cells t) (Inr (Inr c)))"
   by (rule builds_finite[OF finite_span_alphabet[OF finite_ref_chars]
        inj_on_subset[OF inj_wire_span]]) simp
 show ?thesis unfolding frontPiecesL_def
 proof (rule builds_map[where f="symbolL (scanner_cells t)" and h="\<lambda>c. Inr (Inr c)", OF arg[unfolded wire_list_def] tab])
  fix s c assume p: "P s" and c: "c\<in>set (enc_stack (pieces (u s)))"
  have "Inr (Inr c) \<in> scanner_cells t"
    by (rule subsetD[OF ok[OF p]]) (use c in \<open>auto simp: enc_scanner_def\<close>)
  then show "c\<in>span_alphabet (ref_chars t)" by (auto simp: scanner_cells_def)
 qed
qed

text \<open>Encode the changed scanner fields when at most three bracket records are visible.
  Used in builds_frontTickL.\<close>
theorem builds_emitW:
 assumes size: "\<And>s. P s \<Longrightarrow> length (brackets (u s)) \<le> 3"
     and ok: "\<And>s. P s \<Longrightarrow> set (enc_scanner (x s) (u s)) \<subseteq> scanner_cells t"
 shows "P \<turnstile>\<^sub>L (\<lambda>s. wire (x s,frontState (u s))) \<longmapsto>
        (\<lambda>s. PairL (scanCodeL t (frontPrefixL (x s) (u s))) (scanCodeL t (frontPiecesL (u s))))"
proof -
 let ?A = "\<lambda>s. wire (x s,frontState (u s))"
 have args: "P \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>s.
      PairL (wire (x s)) (PairL (wire (suffixI (u s))) (PairL (wire (prior (u s)))
        (PairL (wire (enc_stack (pieces (u s)))) (PairL (wire (heightI (u s)))
          (PairL (wire (map bracketState (brackets (u s)))) (wire (epoch (u s)))))))))"
    unfolding frontState_def wire_eqs by (rule builds_id)
 note len = emit_lengthW[OF builds_left[OF args]]
 note state = builds_right[OF args]
 note header = builds_right[OF state]
 note pr = builds_left[OF header]
 note stack = builds_right[OF header]
 note spans = builds_left[OF stack]
 note counts = builds_right[OF stack]
 note entries = builds_right[OF counts]
 note cursor = builds_fork[OF builds_left[OF state] builds_fork[OF builds_left[OF counts]
       builds_fork[OF builds_nil builds_right[OF entries]]]]
 have bs: "P \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>s. wire (map bracketState (bracket_view (u s))))"
   by (rule builds_replace[OF builds_fork[OF cursor builds_left[OF entries]]]) simp
 have chain: "P \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>s. listL (\<lambda>b. symbolL (scanner_cells t) (Inr (Inl b)))
                                         (bracket_code (x s) (u s)))"
   unfolding bracket_code_def
   by (rule emit_chainW[where n="Suc 3"], rule builds_const, rule len, rule len, rule bs)
      (simp add: size)
 have prefix: "P \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>s. scanCodeL t (frontPrefixL (x s) (u s)))"
    unfolding frontPrefixL_def listL.simps listL_map
    by (rule builds_fork[OF emit_priorW[OF pr ok] chain])
 show ?thesis by (rule builds_fork[OF prefix emit_spansW[OF spans ok]])
qed

section \<open>The complete inline transition\<close>

text \<open>Check the delimiter implementation preconditions for the pieces selected inside the
  link. Used in builds_frontTickL.\<close>
lemma activePieces_domainW:
 assumes h: "frontDomainL t (d,x,s)"
 shows "resolveDomainL t (activePiecesW s)"
proof -
 let ?ks = "map fst (unpack_refs d)"
 obtain i where i: "i < length x" and s: "s = truncateL (scanned t ?ks x i)"
   and x: "valid_ref_word t x" using h by (elim front_originW)
 have ps: "pieces s = pieces (scanned t ?ks x i)" by (simp add: s truncateL_def)
 have canonical: "\<forall>p\<in>set (pieces s). run_canonical p"
   unfolding ps by (rule scanner_bracket_bound(4)[OF nextInline_suffix less_imp_le[OF i]]) simp
 have valid: "valid_stack (ref_chars t) (pieces s)"
   unfolding ps by (rule scan_letters[OF x])
 show ?thesis unfolding resolveDomainL_def activePiecesW_def
   by (intro conjI enc_stack_alphabet stack_take_letters valid)
      (rule ballI, rule bspec[OF canonical], erule subsetD[OF set_take_subset])
qed

text \<open>An active bracket can call emphasis resolution on a whole
prefix of the piece stack. Preparing that prefix even on a branch that
will ignore it makes the finite control independent of the destination.\<close>

text \<open>Implement the scanner update on the visible record and its source. This discharges
  the inline premise of grammar_program_if_ticks.\<close>
theorem builds_frontTickL:
 "(frontDomainL t) \<turnstile>\<^sub>L (frontArgsL t) \<longmapsto> (frontTickL t)"
proof (rule builds_onW)
 fix g :: "frontInputW \<Rightarrow> frontInputW"
 assume q: "\<And>i. frontDomainL t (g i)"
 let ?A = "\<lambda>i. frontArgsL t (g i)"
 let ?d = "\<lambda>i. fst (g i)"
 let ?x = "\<lambda>i. fst (snd (g i))"
 let ?s = "\<lambda>i. snd (snd (g i))"
 let ?ks = "\<lambda>i. map fst (unpack_refs (?d i))"
 let ?u = "\<lambda>i. advanceI t (?ks i) (?s i)"
 have domain: "frontDomainL t (?d i,?x i,?s i)" for i using q[of i] by simp
 have args: "?A \<turnstile>\<^sub>C (\<lambda>i. (?d i,?x i,frontState (?s i)))"
   by (rule builds_cong[OF builds_frontArgsW, where f=g]) (simp_all add: q case_prod_beta)
 have x: "?A \<turnstile>\<^sub>C ?x" using C_fst[OF C_snd[OF args]] by simp
 have d: "?A \<turnstile>\<^sub>C ?d" using C_fst[OF args] by simp
 have st: "D ?A ?s" using C_snd[OF C_snd[OF args]] by simp
 have keys: "?A \<turnstile>\<^sub>C ?ks" by (wire d)
 have sub: "?A \<turnstile>\<^sub>C (\<lambda>i. enc_stack (activePiecesW (?s i)))" by (rule D_activeW[OF st])
 have body: "?A \<turnstile>\<^sub>C (\<lambda>i. enc_nodes (bodyW (?s i)))"
   by (rule builds_seq[where f="\<lambda>i. activePiecesW (?s i)", OF sub builds_resolvedW[where t=t]])
      (rule activePieces_domainW[OF domain])
 have run: "D ?A ?u" by (rule D_advanceI[OF keys st body])
 have emit: "(\<lambda>_. True) \<turnstile>\<^sub>L (\<lambda>i. wire (?x i,frontState (?u i))) \<longmapsto>
           (\<lambda>i. PairL (scanCodeL t (frontPrefixL (?x i) (?u i))) (scanCodeL t (frontPiecesL (?u i))))"
   by (rule builds_emitW) (rule front_bracketsW[OF domain], rule front_scannerW[OF domain])
 show "(\<lambda>_. True) \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>i. frontTickL t (g i))"
   by (rule builds_change[OF builds_seq[where f="\<lambda>x. x", OF C_pair[OF x run] emit]])
      (simp_all add: frontTickL_def case_prod_beta Let_def)
qed

end
