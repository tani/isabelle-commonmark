theory Document_Machine
imports Block_Encoding Space_Analysis
begin

text \<open>Combine block traversal, event processing and inline scans. The bounded run emits
  an unresolved document so each reference target can stay in the shared tape.\<close>

section \<open>A self-delimiting word for an unresolved document\<close>

text \<open>Distinguish the fields written to the unresolved document stream.\<close>
type_synonym syntax_cell = "nat option + (tagB + span_cell option) option"

text \<open>Collect the allowed document symbols for a fixed dictionary environment.\<close>
definition output_cells :: "tables \<Rightarrow> syntax_cell set" where
 "output_cells t = Inl ` ref_alphabet t \<union> Inr ` insert None
    (Some ` (Inl ` block_tags t \<union> Inr ` insert None (Some ` span_alphabet (ref_chars t))))"

text \<open>Show that the document symbols form a finite set for fixed dictionaries. This
  allows the compiler to assign fixed-width codes. Used in grammar_bits_iff.\<close>
lemma output_finite: "finite (output_cells t)"
 by (simp add: output_cells_def finite_block_tags finite_span_alphabet)

text \<open>Embed block structure into the output alphabet.\<close>
abbreviation outTag :: "tagB \<Rightarrow> syntax_cell" where "outTag d \<equiv> Inr (Some (Inl d))"

text \<open>Embed an inline cell into the document output.\<close>
abbreviation outSpan :: "span_cell option \<Rightarrow> syntax_cell" where "outSpan c \<equiv> Inr (Some (Inr c))"

text \<open>Write the ordered reference bindings before the syntax forest.\<close>
definition writeRefs :: "tape \<Rightarrow> syntax_cell list" where
 "writeRefs ds = map Inl (encode_refs ds) @ [Inr None]"

text \<open>Serialize the inline nodes belonging to one text field.\<close>
definition writeSpans :: "inline list \<Rightarrow> syntax_cell list" where
 "writeSpans xs = map (\<lambda>c. outSpan (Some c)) (enc_nodes xs) @ [outSpan None]"

text \<open>Write a block tree with encoded spans in place of its text fields.\<close>
fun writeTree :: "inline list event list \<Rightarrow> syntax_cell list" where
 "writeTree [] = []"
| "writeTree (Inl tag#xs) = outTag tag # writeTree xs"
| "writeTree (Inr v#xs) = writeSpans v @ writeTree xs"

text \<open>Specify the entire output word against which document execution is checked.\<close>
definition encodeDoc :: "documentCM \<Rightarrow> syntax_cell list" where
 "encodeDoc d = writeRefs (fst d) @ writeTree (streamB (snd d))"

text \<open>Distinguish the inline part of the output from surrounding fields. The simplifier
  applies this rule automatically.\<close>
lemma span_separate [simp]:
 "writeSpans xs @ x \<noteq> outTag d # y"
 "writeSpans xs @ x \<noteq> []" by (cases "enc_nodes xs"; simp add: writeSpans_def)+

text \<open>Show that a span field always writes a boundary, even for empty text. The
  simplifier applies this rule automatically.\<close>
lemma writeSpans_nonempty [simp]: "writeSpans xs \<noteq> []" by (simp add: writeSpans_def)

text \<open>Keep a block tag distinguishable from the beginning of a span field. The simplifier
  applies this rule automatically.\<close>
lemma tag_separate [simp]: "outTag d # y \<noteq> writeSpans xs @ x" by (cases "enc_nodes xs") (simp_all add: writeSpans_def)

text \<open>Track the block events still awaiting inline processing.\<close>
definition live_events :: "tables \<Rightarrow> glyphs event list \<Rightarrow> bool" where
 "live_events t es = (\<forall>e\<in>set es. case e of Inl tag \<Rightarrow> tag\<in>block_tags t | Inr x \<Rightarrow> valid_ref_word t x)"

text \<open>Charge the pending event sequence for its live text and structure.\<close>
abbreviation event_mass where "event_mass es \<equiv> sum_list (map event_cost es)"

text \<open>Describe the output corresponding to events already interpreted.\<close>
abbreviation printed where "printed t ds es \<equiv> writeTree (map (onText (inlines t (map fst ds))) es)"

text \<open>Expose the output equation for each kind of pending event. Used in valid_printed.\<close>
lemma printed_simps:
 "printed t ds (Inl d#es) = outTag d # printed t ds es"
 "printed t ds (Inr xs#es) = writeSpans (inlines t (map fst ds) xs) @ printed t ds es" by simp_all

text \<open>Restrict the output of live events to the document alphabet. Used in output_linear.\<close>
lemma valid_printed:
 assumes "live_events t es"
 shows "set (printed t ds es) \<subseteq> output_cells t"
 using assms
proof (induction es)
 case Nil
 then show ?case by simp
next
 case (Cons e es)
 have tail: "set (printed t ds es) \<subseteq> output_cells t"
   by (rule Cons.IH) (use Cons.prems in \<open>simp add: live_events_def\<close>)
 show ?case
 proof (cases e)
  case (Inl tag)
  then have "tag\<in>block_tags t" using Cons.prems by (simp add: live_events_def)
  then show ?thesis using tail unfolding Inl printed_simps by (auto simp: output_cells_def)
 next
  case (Inr x)
  have h: "valid_ref_word t x" using Inr Cons.prems by (simp add: live_events_def)
  have a: "set (enc_nodes (inlines t (map fst ds) x)) \<subseteq> span_alphabet (ref_chars t)"
    by (rule enc_nodes_alphabet[OF inlines_letters[OF h]])
  show ?thesis using a tail unfolding Inr printed_simps by (auto simp: output_cells_def writeSpans_def)
 qed
qed

text \<open>Bound the length of the output represented by pending events. Used in
  output_linear.\<close>
lemma printed_length:
 "length (printed t ds es) \<le> (6*inlineK t+2) * event_mass es"
proof (induction es)
 case Nil
 then show ?case by simp
next
 case (Cons e es)
 show ?case
 proof (cases e)
  case (Inl d)
  show ?thesis using Cons.IH unfolding Inl printed_simps by (simp only: list.map sum_list.Cons event_cost.simps list.size distrib_left mult_1_right; arith)
 next
  case (Inr x)
  have b: "length (enc_nodes (inlines t (map fst ds) x)) \<le> 6 * (inlineK t * length x) + 1"
    using length_enc_nodes[of "inlines t (map fst ds) x"] inlines_mass[of t "map fst ds" x] by arith
  show ?thesis using b Cons.IH unfolding Inr printed_simps by (simp only: list.map sum_list.Cons event_cost.simps length_append writeSpans_def length_map list.size distrib_left mult_Suc_right distrib_right mult.assoc; arith)
 qed
qed

text \<open>Identify the word obtained by writing the parsed document. Used in
  document_linear_run.\<close>
lemma parse_word:
 assumes ex: "extractBlocks t (normalize xs) = (bs,ds)"
 shows "encodeDoc (parse t xs) = writeRefs ds @ printed t ds (streamB bs)"
proof -
 have eq: "parse t xs = (ds,map (buildTree t (map fst ds)) bs)"
   by (simp add: parse_def grammar_result[OF ex])
 show ?thesis unfolding eq encodeDoc_def by (simp only: fst_conv snd_conv stream_build)
qed

section \<open>Combined finite-alphabet word for each reachable scanner state\<close>

text \<open>Tag the different fields of a serialized inline scanner.\<close>
type_synonym scanner_cell = "nat + (bracket_cell + span_cell)"

text \<open>Restrict scanner symbols to a fixed alphabet for the current tables.\<close>
definition scanner_cells :: "tables \<Rightarrow> scanner_cell set" where
 "scanner_cells t = image Inl (ref_chars t) \<union>
   image Inr (image Inl UNIV \<union> image Inr (span_alphabet (ref_chars t)))"

text \<open>Encode scanner data relative to its source so bracket positions can share text.\<close>
definition enc_scanner :: "glyphs \<Rightarrow> scanner \<Rightarrow> scanner_cell list" where
 "enc_scanner xs s = Inl (prior s) #
   map Inr (map Inl (bracket_code xs s) @ map Inr (enc_stack (pieces s)))"

text \<open>Describe the reference scanner after a specified number of steps.\<close>
abbreviation scanned where
 "scanned t ks xs n \<equiv> scanState n t ks (Scan xs lf [] 0 [] 0)"

text \<open>Show that a scanner over fixed tables needs only finitely many symbols. Used in
  builds_frontWordL.\<close>
lemma scanner_cells_finite: "finite (scanner_cells t)"
proof -
 have r: "finite (ref_chars t)" by (simp add: ref_chars_def)
 show ?thesis using r finite_span_alphabet[OF r] bracket_alphabet_finite
   by (simp add: scanner_cells_def)
qed

text \<open>Keep the preceding character admissible after ordinary text. Used in prior_step.\<close>
lemma prior_plain:
 assumes "valid_ref_word t (c#cs)"
 shows "prior (plainStep s c cs) \<in> ref_chars t"
proof -
 have h: "set (c # takeWhile ordinary cs) \<subseteq> set (c#cs)" by (auto dest: set_takeWhileD)
 have "last (c#takeWhile ordinary cs) \<in> ref_chars t"
   by (rule subsetD[OF assms], rule subsetD[OF h], rule last_in_set) simp
 then show ?thesis by (simp add: plainStep_def pushPiece_def Let_def)
qed

text \<open>Check the preceding character after a closing bracket. Used in prior_step.\<close>
lemma prior_close:
 "prior (closeBracket t ks s cs) \<in> ref_chars t"
proof -
 have c: "c = 41 \<or> c = 93" if "linkEnd t ks raw cs = Some ((d,c),ys)" for raw d c ys
    using that by (auto simp: linkEnd_def retry_def split: option.splits prod.splits)
 have ch: "c \<in> ref_chars t" if "linkEnd t ks raw cs = Some ((d,c),ys)" for raw d c ys
    using c[OF that] by (auto simp: ref_chars_def)
 have ok: "93 \<in> ref_chars t" by (simp add: ref_chars_def)
 show ?thesis by (auto simp: closeBracket_def pushPiece_def Let_def ok
                   split: list.splits bracket.splits option.splits if_splits prod.splits intro: ch)
qed

text \<open>Preserve the preceding-character invariant across any inline step. Used in
  prior_all.\<close>
lemma prior_step:
 assumes src: "valid_ref_word t (c#cs)"
 shows "prior (nextInline t ks s c cs) \<in> ref_chars t"
proof -
 have a: "at0 cs \<in> ref_chars t" using src by (cases cs) (auto simp: ref_chars_def)
 have small: "lf \<in> ref_chars t" "sp \<in> ref_chars t" "tick \<in> ref_chars t"
      "59 \<in> ref_chars t" "62 \<in> ref_chars t" "91 \<in> ref_chars t"
      "42 \<in> ref_chars t" "95 \<in> ref_chars t" by (simp_all add: ref_chars_def)
 have plain: "prior (plainStep s c cs) \<in> ref_chars t" by (rule prior_plain[OF src])
 have p60: "prior (plainStep s 60 cs) \<in> ref_chars t"
   by (rule prior_plain) (use src in \<open>auto simp: ref_chars_def\<close>)
 have p38: "prior (plainStep s 38 cs) \<in> ref_chars t"
   by (rule prior_plain) (use src in \<open>auto simp: ref_chars_def\<close>)
 have cc: "c \<in> ref_chars t" using src by simp
 show ?thesis by (simp add: nextInline_def angleStep_def codeStep_def markerStep_def
    spaceStep_def openBracket_def pushPiece_def Let_def small plain p60 p38 prior_close cc a
    split: if_splits option.splits prod.splits)
qed

text \<open>Iterate the character invariant over a partial scan. Used in enc_scanner_alphabet.\<close>
lemma prior_all:
 assumes "valid_ref_word t (suffixI s)" "prior s \<in> ref_chars t"
 shows "prior (scanState n t ks s) \<in> ref_chars t"
 using assms
proof (induction n arbitrary: s)
 case 0
 then show ?case by simp
next
 case (Suc n)
 show ?case
 proof (cases "suffixI s")
  case Nil
  with Suc.prems show ?thesis by simp
 next
  case (Cons c cs)
  with Suc.prems have h: "valid_ref_word t (c#cs)" by simp
  obtain zs where eq: "cs = zs @ suffixI (nextInline t ks s c cs)"
    using nextInline_suffix[of cs t ks s c] by blast
  have y: "valid_ref_word t (suffixI (nextInline t ks s c cs))"
    using h by (subst (asm) eq, simp)
  show ?thesis using Suc.IH[OF y prior_step[OF h]] by (simp add: Cons)
 qed
qed

text \<open>Confine all stored scanner fields to the chosen alphabet. Used in front_scannerW.\<close>
theorem enc_scanner_alphabet:
 assumes h: "valid_ref_word t xs"
 shows "set (enc_scanner xs (scanned t ks xs n)) \<subseteq> scanner_cells t"
proof -
 have p: "prior (scanned t ks xs n) \<in> ref_chars t"
   by (rule prior_all) (simp add: h, simp add: ref_chars_def)
 have a: "set (enc_stack (pieces (scanned t ks xs n))) \<subseteq> span_alphabet (ref_chars t)"
   by (rule enc_stack_alphabet[OF scan_letters[OF h]])
 show ?thesis using p a by (auto simp: enc_scanner_def scanner_cells_def)
qed

text \<open>Sum the lengths of encoded scanner fields including the relative bracket records.
  Used in scan_fits.\<close>
theorem length_enc_scanner:
 assumes n: "n \<le> length xs"
 shows "length (enc_scanner xs (scanned t ks xs n)) \<le> (4 + 6 * inlineK t) * length xs + 3"
proof -
 let ?s = "scanned t ks xs n"
 have st: "?s = scanState n t ks (Scan xs lf [] 0 [] 0)" by simp
 have b: "length (bracket_code xs ?s) \<le> 4 * length xs + 1"
    by (rule scanner_bracket_bound(2)[OF nextInline_suffix n st])
 have m: "stack_mass (pieces ?s) \<le> inlineK t * length xs"
    using scan_mass[of n t ks "Scan xs lf [] 0 [] 0"] by (simp; arith)
 show ?thesis using m b length_enc_stack[of "pieces ?s"]
    by (simp add: enc_scanner_def distrib_right mult.assoc; arith)
qed

section \<open>A deterministic document transducer at production boundaries\<close>

text \<open>After normalization the machine reads physical lines. When the block
stack becomes empty it emits the definition tape and keeps one copy for
label membership. The second pass runs one scanner at a time. Its pending
input consists of the rest of the block stream. Output is append-only.\<close>

text \<open>Separate block extraction, event traversal and inline scanning into machine tasks.\<close>
datatype taskCM =
   Extracting block_machine
 | Traversing tape "glyphs event list"
 | Scanning tape "glyphs event list" glyphs nat scanner

text \<open>Advance the inline scanner while handling an exhausted input.\<close>
definition advanceI where
 "advanceI t ks s = (case suffixI s of [] \<Rightarrow> s | c#cs \<Rightarrow> nextInline t ks s c cs)"

text \<open>Relate the last observable scanner state to the completed scan. Used in
  front_scannerW.\<close>
lemma scan_last:
 "advanceI t ks (scanState i t ks s) = scanState (Suc i) t ks s"
proof (induction i arbitrary: s)
 case 0
 then show ?case by (simp add: advanceI_def split: list.splits)
next
 case (Suc i)
 show ?case
 proof (cases "suffixI s")
  case Nil
  then show ?thesis by (simp add: advanceI_def)
 next
  case (Cons c cs)
  then show ?thesis by (simp add: Suc.IH)
 qed
qed

text \<open>Transfer completed block data to the event traversal.\<close>
fun handover :: "block_machine \<Rightarrow> syntax_cell list \<times> taskCM" where
 "handover (YieldB n (Cursor s ds xs) ks) =
    (writeRefs (rev ds), Traversing (rev ds) (streamB (rev (flushB s))))"
| "handover (InvokeB n fl e c ks) = ([],Traversing [] [])"

text \<open>Choose the next document task and the output fragment emitted on the way.\<close>
fun stepCM :: "tables \<Rightarrow> taskCM \<Rightarrow> (syntax_cell list \<times> taskCM) option" where
 "stepCM t (Extracting u) =
   (case block_step t u of Some v \<Rightarrow> Some ([], Extracting v) | None \<Rightarrow> Some (handover u))"
| "stepCM t (Traversing ds []) = None"
| "stepCM t (Traversing ds (Inl d#es)) = Some ([outTag d], Traversing ds es)"
| "stepCM t (Traversing ds (Inr x#es)) =
   Some ([], Scanning ds es x (length x) (Scan x lf [] 0 [] 0))"
| "stepCM t (Scanning ds es x (Suc j) s) =
   Some ([], Scanning ds es x j (advanceI t (map fst ds) s))"
| "stepCM t (Scanning ds es x 0 s) =
   Some (writeSpans (resolveRuns (pieces s)), Traversing ds es)"

text \<open>Start document execution in the block extraction phase.\<close>
definition startCM where "startCM xs = Extracting (startBlock (normalize xs))"

section \<open>Representation by a fixed number of finite-alphabet words\<close>

text \<open>Describe the serializable form of each document task.\<close>
datatype storeCM =
    BlockStore "bcell option list"
  | EventStore "nat option list" "(tagB + nat option) list"
  | ScannerStore "nat option list" "(tagB + nat option) list" glyphs "unit list" "scanner_cell list"

text \<open>Turn a semantic task into the word representation used for execution.\<close>
fun saveCM where
 "saveCM (Extracting v) = BlockStore (machine_code v)"
| "saveCM (Traversing ds es) = EventStore (encode_refs ds) (pack_events es)"
| "saveCM (Scanning ds es x n s) =
   ScannerStore (encode_refs ds) (pack_events es) x (replicate n ()) (enc_scanner x s)"

text \<open>Count the cells occupied by a saved task.\<close>
fun cellsCM where
 "cellsCM (BlockStore b) = length b"
| "cellsCM (EventStore d e) = length d + length e"
| "cellsCM (ScannerStore d e xs js z) = length d + length e + length xs + length js + length z"

text \<open>State the invariants needed to run a document task safely.\<close>
fun validCM where
 "validCM t (BlockStore b) = (set b \<subseteq> machine_alphabet t)"
| "validCM t (EventStore d e) = (set d \<subseteq> ref_alphabet t \<and> set e \<subseteq> block_cells t)"
| "validCM t (ScannerStore d e xs js z) =
   (set d \<subseteq> ref_alphabet t \<and> set e \<subseteq> block_cells t \<and> valid_ref_word t xs \<and> set z \<subseteq> scanner_cells t)"

text \<open>Restrict stored states to their canonical representations.\<close>
fun canonicalCM where
 "canonicalCM t (Extracting u) = True"
| "canonicalCM t (Traversing ds es) = True"
| "canonicalCM t (Scanning ds es xs n s) =
    (\<exists>i. n+i=length xs \<and> s=scanned t (map fst ds) xs i)"

text \<open>Compare the live document storage to a common budget.\<close>
definition fitsCM where
 "fitsCM t k s = (canonicalCM t s \<and> validCM t (saveCM s) \<and> cellsCM (saveCM s) \<le> k)"

text \<open>The index is a bound on every state of the execution, including the
initial and halting states. This semantics charges the finite tracks at
each transition. The local cost of evaluating an individual production
is a separate refinement obligation.\<close>

text \<open>The document machine uses budget k and produces the indicated suffix
  of output.\<close>

text \<open>Accumulate the output of document transitions under a single space bound.\<close>
inductive runsCM ::
  "tables \<Rightarrow> nat \<Rightarrow> taskCM \<Rightarrow> syntax_cell list \<Rightarrow> bool"
  ("_ \<turnstile>\<^sub>D _ : _ \<Down> _" [51, 51, 51, 51] 50)
  for t k where
  finished:
   "fitsCM t k s \<Longrightarrow>
    stepCM t s = None \<Longrightarrow>
    t \<turnstile>\<^sub>D k : s \<Down> []"
| move:
   "fitsCM t k s \<Longrightarrow>
    stepCM t s = Some (out,q) \<Longrightarrow>
    t \<turnstile>\<^sub>D k : q \<Down> rest \<Longrightarrow>
    t \<turnstile>\<^sub>D k : s \<Down> (out @ rest)"

section \<open>Integrating the block, reference and inline tapes\<close>

text \<open>Collect scanner overhead into a factor depending only on the tables.\<close>
definition scanK where "scanK t = 7 + 6 * inlineK t"

text \<open>Check the scanner store against its source-relative allowance. Used in scan_run.\<close>
lemma scan_fits:
 assumes x: "valid_ref_word t xs" and ds: "tape_valid t ds" and es: "live_events t es"
   and bound: "length (encode_refs ds) + event_mass es + scanK t * length xs + 3 \<le> k"
   and pos: "j+i=length xs"
 shows "fitsCM t k (Scanning ds es xs j (scanned t (map fst ds) xs i))"
proof -
 let ?s = "scanned t (map fst ds) xs i"
 have i: "i \<le> length xs" using pos by arith
 have p: "canonicalCM t (Scanning ds es xs j ?s)"
   by (simp only: canonicalCM.simps, rule exI[of _ i]) (simp add: pos)
 have v: "set (pack_events es) \<subseteq> block_cells t"
  by (rule pack_events_valid) (use es in \<open>simp only: live_events_def\<close>)
 have a: "validCM t (saveCM (Scanning ds es xs j ?s))"
   using ds x v enc_scanner_alphabet[OF x, where ks="map fst ds" and n=i] by simp
 have b: "cellsCM (saveCM (Scanning ds es xs j ?s)) \<le> k"
   using length_enc_scanner[OF i, where t=t and ks="map fst ds"] pos bound
   unfolding cellsCM.simps saveCM.simps length_replicate pack_events_length scanK_def
   by (simp only: cellsCM.simps length_replicate pack_events_length distrib_right; arith)
 show ?thesis using a b p unfolding fitsCM_def by blast
qed

text \<open>Realize an inline scan as a bounded sequence of document transitions. Used in
  traversal_run.\<close>
lemma scan_run:
 assumes x: "valid_ref_word t xs" and ds: "tape_valid t ds" and es: "live_events t es"
   and bound: "length (encode_refs ds) + event_mass es + scanK t * length xs + 3 \<le> k"
   and rest: "t \<turnstile>\<^sub>D k : (Traversing ds es) \<Down> out"
   and pos: "j+i=length xs"
 shows "t \<turnstile>\<^sub>D k : (Scanning ds es xs j (scanned t (map fst ds) xs i)) \<Down>
          (writeSpans (inlines t (map fst ds) xs) @ out)"
 using pos
proof (induction j arbitrary: i)
 case 0
 have end_scan: "resolveRuns (pieces (scanned t (map fst ds) xs i)) = inlines t (map fst ds) xs"
    using 0 by (simp add: scan_state_projection inlines_def)
 show ?case by (rule runsCM.move[OF scan_fits[OF x ds es bound 0] _ rest]) (simp add: end_scan)
next
 case (Suc j)
 have eq: "j + Suc i = length xs" using Suc.prems by arith
 note move = runsCM.move[OF scan_fits[OF x ds es bound Suc.prems] _ Suc.IH[OF eq], where out="[]"]
 show ?case using move by (simp add: scan_last)
qed

text \<open>Process a stream of pending events under a common budget. Used in
  document_linear_run.\<close>
lemma traversal_run:
 assumes ds: "tape_valid t ds" and valid: "live_events t es"
   and cap: "length (encode_refs ds) + scanK t * event_mass es + 3 \<le> k"
 shows "t \<turnstile>\<^sub>D k : (Traversing ds es) \<Down> (printed t ds es)"
 using valid cap
proof (induction es)
 case Nil
 have fit: "fitsCM t k (Traversing ds [])"
   using Nil ds pack_events_valid[of "[]" t] by (simp add: fitsCM_def pack_events_length; arith)
 show ?case by (simp only: list.map writeTree.simps; rule runsCM.finished[OF fit]) simp
next
 case (Cons e es)
 have tail: "live_events t es" using Cons.prems(1) by (simp add: live_events_def)
 have h: "length (encode_refs ds) + scanK t * event_mass es + 3 \<le> k"
   using Cons.prems(2) by (simp only: list.map sum_list.Cons distrib_left; arith)
 note r = Cons.IH[OF tail h]
 have b: "event_mass (e#es) \<le> scanK t * event_mass (e#es)"
   by (simp only: scanK_def distrib_right; arith)
 have a: "set (pack_events (e#es)) \<subseteq> block_cells t"
   by (rule pack_events_valid) (use Cons.prems(1) in \<open>simp only: live_events_def\<close>)
 have fit: "fitsCM t k (Traversing ds (e#es))"
   unfolding fitsCM_def using ds a b Cons.prems(2)
   by (simp only: canonicalCM.simps validCM.simps saveCM.simps cellsCM.simps pack_events_length; intro conjI; (assumption | arith))
 show ?case
 proof (cases e)
  case (Inl d)
  have step: "stepCM t (Traversing ds (e#es)) = Some ([outTag d], Traversing ds es)" by (simp add: Inl)
  show ?thesis using runsCM.move[OF fit step r] by (simp add: Inl)
 next
  case (Inr xs)
  have v: "valid_ref_word t xs" using Cons.prems(1) Inr by (simp add: live_events_def)
  have le: "event_mass es \<le> scanK t * event_mass es" by (simp only: scanK_def distrib_right; arith)
  have k: "length (encode_refs ds) + event_mass es + scanK t * length xs + 3 \<le> k"
    using le Cons.prems(2) unfolding Inr by (simp only: list.map sum_list.Cons event_cost.simps distrib_left mult_Suc_right; arith)
  have st: "stepCM t (Traversing ds (e#es)) = Some ([], Scanning ds es xs (length xs) (scanned t (map fst ds) xs 0))"
   by (simp add: Inr)
  have pos: "length xs + 0 = length xs" by simp
  show ?thesis using runsCM.move[OF fit st scan_run[OF v ds tail k r pos]] by (simp add: Inr)
 qed
qed

section \<open>Global bound for the document transducer\<close>

text \<open>Combine the phase bounds into a source-relative allowance for parsing.\<close>
definition parseK where
 "parseK t = 12 * (blocksK t + 11) + (3 + 6 * scanK t) * blocksK t + scanK t + 3"

text \<open>Check that a saved block task fits the document budget. Used in block_segment.\<close>
lemma block_fits:
 assumes h: "t \<turnstile>\<^sub>B (startBlock (normalize xs)) \<longrightarrow>\<^sup>* u"
 shows "fitsCM t (parseK t * Suc (length xs)) (Extracting u)"
proof -
 have v: "machine_valid t u"
   by (rule reachable_valid[OF rowsOf_valid[OF normalize_valid] h[unfolded startBlock_def initialB_def]])
 have l: "spaceB u \<le> (blocksK t + 10) * Suc (length xs)"
  by (rule order_trans[OF blocks_space(1)[OF h]]) (simp add: norm_length)
 have d: "12 * (blocksK t + 11) \<le> parseK t" by (simp add: parseK_def)
 have pad: "Suc (a * Suc n) \<le> Suc a * Suc n" for a n :: nat
   by (simp only: mult_Suc; arith)
 have inc: "Suc (blocksK t + 10) = blocksK t + 11" by simp
 have sl: "Suc (spaceB u) \<le> (blocksK t + 11) * Suc (length xs)"
   unfolding inc[symmetric] by (rule order_trans[OF _ pad]) (simp only: Suc_le_mono l)
 have m: "length (machine_code u) \<le> 12 * ((blocksK t + 11) * Suc (length xs))"
   by (rule order_trans[OF machine_code_length mult_le_mono2[OF sl]])
 have "length (machine_code u) \<le> parseK t * Suc (length xs)"
   by (rule order_trans[OF m]) (simp only: mult.assoc[symmetric]; rule mult_right_mono[OF d]; simp)
 with machine_code_valid[OF v] show ?thesis by (simp add: fitsCM_def)
qed

text \<open>Reserve enough space to process the events produced by extraction. Used in
  document_linear_run.\<close>
lemma traverse_budget:
 assumes ex: "extractBlocks t (normalize xs) = (bs,ds)"
 shows "length (encode_refs ds) + scanK t * event_mass (streamB bs) + 3 \<le> parseK t * Suc (length xs)"
proof -
 let ?N = "Suc (length xs)"
 let ?M = "blocksK t * ?N"
 have fg: "forestB_mass bs + tape_mass ds \<le> ?M" by (rule normalized_extraction[OF ex])
 have a: "length (encode_refs ds) \<le> 3 * ?M" using fg ref_code_length[of ds] by arith
 have b: "event_mass (streamB bs) \<le> 6 * ?M + 1" using fg streamB_mass[of bs] by arith
 have c: "scanK t * event_mass (streamB bs) \<le> scanK t * (6 * ?M + 1)"
   by (rule mult_left_mono[OF b]) simp
 have d: "3 * ?M + scanK t * (6 * ?M + 1) + 3 =
      (3 + 6 * scanK t) * blocksK t * ?N + scanK t + 3" by (simp add: algebra_simps)
 have pad: "p * Suc n + r + 3 \<le> (p + r + 3) * Suc n" for p r n :: nat
   by (simp only: distrib_right mult_Suc_right; arith)
 have pc: "(3 + 6 * scanK t) * blocksK t + scanK t + 3 \<le> parseK t" by (simp add: parseK_def)
 have e: "3 * ?M + scanK t * (6 * ?M + 1) + 3 \<le> parseK t * ?N"
   unfolding d by (rule order_trans[OF pad], rule mult_right_mono[OF pc]) simp
 show ?thesis by (rule order_trans[OF add_le_mono[OF add_le_mono[OF a c] order_refl] e])
qed

text \<open>Simulate the extraction phase up to the handover to event traversal. Used in
  document_linear_run.\<close>
lemma block_segment:
 assumes path: "t \<turnstile>\<^sub>B u \<longrightarrow>\<^sup>* v"
   and start: "t \<turnstile>\<^sub>B (startBlock (normalize xs)) \<longrightarrow>\<^sup>* u"
   and endp: "t \<turnstile>\<^sub>D (parseK t * Suc (length xs)) : (Extracting v) \<Down> out"
 shows "t \<turnstile>\<^sub>D (parseK t * Suc (length xs)) : (Extracting u) \<Down> out"
 using path start endp
proof (induction rule: block_run.induct)
 case (idle u)
 then show ?case by simp
next
 case (take_step u v w)
 have run: "t \<turnstile>\<^sub>B (startBlock (normalize xs)) \<longrightarrow>\<^sup>* v"
  by (rule block_run_join[OF take_step.prems(1) block_run.take_step[OF take_step.hyps(1) block_run.idle]])
 have step: "stepCM t (Extracting u) = Some ([],Extracting v)" by (simp add: take_step.hyps(1))
 show ?case using runsCM.move[OF block_fits[OF take_step.prems(1)] step take_step.IH[OF run take_step.prems(2)]] by simp
qed

text \<open>Run all three parsing phases under a single source-relative bound and identify the
  emitted word with the encoding of parse. Used in reachableL_task.\<close>
theorem document_linear_run:
 "t \<turnstile>\<^sub>D (parseK t * Suc (length xs)) : (startCM xs) \<Down> (encodeDoc (parse t xs))"
proof -
 obtain bs ds where ex: "extractBlocks t (normalize xs) = (bs,ds)" by (cases "extractBlocks t (normalize xs)")
 have valid: "live_events t (streamB bs)" "tape_valid t ds"
   using extract_valid[OF normalize_valid ex] streamB_valid[of bs t] by (auto simp only: live_events_def)
 note tr = traversal_run[OF valid(2) valid(1) traverse_budget[OF ex]]
 let ?u = "YieldB (Suc (2*length (normalize xs))) (finalB t (normalize xs)) []"
 have reach: "t \<turnstile>\<^sub>B (startBlock (normalize xs)) \<longrightarrow>\<^sup>* ?u" by (rule blocks_run)
 have hand: "stepCM t (Extracting ?u) = Some (writeRefs ds, Traversing ds (streamB bs))"
   using ex unfolding extract_eq by (cases "finalB t (normalize xs)") auto
 note final_run = runsCM.move[OF block_fits[OF reach] hand tr]
 show ?thesis unfolding startCM_def parse_word[OF ex]
   by (rule block_segment[OF reach block_run.idle final_run])
qed

text \<open>Bound the unresolved document word in both length and alphabet. This lets the
  renderer receive a linear-size input even when many references share a long
  destination. Used in grammar_bits_iff.\<close>
theorem output_linear:
 "set (encodeDoc (parse t xs)) \<subseteq> output_cells t \<and>
  length (encodeDoc (parse t xs)) \<le> parseK t * Suc (length xs)"
proof -
 obtain bs ds where ex: "extractBlocks t (normalize xs) = (bs,ds)" by (cases "extractBlocks t (normalize xs)")
 have valid: "live_events t (streamB bs)" "tape_valid t ds"
   using extract_valid[OF normalize_valid ex] streamB_valid[of bs t] by (auto simp only: live_events_def)
 have a: "set (writeRefs ds) \<subseteq> output_cells t"
   using valid(2) unfolding writeRefs_def output_cells_def by auto
 have b: "set (printed t ds (streamB bs)) \<subseteq> output_cells t" by (rule valid_printed[OF valid(1)])
 have le: "(6 * inlineK t + 2) * event_mass (streamB bs) \<le> scanK t * event_mass (streamB bs)"
   by (rule mult_right_mono) (simp_all add: scanK_def)
 have c: "length (writeRefs ds @ printed t ds (streamB bs)) \<le> parseK t * Suc (length xs)"
   using le traverse_budget[OF ex] printed_length[where es="streamB bs" and t=t and ds=ds]
   by (simp only: writeRefs_def length_append length_map list.size; arith)
 show ?thesis unfolding parse_word[OF ex] using a b c by (simp only: set_append Un_subset_iff)
qed

section \<open>Every prefix, including the emitted part of the syntax word\<close>

text \<open>Describe the initial portion of a document computation.\<close>
inductive prefixCM for t where
 initial: "prefixCM t s [] s"
| advance: "stepCM t s = Some (out,q) \<Longrightarrow> prefixCM t q ys r \<Longrightarrow>
            prefixCM t s (out @ ys) r"

text \<open>Continue a document run from a prefix without losing the output already produced.
  Used in document_prefix.\<close>
lemma run_suffix:
 "prefixCM t s w u \<Longrightarrow> t \<turnstile>\<^sub>D k : s \<Down> y \<Longrightarrow> \<exists>v. y=w@v \<and> t \<turnstile>\<^sub>D k : u \<Down> v"
proof (induction arbitrary: y rule: prefixCM.induct)
 case initial
 then show ?case by simp
next
 case (advance s out q ys r)
 obtain z where z: "y=out@z" "t \<turnstile>\<^sub>D k : q \<Down> z"
   using advance.prems advance.hyps(1) by (cases rule: runsCM.cases[OF advance.prems]) auto
 obtain v where v: "z=ys@v" "t \<turnstile>\<^sub>D k : r \<Down> v" using advance.IH[OF z(2)] by blast
 then show ?case using z(1) by auto
qed

text \<open>Recover canonical storage at any intermediate point of the document run. Used in
  reachableL_task.\<close>
theorem document_prefix:
 assumes p: "prefixCM t (startCM xs) w u"
 shows "canonicalCM t u"
       "validCM t (saveCM u)"
       "set w \<subseteq> output_cells t"
       "cellsCM (saveCM u) + length w \<le> (2 * parseK t) * Suc (length xs)"
proof -
 obtain v where vw: "encodeDoc (parse t xs) = w@v" and
   r: "t \<turnstile>\<^sub>D (parseK t * Suc (length xs)) : u \<Down> v"
   using run_suffix[OF p document_linear_run] by blast
 have f: "fitsCM t (parseK t * Suc (length xs)) u" using r by (cases rule: runsCM.cases) auto
 then show "canonicalCM t u" "validCM t (saveCM u)" unfolding fitsCM_def by blast+
 show "set w \<subseteq> output_cells t" using output_linear[of t xs] unfolding vw by simp
 show "cellsCM (saveCM u) + length w \<le> (2 * parseK t) * Suc (length xs)"
   using output_linear[of t xs, THEN conjunct2] f[unfolded fitsCM_def, THEN conjunct2, THEN conjunct2]
   unfolding vw by (simp only: mult.assoc length_append; arith)
qed

section \<open>Executing an inline step on a compressed bracket stack\<close>

text \<open>The source is shared. A step reads the cursor and at most two
openers. The second opener remains present after a close. Its absolute
fields anchor the unchanged suffix of the difference code. All earlier
openers stay encoded throughout the transition.\<close>

text \<open>Represent an inline state with compact records for saved brackets.\<close>
type_synonym compact_scanner = "nat \<times> stack \<times> bracket_cell list"

text \<open>Convert explicit scanner data into the compact representation.\<close>
definition squash :: "glyphs \<Rightarrow> scanner \<Rightarrow> compact_scanner" where
 "squash xs s = (prior s, pieces s, bracket_code xs s)"

text \<open>Advance past one encoded bracket record to expose older entries.\<close>
fun skip_record :: "bracket_cell list \<Rightarrow> bracket_cell list" where
 "skip_record [] = []"
| "skip_record (AdvanceRaw # w) = skip_record w"
| "skip_record (LowerHeight # w) = skip_record w"
| "skip_record (LowerEpoch # w) = skip_record w"
| "skip_record (BracketFlag img # w) = w"

text \<open>Identify the unchanged suffix of saved openers.\<close>
definition older_code where
 "older_code w = skip_record (skip_record (skip_record w))"

text \<open>Read a chosen opening record as a singleton list, using an empty list if it is
  absent.\<close>
definition one_opener where
 "one_opener xs i w = (case read_one_bracket xs i w of None \<Rightarrow> [] | Some b \<Rightarrow> [b])"

text \<open>Expose only the scanner fields needed for the next decision.\<close>
definition front_scan :: "glyphs \<Rightarrow> compact_scanner \<Rightarrow> scanner" where
 "front_scan xs z = (case z of (c,ps,w) \<Rightarrow>
    case read_one_bracket xs 0 w of None \<Rightarrow> Scan [] c ps 0 [] 0
    | Some (Bracket ys h img e) \<Rightarrow>
       Scan ys c ps h (one_opener xs (Suc 0) w @ one_opener xs (Suc (Suc 0)) w) e)"

text \<open>Advance the active portion of a compact scanner.\<close>
definition compact_next :: "tables \<Rightarrow> keys \<Rightarrow> glyphs \<Rightarrow> compact_scanner \<Rightarrow> compact_scanner" where
 "compact_next t ks xs z =
    (let v = advanceI t ks (front_scan xs z)
     in (prior v, pieces v, bracket_code xs v @ older_code (snd (snd z))))"

text \<open>Skip a record while preserving the suffix following it. Used in skip_store.\<close>
lemma skip_prefix [simp]:
 "skip_record (replicate n AdvanceRaw @ w) = skip_record w"
 "skip_record (replicate n LowerHeight @ w) = skip_record w"
 "skip_record (replicate n LowerEpoch @ w) = skip_record w" by (induction n) simp_all

text \<open>Locate the older records in the stored bracket chain. Used in
  compact_next_projection.\<close>
lemma skip_store [simp]:
 "skip_record (store_chain r h e (Bracket ys k img j # bs)) =
   store_chain (length ys) k j bs" by (simp only: store_chain.simps skip_prefix skip_record.simps)

text \<open>Relate joining encoded bracket chains to their shared anchor. Used in
  anchor_splice.\<close>
lemma encode_splice:
 "store_chain r h e (u @ Bracket ys k img j # bs) =
  store_chain r h e (u @ [Bracket ys k img j]) @ store_chain (length ys) k j bs"
proof (induction u arbitrary: r h e)
 case Nil
 then show ?case by simp
next
 case (Cons b u)
 then show ?case by (cases b) simp
qed

text \<open>Recover the visible front of a saved scanner. Used in next_fieldsL.\<close>
lemma read_front_scan:
 assumes "read_brackets xs (bracket_code xs s) = bracket_view s"
 shows "front_scan xs (squash xs s) =
   Scan (suffixI s) (prior s) (pieces s) (heightI s) (take 2 (brackets s)) (epoch s)"
proof -
 have first: "read_one_bracket xs 0 (bracket_code xs s) =
       Some (Bracket (suffixI s) (heightI s) False (epoch s))"
   by (rule read_one_bracket_correct(1)[OF assms])
 have two: "one_opener xs (Suc 0) (bracket_code xs s) @
       one_opener xs (Suc (Suc 0)) (bracket_code xs s) = take 2 (brackets s)"
 proof (cases "brackets s")
  case Nil
  then show ?thesis by (simp add: one_opener_def read_one_bracket_correct(2)[OF assms])
 next
  case (Cons a bs)
  then show ?thesis by (cases bs) (simp_all add: one_opener_def read_one_bracket_correct(2)[OF assms] numeral_2_eq_2)
 qed
 then show ?thesis by (simp add: front_scan_def squash_def first)
qed

section \<open>Locality of the current DSL production\<close>

text \<open>Reattach untouched older records after a local change.\<close>
definition attach_older :: "scanner \<Rightarrow> bracket list \<Rightarrow> scanner" where
 "attach_older s bs =
   Scan (suffixI s) (prior s) (pieces s) (heightI s) (brackets s @ bs) (epoch s)"

text \<open>Maintain the reference point for relative bracket positions.\<close>
definition keep_anchor where
 "keep_anchor b bs z v = (v = attach_older z bs \<and> (\<exists>u. brackets z = u @ [b]))"

text \<open>Track the anchor as the scanner consumes input. Used in compact_next_projection.\<close>
lemma advance_anchor:
 "keep_anchor b bs
    (advanceI t ks (Scan ys d ps h [a,b] e))
    (advanceI t ks (Scan ys d ps h (a#b#bs) e))"
proof -
 let ?s = "Scan ys d ps h [a,b] e"
 let ?v = "Scan ys d ps h (a#b#bs) e"
 have stay: "keep_anchor b bs ?s ?v"
   by (simp add: keep_anchor_def attach_older_def; rule exI[where x="[a]"]; simp)
 have push: "keep_anchor b bs (pushPiece ?s p c rs) (pushPiece ?v p c rs)" for p c rs
   by (simp add: keep_anchor_def attach_older_def pushPiece_def; rule exI[where x="[a]"]; simp)
 have opener_step: "keep_anchor b bs (openBracket ?s img rs) (openBracket ?v img rs)" for img rs
   by (simp add: keep_anchor_def attach_older_def openBracket_def Let_def;
       rule exI[where x="[Bracket rs h img e,a]"]; simp)
 have closer_step: "keep_anchor b bs (closeBracket t ks ?s cs) (closeBracket t ks ?v cs)" for cs
   by (cases a) (auto simp: closeBracket_def keep_anchor_def attach_older_def Let_def
                    split: option.splits prod.splits)
 have plain: "keep_anchor b bs (plainStep ?s c cs) (plainStep ?v c cs)" for c cs
   by (simp add: plainStep_def Let_def push)
 have marker: "keep_anchor b bs (markerStep t ?s c cs) (markerStep t ?v c cs)" for c cs
   by (simp add: markerStep_def Let_def push)
 have space: "keep_anchor b bs (spaceStep ?s cs) (spaceStep ?v cs)" for cs
   by (simp add: spaceStep_def Let_def push split: if_splits)
 have code_arm: "keep_anchor b bs (codeStep ?s cs) (codeStep ?v cs)" for cs
   by (simp add: codeStep_def Let_def push split: option.splits prod.splits)
 have angle: "keep_anchor b bs (angleStep ?s cs) (angleStep ?v cs)" for cs
   by (simp add: angleStep_def Let_def push plain split: option.splits prod.splits)
 have entity_branch:
   "keep_anchor b bs
     (case entity t cs of None \<Rightarrow> plainStep ?s c cs | Some (v,rs) \<Rightarrow> emitI ?s (Plain v) 59 rs)
     (case entity t cs of None \<Rightarrow> plainStep ?v c cs | Some (v,rs) \<Rightarrow> emitI ?v (Plain v) 59 rs)" for c cs
   by (simp add: plain push split: option.splits prod.splits)
 have next_arm: "keep_anchor b bs (nextInline t ks ?s c cs) (nextInline t ks ?v c cs)" for c cs
   by (simp add: nextInline_def push entity_branch opener_step closer_step plain marker space code_arm angle split: if_splits)
 show ?thesis
 proof (cases ys)
  case Nil
  then show ?thesis using stay by (simp add: advanceI_def)
 next
  case (Cons c cs)
  then show ?thesis using next_arm[of c cs] by (simp add: advanceI_def)
 qed
qed

text \<open>Preserve the coordinates of older openers when splicing the new front. Used in
  compact_next_projection.\<close>
lemma anchor_splice:
 assumes "keep_anchor (Bracket zs k img j) bs z v"
 shows "(prior z, pieces z, bracket_code xs z @ store_chain (length zs) k j bs) = squash xs v"
proof -
 obtain u where vv: "v = attach_older z bs" and b: "brackets z = u @ [Bracket zs k img j]"
    using assms unfolding keep_anchor_def by blast
 let ?head = "Bracket (suffixI z) (heightI z) False (epoch z)"
 have p: "bracket_view z = (?head#u) @ [Bracket zs k img j]" by (simp add: b)
 have q: "bracket_view v = (?head#u) @ Bracket zs k img j # bs" by (simp add: vv attach_older_def b)
 have code_eq: "bracket_code xs v = bracket_code xs z @ store_chain (length zs) k j bs"
    unfolding bracket_code_def by (subst q, subst p, rule encode_splice)
 show ?thesis using code_eq by (simp add: squash_def vv attach_older_def)
qed

text \<open>Project the result of a compact step onto the visible scanner data. Used in
  front_scannerW.\<close>
lemma compact_next_projection:
 assumes good: "read_brackets xs (bracket_code xs s) = bracket_view s"
 shows "compact_next t ks xs (squash xs s) = squash xs (advanceI t ks s)"
proof -
 have front: "front_scan xs (squash xs s) =
   Scan (suffixI s) (prior s) (pieces s) (heightI s) (take 2 (brackets s)) (epoch s)"
   by (rule read_front_scan[OF good])
 obtain ys d ps h old e where s: "s = Scan ys d ps h old e" by (cases s) simp
 have short: "compact_next t ks xs (squash xs s) = squash xs (advanceI t ks s)"
   if len: "take 2 old = old" and tail: "older_code (bracket_code xs s) = []"
 proof -
  have f: "front_scan xs (squash xs s) = s" using front by (simp add: s len)
  have t0: "older_code (snd (snd (squash xs s))) = []" using tail by (simp add: squash_def)
  show ?thesis by (simp only: compact_next_def Let_def f t0 append_Nil, simp add: squash_def)
 qed
 show ?thesis
 proof (cases old)
  case Nil
  show ?thesis by (rule short) (simp_all add: s Nil older_code_def bracket_code_def)
 next
  case (Cons a rest)
  note old = Cons
  show ?thesis
  proof (cases rest)
   case Nil
   show ?thesis
   proof (rule short)
    show "take 2 old = old" by (simp add: old Nil numeral_2_eq_2)
    show "older_code (bracket_code xs s) = []" by (cases a) (simp_all add: s old Nil older_code_def bracket_code_def)
   qed
  next
   case (Cons b bs)
   obtain zs k img j where b: "b = Bracket zs k img j" by (cases b) simp
   let ?z = "Scan ys d ps h [a,b] e"
   have f: "front_scan xs (squash xs s) = ?z" using front by (simp add: s old Cons numeral_2_eq_2)
   have t0: "older_code (snd (snd (squash xs s))) = store_chain (length zs) k j bs"
   proof -
    have q: "older_code (bracket_code xs s) = store_chain (length zs) k j bs"
     unfolding older_code_def bracket_code_def s old Cons b
     by (cases a) (simp only: scanner.sel skip_store)
    then show ?thesis by (simp add: squash_def)
   qed
   have h: "keep_anchor (Bracket zs k img j) bs (advanceI t ks ?z) (advanceI t ks s)"
      unfolding s old Cons b by (rule advance_anchor)
   show ?thesis unfolding compact_next_def Let_def f t0 by (rule anchor_splice[OF h])
  qed
 qed
qed

text \<open>Match a compact update to the corresponding ordinary scanner update. Used in
  word_step_simulation.\<close>
theorem compact_next_correct:
 assumes "i \<le> length xs" "s = scanned t ks xs i"
 shows "compact_next t ks xs (squash xs s) = squash xs (advanceI t ks s)"
 by (rule compact_next_projection, rule scanner_bracket_bound(1)[OF nextInline_suffix assms])

text \<open>Iterate compact transitions over the inline input.\<close>
primrec compact_scan :: "nat \<Rightarrow> tables \<Rightarrow> keys \<Rightarrow> glyphs \<Rightarrow> compact_scanner" where
 "compact_scan 0 t ks xs = squash xs (Scan xs lf [] 0 [] 0)"
| "compact_scan (Suc i) t ks xs = compact_next t ks xs (compact_scan i t ks xs)"

text \<open>Finish compact scanning to obtain the inline nodes of a leaf.\<close>
definition compact_inlines where
 "compact_inlines t ks xs = resolveRuns (fst (snd (compact_scan (length xs) t ks xs)))"

section \<open>Reading a scanner tape without expanding its bracket stack\<close>

text \<open>Lay out the scanner fields as a single word.\<close>
definition scan_word :: "compact_scanner \<Rightarrow> scanner_cell list" where
 "scan_word z = Inl (fst z) #
   map Inr (map Inl (snd (snd z)) @ map Inr (enc_stack (fst (snd z))))"

text \<open>Relate the compact scanner representation to the serialized word. The simplifier
  applies this rule automatically.\<close>
lemma squash_word [simp]: "scan_word (squash xs s) = enc_scanner xs s"
 by (simp add: squash_def scan_word_def enc_scanner_def)

text \<open>Separate stored scanner fields before reconstructing their values.\<close>
fun unpack_scan_fields ::
 "scanner_cell \<Rightarrow> bracket_cell list \<times> span_cell list \<Rightarrow> bracket_cell list \<times> span_cell list" where
 "unpack_scan_fields (Inr (Inl c)) (w,y) = (c#w,y)"
| "unpack_scan_fields (Inr (Inr c)) (w,y) = (w,c#y)"
| "unpack_scan_fields (Inl _) z = z"

text \<open>Rebuild the pending pieces from encoded span cells.\<close>
definition read_stack :: "span_cell list \<Rightarrow> stack" where
 "read_stack w = (case fold act_span w [] of [StackValue ps] \<Rightarrow> ps | _ \<Rightarrow> [])"

text \<open>Recover an inline scanner relative to the supplied source.\<close>
fun unpack_scan :: "scanner_cell list \<Rightarrow> compact_scanner" where
 "unpack_scan (Inl c#w) = (case foldr unpack_scan_fields w ([],[]) of
      (bs,vs) \<Rightarrow> (c,read_stack vs,bs))"
| "unpack_scan _ = (lf,[],[])"

text \<open>Reconstruct the original pending pieces from their stored field. Used in
  unpack_scan_inverse.\<close>
lemma unpack_pieces:
 "foldr unpack_scan_fields (map Inr (map Inr ys)) ([],[]) = ([],ys)" by (induction ys) simp_all

text \<open>Reconstruct saved brackets relative to their shared source. Used in
  unpack_scan_inverse.\<close>
lemma unpack_brackets:
 "foldr unpack_scan_fields (map Inr (map Inl xs)) ([],ys) = (xs,ys)" by (induction xs) simp_all

text \<open>Recover the original scanner after packing and unpacking. Used in next_fieldsL.\<close>
lemma unpack_scan_inverse:
 assumes "\<forall>p\<in>set (pieces s). run_canonical p"
 shows "unpack_scan (enc_scanner xs s) = squash xs s"
 unfolding enc_scanner_def squash_def
 by (simp only: unpack_scan.simps map_append foldr_append unpack_pieces unpack_brackets
       prod.case read_stack_def enc_stack_inverse[OF assms] list.case span_value.case)

end
