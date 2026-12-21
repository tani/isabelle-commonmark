theory Word_Machine
imports Space_Analysis Block_Encoding Document_Machine
begin

text \<open>Decode saved fields and simulate the document machine on words. The resulting
  transition is the interface that the tree programs implement.\<close>

section \<open>Reading the ordered definition tape\<close>

text \<open>Accumulate the fields of a reference entry while reading its word.\<close>
fun collect_ref :: "nat option \<Rightarrow> glyphs list \<Rightarrow> glyphs list" where
 "collect_ref None ys = []#ys"
| "collect_ref (Some c) [] = []"
| "collect_ref (Some c) (x#xs) = (c#x)#xs"

text \<open>Group decoded fields into label, destination and title triples.\<close>
fun triples :: "glyphs list \<Rightarrow> tape" where
 "triples (k#u#v#fs) = (k,u,v)#triples fs"
| "triples _ = []"

text \<open>Reconstruct the ordered reference table from its stored word.\<close>
definition unpack_refs :: "nat option list \<Rightarrow> tape" where
 "unpack_refs w = triples (foldr collect_ref w [])"

text \<open>Read one delimited reference field into the accumulator. The simplifier applies
  this rule automatically.\<close>
lemma collect_ref_field [simp]:
 "foldr collect_ref (ref_field xs) ys = xs#ys"
 unfolding ref_field_def by (induction xs) simp_all

text \<open>Reconstruct the complete ordered reference table after encoding. Used in
  compiled_correctH.\<close>
lemma unpack_encode_refs [simp]: "unpack_refs (encode_refs ds) = ds"
 unfolding unpack_refs_def by (induction ds) (auto simp: split_paired_all)

section \<open>Decoding scalar fields\<close>

text \<open>Read from the right. The terminator starts an empty field, and
each preceding scalar extends that field. An unexpected continuation
discards the malformed suffix. The left-inverse law concerns encoded words.\<close>

text \<open>Read one delimited field and leave the remaining word for the caller.\<close>
fun readField :: "(tagB + nat option) \<Rightarrow> glyphs event list \<Rightarrow> glyphs event list" where
 "readField (Inl tag) es = Inl tag # es"
| "readField (Inr None) es = Inr [] # es"
| "readField (Inr (Some c)) es =
    (case es of Inr xs # rest \<Rightarrow> Inr (c#xs) # rest | _ \<Rightarrow> [])"

text \<open>Separate the packed block events into their structural and text fields.\<close>
definition unpack_events :: "(tagB + nat option) list \<Rightarrow> glyphs event list" where
 "unpack_events xs = foldr readField xs []"

text \<open>Read a text field while retaining the following events. Used in unpack_pack_events.\<close>
lemma readField_run:
 "foldr readField (map (\<lambda>c. Inr (Some c)) xs) (Inr [] # es) = Inr xs # es"
 by (induction xs) simp_all

text \<open>Recover the event sequence from the packed word. The simplifier applies this rule
  automatically.\<close>
theorem unpack_pack_events [simp]:
 "unpack_events (pack_events es) = es"
 unfolding unpack_events_def
 by (induction es rule: pack_events.induct) (simp_all add: foldr_append readField_run)

section \<open>Decoding nested blocks and list boundaries\<close>

text \<open>The same empty frame terminates a string, a sequence of blocks
or a sequence of list items. The enclosing event determines which field
to read. Each frame contains at most one nonempty field on encoded words.
The payload type is polymorphic so the decoder also reconstructs forests
whose paragraphs and headings have already been analyzed.\<close>

text \<open>Describe the unfinished contexts needed to decode a nested block stream.\<close>
datatype 'a eventFrame =
   ArgF 'a
 | NodeF "'a blockNode"
 | FieldsF "'a blockNode list" "'a blockNode list list" glyphs

text \<open>Extract accumulated text from a reconstruction frame.\<close>
abbreviation charsF where "charsF xs \<equiv> FieldsF [] [] xs"

text \<open>Extract a completed block sequence from a frame.\<close>
abbreviation blocksF where "blocksF bs \<equiv> FieldsF bs [] []"

text \<open>Extract the items accumulated for a list.\<close>
abbreviation itemsF where "itemsF bss \<equiv> FieldsF [] bss []"

text \<open>Apply the next block event to the stack of pending frames.\<close>
fun readEvent :: "'a event \<Rightarrow> 'a eventFrame list \<Rightarrow> 'a eventFrame list" where
 "readEvent (Inr x) s = ArgF x # s"
| "readEvent (Inl EndT) s = FieldsF [] [] [] # s"
| "readEvent (Inl MoreT) s =
    (case s of NodeF b # FieldsF bs _ _ # rest \<Rightarrow> blocksF (b#bs) # rest
       | FieldsF bs _ _ # FieldsF _ bss _ # rest \<Rightarrow> itemsF (bs#bss) # rest
       | _ \<Rightarrow> [])"
| "readEvent (Inl (LetterT c)) s =
    (case s of FieldsF _ _ xs # rest \<Rightarrow> charsF (c#xs) # rest | _ \<Rightarrow> [])"
| "readEvent (Inl ParaT) s =
    (case s of ArgF x # rest \<Rightarrow> NodeF (Paragraph x) # rest | _ \<Rightarrow> [])"
| "readEvent (Inl (HeadT k)) s =
    (case s of ArgF x # rest \<Rightarrow> NodeF (Header k x) # rest | _ \<Rightarrow> [])"
| "readEvent (Inl RuleT) s = NodeF Thematic # s"
| "readEvent (Inl CodeT) s =
    (case s of FieldsF _ _ i # FieldsF _ _ xs # rest \<Rightarrow> NodeF (CodeBlock i xs) # rest
       | _ \<Rightarrow> [])"
| "readEvent (Inl RawT) s =
    (case s of FieldsF _ _ xs # rest \<Rightarrow> NodeF (RawBlock xs) # rest | _ \<Rightarrow> [])"
| "readEvent (Inl QuoteT) s =
    (case s of FieldsF bs _ _ # rest \<Rightarrow> NodeF (Quote bs) # rest | _ \<Rightarrow> [])"
| "readEvent (Inl (ListT k tight)) s =
    (case s of FieldsF _ bss _ # rest \<Rightarrow> NodeF (Listing k tight bss) # rest
       | _ \<Rightarrow> [])"

text \<open>Rebuild a block forest by interpreting structural events.\<close>
definition unstream :: "'a event list \<Rightarrow> 'a blockNode list" where
 "unstream es = (case foldr readEvent es [] of [FieldsF bs _ _] \<Rightarrow> bs | _ \<Rightarrow> [])"

text \<open>Decode the text case of a block event. Used in events_read.\<close>
lemma textB_read:
 "foldr readEvent (textB xs) s = charsF xs # s"
 unfolding textB_def by (induction xs) simp_all

text \<open>Preserve chunk boundaries while reading nested events. Used in items_read.\<close>
lemma chunks_read:
 assumes h: "\<And>b z. b\<in>set bs \<Longrightarrow> foldr readEvent (events b) z = NodeF b # z"
 shows "foldr readEvent (chunks (map events bs)) s = blocksF bs # s"
 using h
proof (induction bs)
 case Nil
 then show ?case by simp
next
 case (Cons b bs)
 have p: "foldr readEvent (events b) z = NodeF b # z" for z by (rule Cons.prems) simp
 have q: "foldr readEvent (chunks (map events bs)) s = blocksF bs # s"
   by (rule Cons.IH) (auto intro: Cons.prems)
 show ?case by (simp add: foldr_append p q)
qed

text \<open>Reassemble a sequence of list items on the frame stack. Used in events_read.\<close>
lemma items_read:
 assumes h: "\<And>bs b z. bs\<in>set bss \<Longrightarrow> b\<in>set bs \<Longrightarrow>
    foldr readEvent (events b) z = NodeF b # z"
 shows "foldr readEvent (chunks (map chunks (map (map events) bss))) s = itemsF bss # s"
 using h
proof (induction bss)
 case Nil
 then show ?case by simp
next
 case (Cons bs bss)
 have p: "foldr readEvent (chunks (map events bs)) z = blocksF bs # z" for z
   by (rule chunks_read) (auto intro: Cons.prems)
 have q: "foldr readEvent (chunks (map chunks (map (map events) bss))) s = itemsF bss # s"
   by (rule Cons.IH) (auto intro: Cons.prems)
 show ?case by (simp add: foldr_append p q del: map_map)
qed

text \<open>Recover the original block from its structural events. Used in unstream_streamB.\<close>
lemma events_read:
 "foldr readEvent (events b) s = NodeF b # s"
proof (induction b arbitrary: s)
 case (Quote bs)
 have h: "foldr readEvent (chunks (map events bs)) s = blocksF bs # s"
   by (rule chunks_read) (auto intro: Quote.IH)
 show ?case by (simp add: h)
next
 case (Listing k tight bss)
 have h: "foldr readEvent (chunks (map chunks (map (map events) bss))) s = itemsF bss # s"
   by (rule items_read) (auto intro: Listing.IH)
 show ?case by (simp add: h del: map_map)
qed (simp_all add: foldr_append textB_read)

text \<open>Reconstruct the original forest by interpreting its stream. Used in
  decode_encode_doc.\<close>
theorem unstream_streamB [simp]: "unstream (streamB bs) = bs"
proof -
 have h: "foldr readEvent (chunks (map events bs)) [] = [blocksF bs]"
   by (rule chunks_read) (rule events_read)
 show ?thesis by (simp add: unstream_def streamB_def h)
qed

text \<open>Recover a forest from its packed word.\<close>
definition unpack_blocks :: "(tagB + nat option) list \<Rightarrow> block list" where
 "unpack_blocks xs = unstream (unpack_events xs)"

text \<open>Combine unpacking and structural reconstruction for stored blocks. The simplifier
  applies this rule automatically.\<close>
theorem unpack_pack_blocks [simp]: "unpack_blocks (pack_blocks bs) = bs"
 by (simp add: unpack_blocks_def pack_blocks_def)

section \<open>Executable recovery of the entire block configuration\<close>

text \<open>Readers return the previously unread suffix of the word together
with the value just consumed. The inverse laws allow arbitrary following
fields. Only encodings produced by the machine are used in the simulation.
Other words have total default interpretations.\<close>

text \<open>Collect one block field in an accumulator up to its boundary.\<close>
primrec read_field_acc :: "bword \<Rightarrow> (bcell \<Rightarrow> 'a) \<Rightarrow> 'a list
                            \<Rightarrow> 'a list \<times> bword" where
 "read_field_acc [] f acc = (rev acc,[])"
| "read_field_acc (z#zs) f acc =
    (case z of None \<Rightarrow> (rev acc,zs) | Some c \<Rightarrow> read_field_acc zs f (f c#acc))"

text \<open>Read the next field of a serialized block state.\<close>
definition read_fieldB where "read_fieldB f w = read_field_acc w f []"

text \<open>Read a framed block field without consuming the next field. Used in
  read_glyph_field.\<close>
lemma read_field_prefix:
 assumes inv: "\<And>x. f (g x) = x"
 shows "read_fieldB f (fieldB g xs @ rest) = (xs,rest)"
proof -
 have aux: "read_field_acc (fieldB g xs @ rest) f acc = (rev acc @ xs,rest)" for acc
   unfolding fieldB_def by (induction xs arbitrary: acc) (simp_all add: inv)
 show ?thesis by (simp add: read_fieldB_def aux)
qed

text \<open>Select the character carried by a glyph cell.\<close>
definition get_glyph where "get_glyph c = (case c of GlyphC x \<Rightarrow> x | _ \<Rightarrow> 0)"

text \<open>Select the block data carried by a stored cell.\<close>
definition get_block where "get_block c = (case c of BlockC x \<Rightarrow> x | _ \<Rightarrow> Inr None)"

text \<open>Select the reference data carried by a stored cell.\<close>
definition get_ref where "get_ref c = (case c of DataC x \<Rightarrow> x | _ \<Rightarrow> None)"

text \<open>Decode a field of literal characters. The simplifier applies this rule
  automatically.\<close>
lemma read_glyph_field [simp]:
 "read_fieldB get_glyph (fieldB GlyphC xs @ rest) = (xs,rest)"
 by (rule read_field_prefix) (simp add: get_glyph_def)

text \<open>Decode a field of packed block data. The simplifier applies this rule
  automatically.\<close>
lemma read_block_field [simp]:
 "read_fieldB get_block (fieldB BlockC xs @ rest) = (xs,rest)"
 by (rule read_field_prefix) (simp add: get_block_def)

text \<open>Decode a field of reference data. The simplifier applies this rule automatically.\<close>
lemma read_ref_field [simp]:
 "read_fieldB get_ref (fieldB DataC xs @ rest) = (xs,rest)"
 by (rule read_field_prefix) (simp add: get_ref_def)

text \<open>Count a unary field while retaining the unconsumed suffix.\<close>
primrec read_unary_acc :: "bword \<Rightarrow> nat \<Rightarrow> nat \<times> bword" where
 "read_unary_acc [] k = (k,[])"
| "read_unary_acc (z#zs) k =
   (case z of None \<Rightarrow> (k,zs) | Some c \<Rightarrow> read_unary_acc zs (Suc k))"

text \<open>Count a unary prefix and leave the following code intact. The simplifier applies
  this rule automatically.\<close>
lemma read_unary_prefix [simp]:
 "read_unary_acc (unaryB n @ rest) k = (n+k,rest)"
 unfolding unaryB_def by (induction n arbitrary: k) simp_all

text \<open>Recover a line and its absolute column from a word.\<close>
definition read_lineB :: "bword \<Rightarrow> line option \<times> bword" where
 "read_lineB w =
    (case w of Some DotC#zs \<Rightarrow>
       (let (n,u) = read_unary_acc zs 0;
            (xs,v) = read_fieldB get_glyph u
        in (Some (Line n xs),v))
     | _ \<Rightarrow> (None,tl w))"

text \<open>Check the empty input case of the line decoder. The simplifier applies this rule
  automatically.\<close>
lemma read_line_empty [simp]: "read_lineB (None#rest) = (None,rest)" by (simp add: read_lineB_def)

text \<open>Recover a stored line together with the unread suffix. The simplifier applies this
  rule automatically.\<close>
lemma read_line_prefix [simp]:
 "read_lineB (line_code fl @ rest) = (fl,rest)"
proof (cases fl)
 case None
 then show ?thesis by (simp add: read_lineB_def)
next
 case (Some l)
 then show ?thesis by (cases l) (simp add: read_lineB_def)
qed

section \<open>Suspended siblings and their pending lists\<close>

text \<open>Combine completed blocks, pending items and flags into sibling state.\<close>
definition restore_siblings :: "(nat option \<times> bool \<times> bool \<times> bool)
                               \<Rightarrow> block list \<Rightarrow> siblings" where
 "restore_siblings f bs = (case f of (marker,seen,sep,wasGap) \<Rightarrow>
    (case (marker,bs) of (Some d,Listing k tight items#xs) \<Rightarrow>
           Siblings xs (Some (Batch d k tight (rev items))) seen sep wasGap
     | _ \<Rightarrow> Siblings bs None seen sep wasGap))"

text \<open>Reconstruct the sibling state from its flushed blocks and saved metadata. The
  simplifier applies this rule automatically.\<close>
lemma restore_siblings_flush [simp]: "restore_siblings (flagsB s) (flushB s) = s"
proof (cases s)
 case (Siblings ds p seen sep wasGap)
 show ?thesis
 proof (cases p)
  case None
  with Siblings show ?thesis by (simp add: restore_siblings_def flagsB_def flushB_def)
 next
  case (Some a)
  with Siblings show ?thesis by (cases a) (simp add: restore_siblings_def flagsB_def flushB_def)
 qed
qed

text \<open>Read the fields that describe one sibling sequence.\<close>
definition read_siblingsB :: "bword \<Rightarrow> siblings \<times> bword" where
 "read_siblingsB w =
   (case w of Some (FlagC f)#zs \<Rightarrow>
     (let (bs,u) = read_fieldB get_block zs in (restore_siblings f (unpack_blocks bs),u))
    | _ \<Rightarrow> (emptyB,[]))"

text \<open>Read a sibling record at the beginning of a longer word. The simplifier applies
  this rule automatically.\<close>
lemma read_siblings_prefix [simp]:
 "read_siblingsB (siblings_code s @ rest) = (s,rest)"
 by (simp add: read_siblingsB_def siblings_code_def)

section \<open>Rows and stack frames\<close>

text \<open>The outer loops take at most the length of their input word:
every row and every frame begins with a dedicated cell. Their accumulators
hold only the values already decoded.\<close>

text \<open>Accumulate rows while reading the remaining source.\<close>
primrec read_rows_acc :: "nat \<Rightarrow> bword \<Rightarrow> linesCM \<Rightarrow> linesCM \<times> bword" where
 "read_rows_acc 0 w acc = (rev acc,tl w)"
| "read_rows_acc (Suc n) w acc =
    (case w of Some DotC#zs \<Rightarrow>
       (let (x,u) = read_fieldB get_glyph zs in read_rows_acc n u (x#acc))
     | _ \<Rightarrow> (rev acc,tl w))"

text \<open>Recover a sequence of rows from the front of the word. Used in read_rows_code.\<close>
lemma read_rows_prefix:
 assumes "length rows \<le> n"
 shows "read_rows_acc n (rows_code rows @ rest) acc = (rev acc @ rows,rest)"
 using assms
proof (induction rows arbitrary: n acc)
 case Nil
 show ?case by (cases n) simp_all
next
 case (Cons x xs)
 obtain m where m: "n = Suc m" using Cons.prems by (cases n) auto
 have le: "length xs \<le> m" using Cons.prems m by simp
 show ?case by (simp add: m Cons.IH[OF le])
qed

text \<open>Show that each stored row supplies enough cells for a decoding step. Used in
  read_rows_code.\<close>
lemma rows_min_size: "length rows \<le> length (rows_code rows)" by (induction rows) simp_all

text \<open>Recover the sequence of unread physical rows.\<close>
definition read_rowsB where "read_rowsB w = read_rows_acc (length w) w []"

text \<open>Decode all rows using the word length as fuel. The simplifier applies this rule
  automatically.\<close>
lemma read_rows_code [simp]:
 "read_rowsB (rows_code rows @ rest) = (rows,rest)"
proof -
 have le: "length rows \<le> length (rows_code rows @ rest)"
    using rows_min_size[of rows] by simp
 show ?thesis unfolding read_rowsB_def by (subst read_rows_prefix[OF le]) simp
qed

text \<open>Reassemble the sibling state, reference tape and source of a cursor.\<close>
definition read_cursorB :: "bword \<Rightarrow> cursorB \<times> bword" where
 "read_cursorB w =
    (let (s,u) = read_siblingsB w;
         (ds,v) = read_fieldB get_ref u;
         (rows,z) = read_rowsB v
     in (Cursor s (unpack_refs ds) rows,z))"

text \<open>Restore the cursor and leave the following fields available. The simplifier applies
  this rule automatically.\<close>
lemma read_cursor_prefix [simp]: "read_cursorB (cursor_code c @ rest) = (c,rest)"
 by (cases c) (simp add: read_cursorB_def)

text \<open>Collect saved parent frames while reading the return stack.\<close>
primrec read_slots_acc :: "nat \<Rightarrow> bword \<Rightarrow> block_slot list \<Rightarrow> block_slot list" where
 "read_slots_acc 0 w acc = rev acc"
| "read_slots_acc (Suc n) w acc =
   (case w of
      Some (RetC None)#zs \<Rightarrow> read_slots_acc n zs (Spent#acc)
    | Some (RetC (Some r))#zs \<Rightarrow>
       (let (s,u) = read_siblingsB zs in read_slots_acc n u (Saved r s#acc))
    | _ \<Rightarrow> rev acc)"

text \<open>Read the saved parent records from the front of a word. Used in read_slots_code.\<close>
lemma read_slots_prefix:
 assumes "length ks \<le> n"
 shows "read_slots_acc n (slots_code ks @ rest) acc = rev acc @ ks"
 using assms
proof (induction ks arbitrary: n acc)
 case Nil
 show ?case by (cases n) simp_all
next
 case (Cons k ks)
 obtain m where m: "n = Suc m" using Cons.prems by (cases n) auto
 have le: "length ks \<le> m" using Cons.prems m by simp
 show ?case by (cases k) (simp_all add: m Cons.IH[OF le])
qed

text \<open>Relate the number of saved slots to the available decoding fuel. Used in
  read_slots_code.\<close>
lemma slots_min_size: "length ks \<le> length (slots_code ks)"
proof (induction ks)
 case Nil
 then show ?case by simp
next
 case (Cons k ks)
 then show ?case by (cases k) simp_all
qed

text \<open>Rebuild the suspended calls from their stored fields.\<close>
definition read_slotsB where "read_slotsB w = read_slots_acc (length w) w []"

text \<open>Decode a whole return stack using its encoded length. The simplifier applies this
  rule automatically.\<close>
lemma read_slots_code [simp]: "read_slotsB (slots_code ks @ rest) = ks"
proof -
 have le: "length ks \<le> length (slots_code ks @ rest)"
   using slots_min_size[of ks] by simp
 show ?thesis unfolding read_slotsB_def by (subst read_slots_prefix[OF le]) simp
qed

section \<open>Block machine inverse\<close>

text \<open>Restore the complete block machine from its mode and stored components.\<close>
definition unpack_machine :: "bword \<Rightarrow> block_machine" where
 "unpack_machine w =
    (case w of Some (ModeC mode)#zs \<Rightarrow>
      (let (n,u) = read_unary_acc zs 0;
           (fl,v) = read_lineB u;
           (c,z) = read_cursorB v;
           ks = read_slotsB z
       in case mode of None \<Rightarrow> YieldB n c ks | Some e \<Rightarrow> InvokeB n fl e c ks)
     | _ \<Rightarrow> YieldB 0 (Cursor emptyB [] []) [])"

text \<open>Restore the block machine from its saved code for the next encoded transition. The
  simplifier applies this rule automatically.\<close>
theorem unpack_machine_code [simp]: "unpack_machine (machine_code s) = s"
 by (cases s) (simp_all add: machine_code_def unpack_machine_def Let_def)

section \<open>Reconstructing a document from the emitted word\<close>

text \<open>Collect intermediate fields while decoding a document.\<close>
type_synonym decoded_fields = "nat option list \<times> span_cell list event list"

text \<open>Interpret a document cell in the partially reconstructed output.\<close>
fun collect_syntax :: "syntax_cell \<Rightarrow> decoded_fields \<Rightarrow> decoded_fields" where
 "collect_syntax (Inl c) (ds,es) = (c#ds,es)"
| "collect_syntax (Inr None) z = z"
| "collect_syntax (Inr (Some (Inl d))) (ds,es) = (ds,Inl d#es)"
| "collect_syntax (Inr (Some (Inr None))) (ds,es) = (ds,Inr []#es)"
| "collect_syntax (Inr (Some (Inr (Some c)))) (ds,Inr cs#es) = (ds,Inr (c#cs)#es)"
| "collect_syntax _ z = z"

text \<open>Recover inline nodes from their span representation.\<close>
definition read_nodes :: "span_cell list \<Rightarrow> inline list" where
 "read_nodes w = (case fold act_span w [] of [NodesValue xs] \<Rightarrow> xs | _ \<Rightarrow> [])"

text \<open>Recover definitions and the syntax forest from the document word.\<close>
definition decodeDoc :: "syntax_cell list \<Rightarrow> documentCM" where
 "decodeDoc w = (case foldr collect_syntax w ([],[]) of (ds,es) \<Rightarrow>
      (unpack_refs ds, unstream (map (onText read_nodes) es)))"

text \<open>Recover serialized inline nodes without disturbing later document fields. The
  simplifier applies this rule automatically.\<close>
lemma read_nodes_inverse [simp]: "read_nodes (enc_nodes xs) = xs"
 by (simp add: read_nodes_def enc_nodes_inverse)

text \<open>Decode the reference prefix of a document. Used in compiled_correctH.\<close>
lemma refs_read:
 "foldr collect_syntax (writeRefs ds) ([],es) = (encode_refs ds,es)"
proof -
 have "foldr collect_syntax (map Inl w) ([],es) = (w,es)" for w
   by (induction w) simp_all
 then show ?thesis by (simp add: writeRefs_def)
qed

text \<open>Recover the span field associated with a text event. Used in tree_read.\<close>
lemma spans_read:
 "foldr collect_syntax (writeSpans xs) ([],es) = ([],Inr (enc_nodes xs)#es)"
proof -
 have "foldr collect_syntax (map (\<lambda>c. outSpan (Some c)) w) ([],Inr []#es) = ([],Inr w#es)" for w
   by (induction w) simp_all
 then show ?thesis by (simp add: writeSpans_def)
qed

text \<open>Recover the syntax of a serialized block. Used in compiled_correctH.\<close>
lemma tree_read:
 "foldr collect_syntax (writeTree es) ([],[]) = ([],map (onText enc_nodes) es)"
 by (induction es rule: writeTree.induct) (simp_all add: spans_read)

text \<open>Relate block events to the inline nodes reconstructed by the decoder. Used in
  decode_encode_doc.\<close>
lemma nodes_events_read:
 "map (onText read_nodes) (map (onText enc_nodes) (es :: inline list event list)) = es"
 by (induction es rule: writeTree.induct) simp_all

text \<open>Show that decoding the complete output returns the original document. Used in
  grammar_bits_iff.\<close>
theorem decode_encode_doc [simp]: "decodeDoc (encodeDoc d) = d"
 unfolding decodeDoc_def encodeDoc_def
 by (simp only: foldr_append tree_read refs_read prod.case nodes_events_read
        unpack_encode_refs unstream_streamB prod.collapse)

section \<open>Executing the grammar on its finite-alphabet stores\<close>

text \<open>The block and event cases use the structural readers. The scanner
retains its encoded bracket stack throughout. For a closing bracket, at
most two openers are reconstructed, independently of nesting depth.\<close>

text \<open>Lift a semantic task transition to a saved representation.\<close>
abbreviation saved_step where
 "saved_step t s \<equiv> map_option (map_prod id saveCM) (stepCM t s)"

text \<open>Execute a document transition directly on encoded storage.\<close>
fun word_step :: "tables \<Rightarrow> storeCM \<Rightarrow> (syntax_cell list \<times> storeCM) option" where
 "word_step t (BlockStore w) = saved_step t (Extracting (unpack_machine w))"
| "word_step t (EventStore d e) = saved_step t (Traversing (unpack_refs d) (unpack_events e))"
| "word_step t (ScannerStore d e xs [] w) =
     Some (writeSpans (resolveRuns (fst (snd (unpack_scan w)))), EventStore d e)"
| "word_step t (ScannerStore d e xs (u#js) w) =
     Some ([], ScannerStore d e xs js
       (scan_word (compact_next t (map fst (unpack_refs d)) xs (unpack_scan w))))"

text \<open>Construct the first encoded store for a given source.\<close>
definition word_start where "word_start xs = saveCM (startCM xs)"

text \<open>Simulate a document step on the saved word with the same emitted fragment. Used in
  word_execution.\<close>
theorem word_step_simulation:
 assumes c: "canonicalCM t s"
 shows "word_step t (saveCM s) = saved_step t s"
proof (cases s)
 case (Extracting v)
 then show ?thesis by simp
next
 case (Traversing ds es)
 then show ?thesis by simp
next
 case (Scanning ds es xs j a)
 obtain i where i: "i \<le> length xs" "a=scanned t (map fst ds) xs i"
   using c unfolding Scanning canonicalCM.simps by (metis add_leD2 order_refl)
 note inv = unpack_scan_inverse[OF scanner_bracket_bound(4)[OF nextInline_suffix i]]
 note step = compact_next_correct[OF i]
 show ?thesis unfolding Scanning
   by (cases j) (simp_all add: inv step, simp add: squash_def)
qed

section \<open>Bounded runs on the words themselves\<close>

text \<open>The encoded word machine produces the same kind of output as the
  document machine.\<close>

text \<open>Describe bounded executions over words with their emitted output.\<close>
inductive word_run ::
  "tables \<Rightarrow> nat \<Rightarrow> storeCM \<Rightarrow> syntax_cell list \<Rightarrow> bool"
  ("_ \<turnstile>\<^sub>W _ : _ \<Down> _" [51, 51, 51, 51] 50)
  for t k where
  halt:
   "validCM t u \<Longrightarrow>
    cellsCM u \<le> k \<Longrightarrow>
    word_step t u = None \<Longrightarrow>
    t \<turnstile>\<^sub>W k : u \<Down> []"
| more:
   "validCM t u \<Longrightarrow>
    cellsCM u \<le> k \<Longrightarrow>
    word_step t u = Some (part,v) \<Longrightarrow>
    t \<turnstile>\<^sub>W k : v \<Down> rest \<Longrightarrow>
    t \<turnstile>\<^sub>W k : u \<Down> (part @ rest)"

text \<open>Lift the step correspondence to a full bounded execution. Used in
  word_machine_correct.\<close>
lemma word_execution:
 "t \<turnstile>\<^sub>D k : s \<Down> y \<Longrightarrow> t \<turnstile>\<^sub>W k : (saveCM s) \<Down> y"
proof (induction rule: runsCM.induct)
 case (finished s)
 then show ?case
   by (intro word_run.halt) (auto simp: fitsCM_def word_step_simulation)
next
 case (move s out q rest)
 have v: "canonicalCM t s" "validCM t (saveCM s)" "cellsCM (saveCM s) \<le> k"
   using move.hyps(1) by (simp_all add: fitsCM_def)
 have step: "word_step t (saveCM s) = Some (out,saveCM q)"
   using word_step_simulation[OF v(1)] move.hyps(2) by simp
 show ?case by (rule word_run.more[OF v(2) v(3) step move.IH])
qed

text \<open>Relate the word machine to the parsed document under the workspace bound. This is
  the contract used by the program construction. Used in builds_document.\<close>
theorem word_machine_correct:
 "t \<turnstile>\<^sub>W (parseK t * Suc (length xs)) : (word_start xs) \<Down> (encodeDoc (parse t xs))"
 unfolding word_start_def by (rule word_execution[OF document_linear_run])

section \<open>Space along actual executions, independent of the cost index\<close>

text \<open>Reachability below has no budget guard. It records exactly the
transition function exported to Scala and the output written so far.\<close>

text \<open>Relate a stored word to a position in the document computation.\<close>
inductive word_at for t where
 start: "word_at t u [] u"
| advance: "word_step t u = Some (part,v) \<Longrightarrow> word_at t v rest z \<Longrightarrow>
      word_at t u (part@rest) z"

text \<open>Keep the remaining run available after an encoded prefix. Used in word_live.\<close>
lemma word_suffix:
 "word_at t s w u \<Longrightarrow> t \<turnstile>\<^sub>W k : s \<Down> y \<Longrightarrow> \<exists>v. y=w@v \<and> t \<turnstile>\<^sub>W k : u \<Down> v"
proof (induction arbitrary: y rule: word_at.induct)
 case start
 then show ?case by simp
next
 case (advance s part q rest r)
 obtain z where z: "y=part@z" "t \<turnstile>\<^sub>W k : q \<Down> z"
   using advance.prems advance.hyps(1) by (cases rule: word_run.cases[OF advance.prems]) auto
 obtain v where "z=rest@v" "t \<turnstile>\<^sub>W k : r \<Down> v" using advance.IH[OF z(2)] by blast
 then show ?case using z(1) by auto
qed

text \<open>Recover the live-state invariant at a reachable word. Used in reachableL_valid.\<close>
theorem word_live:
 assumes p: "word_at t (word_start xs) w u"
 shows "validCM t u" "set w \<subseteq> output_cells t"
       "cellsCM u \<le> parseK t * Suc (length xs)"
       "length w \<le> parseK t * Suc (length xs)"
       "word_step t u = None \<Longrightarrow> decodeDoc w = parse t xs"
proof -
 obtain v where vw: "encodeDoc (parse t xs) = w@v" and
   r: "t \<turnstile>\<^sub>W (parseK t * Suc (length xs)) : u \<Down> v"
   using word_suffix[OF p word_machine_correct] by blast
 show "validCM t u" "cellsCM u \<le> parseK t * Suc (length xs)"
   using r by (cases rule: word_run.cases[OF r], auto)+
 show "set w \<subseteq> output_cells t" "length w \<le> parseK t * Suc (length xs)"
   using output_linear[of t xs] unfolding vw by auto
 assume stop: "word_step t u = None"
 have "v=[]" using stop by (cases rule: word_run.cases[OF r]) auto
 then have "w = encodeDoc (parse t xs)" using vw by simp
 then show "decodeDoc w = parse t xs" by simp
qed

text \<open>Relate a prefix of word execution to the corresponding document prefix. Used in
  reachableL_task.\<close>
lemma word_simulates_prefix:
 assumes a: "word_at t u w v" and r: "t \<turnstile>\<^sub>D k : s \<Down> y" and st: "u=saveCM s"
 shows "\<exists>q. prefixCM t s w q \<and> v=saveCM q"
 using a r st
proof (induction arbitrary: s y rule: word_at.induct)
 case start
 then show ?case by (auto intro: prefixCM.initial)
next
 case (advance u part v rest z)
 have can: "canonicalCM t s" using advance.prems(1)
   by (cases rule: runsCM.cases) (auto simp: fitsCM_def)
 have eq: "saved_step t s = Some (part,v)"
   using word_step_simulation[OF can] advance.hyps(1) advance.prems(2) by simp
 obtain q where q: "stepCM t s = Some (part,q)" "v = saveCM q"
   using eq by (auto split: option.splits prod.splits)
 obtain vs where "t \<turnstile>\<^sub>D k : q \<Down> vs" using q(1)
   by (cases rule: runsCM.cases[OF advance.prems(1)]) auto
 then obtain f where "prefixCM t q rest f" "z=saveCM f" using advance.IH q(2) by blast
 then show ?case by (auto intro: prefixCM.advance[OF q(1)])
qed

text \<open>Export the encoded document machine and reference functions to Scala so tests can
  compare decoded syntax and final HTML.\<close>
export_code word_start word_step cellsCM encodeDoc decodeDoc parse html resolveRefs render
 in Scala module_name BoundedDoc file_prefix "BoundedDoc"

end
