theory Event_Decode
imports Ref_Decode Block_Word
begin

section \<open>Decoding scalar fields\<close>

text \<open>Read from the right. The terminator starts an empty field, and
each preceding scalar extends that field. An unexpected continuation
discards the malformed suffix. The left-inverse law concerns encoded words.\<close>

fun readField :: "(tagB + nat option) \<Rightarrow> glyphs event list \<Rightarrow> glyphs event list" where
 "readField (Inl tag) es = Inl tag # es"
| "readField (Inr None) es = Inr [] # es"
| "readField (Inr (Some c)) es =
    (case es of Inr xs # rest \<Rightarrow> Inr (c#xs) # rest | _ \<Rightarrow> [])"

definition unpack_events :: "(tagB + nat option) list \<Rightarrow> glyphs event list" where
 "unpack_events xs = foldr readField xs []"

lemma readField_run:
 "foldr readField (map (\<lambda>c. Inr (Some c)) xs) (Inr [] # es) = Inr xs # es"
 by (induction xs) simp_all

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

datatype 'a eventFrame =
   ArgF 'a
 | NodeF "'a blockNode"
 | FieldsF "'a blockNode list" "'a blockNode list list" glyphs

abbreviation charsF where "charsF xs \<equiv> FieldsF [] [] xs"
abbreviation blocksF where "blocksF bs \<equiv> FieldsF bs [] []"
abbreviation itemsF where "itemsF bss \<equiv> FieldsF [] bss []"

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

definition unstream :: "'a event list \<Rightarrow> 'a blockNode list" where
 "unstream es = (case foldr readEvent es [] of [FieldsF bs _ _] \<Rightarrow> bs | _ \<Rightarrow> [])"

lemma textB_read:
 "foldr readEvent (textB xs) s = charsF xs # s"
 unfolding textB_def by (induction xs) simp_all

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

theorem unstream_streamB [simp]: "unstream (streamB bs) = bs"
proof -
 have h: "foldr readEvent (chunks (map events bs)) [] = [blocksF bs]"
   by (rule chunks_read) (rule events_read)
 show ?thesis by (simp add: unstream_def streamB_def h)
qed

definition unpack_blocks :: "(tagB + nat option) list \<Rightarrow> block list" where
 "unpack_blocks xs = unstream (unpack_events xs)"

theorem unpack_pack_blocks [simp]: "unpack_blocks (pack_blocks bs) = bs"
 by (simp add: unpack_blocks_def pack_blocks_def)

end
