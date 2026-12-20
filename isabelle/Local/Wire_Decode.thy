theory Wire_Decode
imports Wire_Cells
begin

section \<open>Reading the delimited block state\<close>

text \<open>An empty group terminates the rows. Each nonempty row starts
with a dot so that even an empty source line remains distinguishable.
The remaining cells split at return markers, including consecutive
spent slots. No recursive syntax trees need to be expanded here.\<close>

type_synonym packedSiblingsW = "siblingFlagsW \<times> (tagB + nat option) list"
type_synonym packedSlotW = "(return_kind \<times> packedSiblingsW) option"

abbreviation flagAtW where "flagAtW c \<equiv> the (fst (snd (cellViewW c)))"
abbreviation returnAtW where "returnAtW c \<equiv> fst (snd (snd (cellViewW c)))"
abbreviation blockAtW where "blockAtW c \<equiv> the (fst (snd (snd (snd (cellViewW c)))))"
abbreviation dataAtW where "dataAtW c \<equiv> the (fst (snd (snd (snd (snd (cellViewW c))))))"
abbreviation glyphAtW where "glyphAtW c \<equiv> the (snd (snd (snd (snd (snd (cellViewW c))))))"

definition decodeSiblingsW :: "bcell list \<Rightarrow> packedSiblingsW" where
 "decodeSiblingsW xs = (flagAtW (hd xs),map (\<lambda>c. blockAtW c) (tl xs))"

definition slotSepW :: "bcell \<Rightarrow> bword" where
 "slotSepW c = (if returnAtW c = None then [Some c] else [None, Some c])"

definition decodeSlotW :: "bcell list \<Rightarrow> packedSlotW" where
 "decodeSlotW xs = map_option (\<lambda>r. (r,decodeSiblingsW (tl xs))) (the (returnAtW (hd xs)))"

definition decodeSlotsW where
 "decodeSlotsW ws = map decodeSlotW (tl (groupsW (concat (map slotSepW (concat ws)))))"

definition decodeRowsW where
 "decodeRowsW ws = map (\<lambda>xs. map (\<lambda>c. glyphAtW c) (tl xs)) (takeWhile (\<lambda>xs. xs\<noteq>[]) ws)"

definition decodeCursorW where
 "decodeCursorW ws =
    (decodeSiblingsW (hd ws), unpack_refs (map (\<lambda>c. dataAtW c) (hd (tl ws))),
       decodeRowsW (tl (tl ws)))"

definition decodeBlockW where
 "decodeBlockW word =
   (let fields = groupsW word; first = hd fields; rest = tl fields; l = hd rest;
        line = (if l=[] then None else
                 Some (Line (length (tl l)) (map (\<lambda>c. glyphAtW c) (hd (tl rest)))));
        cur = (if l=[] then tl rest else tl (tl rest))
    in (the (fst (cellViewW (hd first))),length (tl first),line,decodeCursorW cur,
        decodeSlotsW (dropWhile (\<lambda>xs. xs \<noteq> []) (tl (tl cur)))))"

lemma C_decodeSiblingsW [wired]:
 "C A f \<Longrightarrow> C A (\<lambda>s. decodeSiblingsW (f s))"
 unfolding decodeSiblingsW_def by wire
lemma C_decodeSlotW [wired]:
 "C A f \<Longrightarrow> C A (\<lambda>s. decodeSlotW (f s))"
 unfolding decodeSlotW_def by wire
lemma C_decodeSlotsW [wired]:
 "C A f \<Longrightarrow> C A (\<lambda>s. decodeSlotsW (f s))"
 unfolding decodeSlotsW_def slotSepW_def[abs_def] by wire
lemma C_decodeRowsW [wired]:
 "C A f \<Longrightarrow> C A (\<lambda>s. decodeRowsW (f s))"
 unfolding decodeRowsW_def by wire
lemma C_decodeCursorW [wired]:
 "C A f \<Longrightarrow> C A (\<lambda>s. decodeCursorW (f s))"
 unfolding decodeCursorW_def by wire
lemma C_decodeBlockW [wired]:
 "C A f \<Longrightarrow> C A (\<lambda>s. decodeBlockW (f s))"
 unfolding decodeBlockW_def by wire

subsection \<open>Fields and row boundary\<close>

lemma groups_fieldW:
 "groupsW (fieldB f xs @ w) = map f xs # groupsW w"
 unfolding fieldB_def by (simp only: map_map[symmetric] append_assoc append_Cons append_Nil groupsW_delimiter)

lemma groups_unaryW:
 "groupsW (unaryB n @ w) = replicate n DotC # groupsW w"
 using groupsW_delimiter[where ys="replicate n DotC" and zs=w] by (simp add: unaryB_def)

lemma groups_headW:
 "groupsW (Some c # xs) = (c # hd (groupsW xs)) # tl (groupsW xs)"
 using groupsW_prepend[of "[c]" xs] by simp

lemma groups_sibW:
 "groupsW (siblings_code s @ w) =
   (FlagC (flagsB s) # map BlockC (pack_blocks (flushB s))) # groupsW w"
 by (simp only: siblings_code_def append_Cons groups_headW groups_fieldW list.sel)

lemma groups_rowW:
 "groupsW (rows_code (x#xs) @ w) = (DotC # map GlyphC x) # groupsW (rows_code xs @ w)"
 by (simp only: rows_code.simps(2) append_assoc append_Cons groups_headW groups_fieldW list.sel)

lemma rows_partsW:
 "decodeRowsW (groupsW (rows_code xs @ w)) = xs"
 "dropWhile (\<lambda>ys. ys \<noteq> []) (groupsW (rows_code xs @ w)) = [] # groupsW w"
proof (induction xs)
 case Nil
 show "decodeRowsW (groupsW (rows_code [] @ w)) = []" by (simp add: decodeRowsW_def)
 show "dropWhile (\<lambda>ys. ys \<noteq> []) (groupsW (rows_code [] @ w)) = [] # groupsW w" by simp
next
 case (Cons x xs)
 show "decodeRowsW (groupsW (rows_code (x#xs) @ w)) = x#xs"
   unfolding groups_rowW using Cons.IH(1) by (simp add: decodeRowsW_def comp_def)
 show "dropWhile (\<lambda>ys. ys \<noteq> []) (groupsW (rows_code (x#xs) @ w)) = [] # groupsW w"
   unfolding groups_rowW by (simp only: dropWhile.simps list.distinct not_False_eq_True if_True Cons.IH)
qed

subsection \<open>Return slots\<close>

fun slotCellsW where
 "slotCellsW Spent = [RetC None]"
| "slotCellsW (Saved r s) =
     RetC (Some r) # FlagC (flagsB s) # map BlockC (pack_blocks (flushB s))"

abbreviation slotRowsW where
 "slotRowsW ks \<equiv> concat (map slotSepW (concat (groupsW (slots_code ks @ [None]))))"

lemma slotRowsW_spent:
 "slotRowsW (Spent#ks) = None # Some (RetC None) # slotRowsW ks"
proof -
 let ?g = "groupsW (slots_code ks @ [None])"
 have eq: "concat ((RetC None # hd ?g) # tl ?g) = RetC None # concat ?g"
    using groupsW_nonempty[of "slots_code ks @ [None]"] by (cases ?g) simp_all
 show ?thesis unfolding slots_code.simps(2) append_Cons groups_headW eq
   by (simp add: slotSepW_def)
qed

lemma slotRowsW_saved:
 "slotRowsW (Saved r s#ks) = None # map Some (slotCellsW (Saved r s)) @ slotRowsW ks"
proof -
 have cells: "concat (map slotSepW (map BlockC xs)) = map Some (map BlockC xs)" for xs
   by (induction xs) (simp_all add: slotSepW_def)
 show ?thesis
   by (simp only: slots_code.simps(3) append_Cons append_assoc groups_headW groups_sibW list.sel
         concat.simps map_append concat_append list.map cells slotCellsW.simps)
      (simp add: slotSepW_def)
qed

lemma read_slotRowsW:
 "groupsW (slotRowsW ks) = [] # map slotCellsW ks"
proof (induction ks rule: slots_code.induct)
 case 1 then show ?case by simp
next
 case (2 ks) show ?case unfolding slotRowsW_spent by (simp only: groupsW_simps "2.IH" groupStepW.simps list.map slotCellsW.simps)
next
 case (3 r s ks) show ?case unfolding slotRowsW_saved
   by (simp only: groupsW_simps groupsW_prepend "3.IH" list.sel append_Nil2 list.map)
qed

lemma decode_sibW:
 "decodeSiblingsW (FlagC (flagsB s) # map BlockC (pack_blocks (flushB s))) =
    (flagsB s, pack_blocks (flushB s))"
 by (simp add: decodeSiblingsW_def comp_def)

lemma decode_slotW:
 "wire (decodeSlotW (slotCellsW k)) = wire k"
 by (cases k) (simp_all add: decodeSlotW_def decode_sibW wire_siblings_def)

lemma decode_slotsW:
 "wire (decodeSlotsW ([] # groupsW (slots_code ks @ [None]))) = wire ks"
proof -
 have h: "wire (map decodeSlotW (map slotCellsW ks)) = wire ks"
   by (induction ks) (simp_all add: decode_slotW)
 show ?thesis unfolding decodeSlotsW_def
   by (simp only: concat.simps append_Nil read_slotRowsW list.sel h)
qed

subsection \<open>The complete decoder\<close>

lemma decode_cursorW:
 "wire (decodeCursorW (groupsW (cursor_code c @ w))) = wire c"
 "dropWhile (\<lambda>xs. xs \<noteq> []) (tl (tl (groupsW (cursor_code c @ w)))) = [] # groupsW w"
proof -
 obtain s ds xs where c: "c = Cursor s ds xs" by (cases c) simp
 show "wire (decodeCursorW (groupsW (cursor_code c @ w))) = wire c"
   unfolding c cursor_code.simps decodeCursorW_def append_assoc groups_sibW groups_fieldW
   by (simp add: decode_sibW comp_def rows_partsW wire_siblings_def)
 show "dropWhile (\<lambda>xs. xs \<noteq> []) (tl (tl (groupsW (cursor_code c @ w)))) = [] # groupsW w"
   by (simp only: c cursor_code.simps append_assoc groups_sibW groups_fieldW list.sel rows_partsW)
qed

lemma machine_groupsW:
 "groupsW (machine_code b) = (ModeC (modeB b) # replicate (active_fuel b) DotC) #
    groupsW (line_code (firstB b) @ cursor_code (currentB b) @ slots_code (callsB b) @ [None])"
 by (simp only: machine_code_def groups_headW groups_unaryW list.sel)

lemma line_groupsW:
 "groupsW (line_code None @ w) = [] # groupsW w"
 "groupsW (line_code (Some l) @ w) =
   (DotC # replicate (column l) DotC) # map GlyphC (content l) # groupsW w"
 by (simp_all only: line_code.simps append_Cons append_Nil groupsW_simps(2) groups_headW
       append_assoc groups_unaryW groups_fieldW list.sel)

lemma decodeBlockW_correct: "wire (decodeBlockW (machine_code b)) = wire b"
proof -
 have result: "wire b = wire (modeB b,active_fuel b,firstB b,currentB b,callsB b)"
   unfolding wire_block_machine_def machineViewW_def ..
 have line: "Line (column l) (content l) = l" for l by (cases l) simp
 show ?thesis
   by (subst result, cases "firstB b")
     (simp_all only: decodeBlockW_def machine_groupsW Let_def line_groupsW list.sel fst_conv snd_conv
        list.distinct simp_thms if_True if_False length_replicate cellViewW.simps option.sel
        decode_cursorW(2) map_map comp_def id_def[symmetric] list.map_id line wire_eqs
        decode_slotsW decode_cursorW(1))
qed

section \<open>Crossing the finite-alphabet boundary\<close>

lemma builds_blockInputW:
 "builds (blockDomainL t) (blockInputL t) wire"
proof -
 have cvt: "builds (\<lambda>c. c \<in> machine_alphabet t) (symbolL (machine_alphabet t)) wire"
   by (rule builds_finite[OF machine_alphabet_finite inj_symbolL[OF machine_alphabet_finite]])
 have raw: "builds (blockDomainL t) (blockInputL t) (\<lambda>b. wire (machine_code b))"
   unfolding wire_list_def
   by (rule builds_listL[OF builds_id cvt]) (auto dest: block_input_validL)
 have decode: "builds (blockDomainL t) (blockInputL t) (\<lambda>b. wire (decodeBlockW (machine_code b)))"
   by (rule builds_seq[where f=machine_code, OF raw C_decodeBlockW[OF C_id]]) simp
 show ?thesis by (rule builds_change[OF decode]) (simp add: decodeBlockW_correct)
qed

lemma builds_blockOutputW:
 "builds (blockDomainL t) wire (blockInputL t)"
proof -
 have cvt: "builds (\<lambda>c. c \<in> machine_alphabet t) wire (symbolL (machine_alphabet t))"
   by (rule builds_finite[OF machine_alphabet_finite inj_on_subset[OF inj_optionW[OF inj_wire_bcell]]]) simp
 have raw: "builds (blockDomainL t) wire (\<lambda>b. listL wire (machine_code b))"
   by (rule builds_weaken[OF C_machine_code[OF C_id, unfolded wire_list_def]]) simp
 show ?thesis by (rule builds_listL[OF raw cvt]) (auto dest: block_input_validL)
qed

lemma active_nextW:
 assumes a: "activeBlockL t b"
 shows "blockDomainL t (the (block_step t b))"
proof -
 obtain xs w where r: "word_at t (word_start xs) w (BlockStore (machine_code b))"
   using a unfolding activeBlockL_def blockDomainL_def reachableL_def by blast
 obtain c where c: "block_step t b = Some c" using a unfolding activeBlockL_def by blast
 have step: "word_step t (BlockStore (machine_code b)) = Some ([], BlockStore (machine_code c))"
    by (simp add: c)
 show ?thesis unfolding blockDomainL_def reachableL_def c option.sel
   using word_extendL[OF r step] by blast
qed

theorem builds_active_stepW:
 assumes h: "builds (activeBlockL t) wire (\<lambda>b. wire (the (block_step t b)))"
 shows "builds (activeBlockL t) (blockInputL t) (activeResultL t)"
proof -
 have dec: "builds (activeBlockL t) (blockInputL t) wire"
   by (rule builds_weaken[OF builds_blockInputW]) (simp add: activeBlockL_def)
 have step: "builds (activeBlockL t) (blockInputL t) (\<lambda>b. wire (the (block_step t b)))"
   by (rule builds_seq[where f="\<lambda>b. b", OF dec h]) simp
 show ?thesis
   by (rule builds_seq[where f="\<lambda>b. the (block_step t b)", OF step builds_blockOutputW active_nextW])
qed

theorem builds_activeW:
 assumes step: "C wire (\<lambda>b. block_step t b)"
 shows "builds (activeBlockL t) (blockInputL t) (activeResultL t)"
 by (rule builds_active_stepW[OF builds_weaken[OF C_the[OF step]]]) simp

end
