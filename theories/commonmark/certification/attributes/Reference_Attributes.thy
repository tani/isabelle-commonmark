theory Reference_Attributes
  imports Decode_Attributes
begin

section \<open>Local postconditions: link reference definitions and link tails\<close>

text \<open>Prefix decompositions for the lexical pieces of reference definitions
  (CommonMark 4.7) and of the tails of links (6.3). Each scanner consumes the text
  left to right in a single pass. Collected pieces live in a reversed accumulator
  (every recursive call is a tail call) and are reversed once when the construct is
  closed. The result is the raw piece together with the exact remaining suffix.\<close>

subsection \<open>Whitespace\<close>

text \<open>Horizontal blanks only; the state after a line feed has already used up
  the permitted line ending.\<close>

rtg_cases rd_gap_b :: "source \<Rightarrow> source" where \<open>
  rd_gap_b([]) ::= []
| rd_gap_b(c # cs) ::=
    choose {
      horizontal c => rd_gap_b cs
    | _ => c # cs
    }
\<close>

text \<open>Blanks that may contain one line ending.\<close>

rtg_cases rd_gap_a :: "source \<Rightarrow> source" where \<open>
  rd_gap_a([]) ::= []
| rd_gap_a(c # cs) ::=
    choose {
      horizontal c => rd_gap_a cs
    | point c = 10 => rd_gap_b cs
    | _ => c # cs
    }
\<close>

text \<open>Whether the text starts with something the gap would consume.\<close>

rtg_attribute rd_sep :: "source \<Rightarrow> bool" where \<open>
  Separator(s) ::= match(s) {
      c # _ => horizontal c \<or> point c = 10
    | [] => False }
\<close>

text \<open>Rest of a line: only horizontal blanks up to a line feed or the end.\<close>

rtg_cases rd_eol :: "source \<Rightarrow> source option" where \<open>
  rd_eol([]) ::= Some []
| rd_eol(c # cs) ::=
    choose {
      horizontal c => rd_eol cs
    | point c = 10 => Some cs
    | _ => None
    }
\<close>

subsection \<open>Labels\<close>

text \<open>After the opening bracket. The accumulator holds the label read so far,
  reversed. A backslash protects a following ASCII punctuation character.\<close>

rtg_cases rd_label :: "source \<Rightarrow> source \<Rightarrow> (source \<times> source) option" where \<open>
  rd_label(acc, []) ::= None
| rd_label(acc, c # cs) ::=
    choose {
      point c = ASCII '']'' => Some (rev acc, cs)
    | point c = ASCII ''['' => None
    | point c = 92 =>
        match(cs) {
          d # ds =>
            choose {
              ascii_punct d => rd_label (d # c # acc) ds
            | _ => rd_label (c # acc) cs
            }
        | [] => None
        }
    | _ => rd_label (c # acc) cs
    }
\<close>

rtg_attribute rd_label_ok :: "source \<Rightarrow> bool" where \<open>
  RdLabelOk(l) ::=
    length l \<le> 999 \<and> list_ex (\<lambda>c. \<not> horizontal c \<and> point c
      \<noteq> 10) l
\<close>

rtg_attribute rd_label_scan :: "source \<Rightarrow> (source \<times> source) option" where \<open>
  LabelScan(s) ::= match(s) {
      c # cs =>
        test (point c = ASCII ''['') {
          try (rd_label [] cs) as (l, r) {
            test (rd_label_ok l) { Some (l, r) } otherwise { None } }
          otherwise { None }
        } otherwise { None }
    | [] => None }
\<close>

text \<open>The link text of a collapsed or shortcut reference must itself read back as a
  complete label when closed by a bracket.\<close>

rtg_attribute rd_raw_ok :: "source \<Rightarrow> bool" where \<open>
  RdRawOk(raw) ::=
    rd_label_ok raw \<and> rd_label [] (raw @ [scalar_of 93]) = Some (raw, [])
\<close>

subsection \<open>Destinations\<close>

text \<open>Pointy form, after the opening angle bracket.\<close>

rtg_cases rd_angle :: "source \<Rightarrow> source \<Rightarrow> (source \<times> source) option" where \<open>
  rd_angle(acc, []) ::= None
| rd_angle(acc, c # cs) ::=
    choose {
      point c = ASCII ''>'' => Some (rev acc, cs)
    | point c = ASCII ''<'' \<or> point c = 10 => None
    | point c = 92 =>
        match(cs) {
          d # ds =>
            choose {
              ascii_punct d => rd_angle (d # c # acc) ds
            | _ => rd_angle (c # acc) cs
            }
        | [] => None
        }
    | _ => rd_angle (c # acc) cs
    }
\<close>

text \<open>Bare form; the first argument counts the currently open parentheses. The
  scan ends before a space, control character or unmatched right parenthesis.\<close>

rtg_cases rd_bare :: "nat \<Rightarrow> source \<Rightarrow> source \<Rightarrow> (source \<times> source) option" where \<open>
  rd_bare(n, acc, []) ::=
    choose {
      n = 0 => Some (rev acc, [])
    | _ => None
    }
| rd_bare(n, acc, c # cs) ::=
    choose {
      point c = 92 =>
        match(cs) {
          d # ds =>
            choose {
              ascii_punct d => rd_bare n (d # c # acc) ds
            | _ => rd_bare n (c # acc) cs
            }
        | [] => rd_bare n (c # acc) []
        }
    | point c = ASCII ''('' => rd_bare (Suc n) (c # acc) cs
    | point c = ASCII '')'' =>
        match(n) {
          0 => Some (rev acc, c # cs)
        | Suc m => rd_bare m (c # acc) cs
        }
    | point c = ASCII '' '' \<or> ascii_control c =>
        choose {
          n = 0 => Some (rev acc, c # cs)
        | _ => None
        }
    | _ => rd_bare n (c # acc) cs
    }
\<close>

rtg_attribute rd_dest :: "source \<Rightarrow> (source \<times> source) option" where \<open>
  Destination(s) ::= match(s) {
      c # cs => test (point c = ASCII ''<'') { rd_angle [] cs } otherwise { rd_bare 0 [] s }
    | [] => Some ([], []) }
\<close>

subsection \<open>Titles\<close>

text \<open>@{text "rd_title_body paren closer acc s"}: scan up to the unescaped closing
  character with code @{text closer}; the flag forbids an unescaped left
  parenthesis (parenthesized titles).\<close>

rtg_cases rd_title_body :: "bool \<Rightarrow> nat \<Rightarrow> source \<Rightarrow> source \<Rightarrow> (source \<times> source) option" where \<open>
  rd_title_body(p, q, acc, []) ::= None
| rd_title_body(p, q, acc, c # cs) ::=
    choose {
      point c = q => Some (rev acc, cs)
    | p \<and> point c = ASCII ''('' => None
    | point c = 92 =>
        match(cs) {
          d # ds =>
            choose {
              ascii_punct d => rd_title_body p q (d # c # acc) ds
            | _ => rd_title_body p q (c # acc) cs
            }
        | [] => None
        }
    | _ => rd_title_body p q (c # acc) cs
    }
\<close>

text \<open>Blank-line check, as a state machine: the flag says that only blanks have been
  seen since the last line feed.\<close>

rtg_cases rd_clean :: "bool \<Rightarrow> source \<Rightarrow> bool" where \<open>
  rd_clean(b, []) ::= True
| rd_clean(b, c # cs) ::=
    choose {
      point c = 10 => \<not> b \<and> rd_clean True cs
    | horizontal c => rd_clean b cs
    | _ => rd_clean False cs
    }
\<close>

rtg_attribute rd_title :: "source \<Rightarrow> (source \<times> source) option" where \<open>
  Title(s) ::= match(s) {
      c # cs =>
        try (if point c = 34 \<or> point c = 39 then rd_title_body False (point c) [] cs
             else if point c = 40 then rd_title_body True 41 [] cs
             else None) as (t, r) {
          test (rd_clean False t) { Some (t, r) } otherwise { None } }
        otherwise { None }
    | [] => None }
\<close>

subsection \<open>Inline link tail\<close>

text \<open>After the destination and its following gap: the closing parenthesis, or a
  title (which needs a separating gap) and the closing parenthesis.\<close>

rtg_attribute rd_inline_close ::
  "source \<Rightarrow> source \<Rightarrow> (source \<times> source option \<times> source) option" where \<open>
  InlineClose(d, r2) ::= match(rd_gap_a r2) {
      e # r4 => choose {
          Untitled: point e = 41 => Some (d, None, r4)
        | Titled: rd_sep r2 =>
            try (rd_title (e # r4)) as (t, r5) {
              match(rd_gap_a r5) {
                  f # r6 => test (point f = 41) { Some (d, Some t, r6) } otherwise { None }
                | [] => None } }
            otherwise { None }
        | _ => None }
    | [] => None }
\<close>

rtg_attribute rd_inline_tail :: "source \<Rightarrow> (source \<times> source option \<times> source) option" where \<open>
  InlineTail(s) ::= match(s) {
      c # r =>
        test (point c = 40) {
          try (rd_dest (rd_gap_a r)) as (d, r2) { rd_inline_close d r2 }
          otherwise { None }
        } otherwise { None }
    | [] => None }
\<close>

subsection \<open>Definitions\<close>

text \<open>The definition's destination, then optionally a title; the title only counts
  when nothing but blanks follow it on its line.\<close>

rtg_attribute rd_def_rest ::
  "source \<Rightarrow> source \<Rightarrow> source \<Rightarrow> (source \<times> source \<times> source option \<times> source) option" where \<open>
  DefinitionRest(lab, d, r4) ::=
    try (if rd_sep r4 then rd_title (rd_gap_a r4) else None) as (t, r6) {
      try (rd_eol r6) as (r7) { Some (lab, d, Some t, r7) }
      otherwise {
        try (rd_eol r4) as (r7) { Some (lab, d, None, r7) } otherwise { None } }
    } otherwise {
      try (rd_eol r4) as (r7) { Some (lab, d, None, r7) } otherwise { None } }
\<close>

text \<open>The unpointed destination must be nonempty.\<close>

rtg_attribute rd_def_dest :: "source \<Rightarrow> (source \<times> source) option" where \<open>
  DefinitionDestination(r3) ::= match(r3) {
      e # r3' =>
        test (point e = ASCII ''<'') { rd_angle [] r3' } otherwise {
          match(rd_bare 0 [] r3) {
              Some ([], _) => None
            | x => x } }
    | [] => None }
\<close>

rtg_attribute rd_def ::
  "source \<Rightarrow> (source \<times> source \<times> source option \<times> source) option" where \<open>
  Definition(s) ::= match(rd_label_scan s) {
      Some (lab, c # r2) =>
        test (point c = ASCII '':'') {
          try (rd_def_dest (rd_gap_a r2)) as (d, r4) { rd_def_rest lab d r4 }
          otherwise { None }
        } otherwise { None }
    | _ => None }
\<close>

subsection \<open>Progress\<close>

lemma rd_gap_b_le: "length (rd_gap_b s) \<le> length s"
  by (induction s rule: rd_gap_b.induct) (auto intro: le_SucI)

lemma rd_gap_a_le: "length (rd_gap_a s) \<le> length s"
  by (induction s rule: rd_gap_a.induct) (auto intro: le_SucI order_trans[OF rd_gap_b_le])

lemma rd_gap_a_cons: "rd_gap_a s = c # cs \<Longrightarrow> length cs < length s"
  using rd_gap_a_le[of s] by (simp add: less_Suc_eq_le)

lemma rd_eol_le: "rd_eol s = Some r \<Longrightarrow> length r \<le> length s"
  by (induction s arbitrary: r rule: rd_eol.induct) (auto split: if_splits intro: le_SucI)

lemma rd_label_lt: "rd_label acc s = Some (l, r) \<Longrightarrow> length r < length s"
proof (induction acc s arbitrary: l r rule: rd_label.induct)
  case 1
  then show ?case by (simp split: if_splits)
next
  case (2 acc c cs)
  from "2.prems" show ?case
    unfolding rd_label.simps(2)[of acc c cs]
    using "2.IH"
    by (auto simp del: rd_label.simps(2) split: if_splits list.splits; fastforce)
qed

lemma rd_label_scan_lt: "rd_label_scan s = Some (l, r) \<Longrightarrow> length r < length s"
  by (auto simp: rd_label_scan_def split: list.splits if_splits option.splits
           dest: rd_label_lt intro: less_SucI)

lemma rd_angle_lt: "rd_angle acc s = Some (l, r) \<Longrightarrow> length r < length s"
proof (induction acc s arbitrary: l r rule: rd_angle.induct)
  case 1
  then show ?case by (simp split: if_splits)
next
  case (2 acc c cs)
  from "2.prems" show ?case
    unfolding rd_angle.simps(2)[of acc c cs]
    using "2.IH"
    by (auto simp del: rd_angle.simps(2) split: if_splits list.splits; fastforce)
qed

lemma rd_bare_le: "rd_bare n acc s = Some (l, r) \<Longrightarrow> length r \<le> length s"
proof (induction n acc s arbitrary: l r rule: rd_bare.induct)
  case 1
  then show ?case by (simp split: if_splits)
next
  case (2 n acc c cs)
  from "2.prems" show ?case
    unfolding rd_bare.simps(2)[of n acc c cs]
    using "2.IH"
    by (auto simp del: rd_bare.simps(2) split: if_splits list.splits nat.splits; fastforce)
qed

lemma rd_title_body_lt: "rd_title_body p q acc s = Some (l, r) \<Longrightarrow> length r < length s"
proof (induction p q acc s arbitrary: l r rule: rd_title_body.induct)
  case 1
  then show ?case by (simp split: if_splits)
next
  case (2 p q acc c cs)
  from "2.prems" show ?case
    unfolding rd_title_body.simps(2)[of p q acc c cs]
    using "2.IH"
    by (auto simp del: rd_title_body.simps(2) split: if_splits list.splits; fastforce)
qed

lemma rd_title_lt: "rd_title s = Some (l, r) \<Longrightarrow> length r < length s"
  by (auto simp: rd_title_def split: list.splits if_splits option.splits
           dest: rd_title_body_lt intro: less_SucI)

lemma rd_dest_le: "rd_dest s = Some (l, r) \<Longrightarrow> length r \<le> length s"
  by (cases s) (auto simp: rd_dest_def simp del: rd_bare.simps(2) split: if_splits
                dest: rd_angle_lt rd_bare_le)

lemma rd_inline_close_lt:
  assumes "rd_inline_close d r2 = Some (d', t', r')"
  shows "length r' < length r2"
proof (cases "rd_gap_a r2")
  case Nil
  then show ?thesis using assms by (simp add: rd_inline_close_def)
next
  case (Cons e r4)
  have le: "length (e # r4) \<le> length r2" using rd_gap_a_le[of r2] Cons by simp
  have title: "rd_title (e # r4) = Some (a, b) \<Longrightarrow> length b < length r2" for a b
    using rd_title_lt[of "e # r4" a b] le by simp
  have close: "rd_gap_a b = f # r6 \<Longrightarrow> length r6 < length b" for b f r6
    by (rule rd_gap_a_cons)
  show ?thesis
    using assms Cons le
    by (auto simp: rd_inline_close_def split: if_splits option.splits list.splits
        dest!: title close; linarith)
qed

lemma rd_inline_tail_lt: "rd_inline_tail s = Some (d, t, r) \<Longrightarrow> length r < length s"
proof -
  have dest: "rd_dest (rd_gap_a x) = Some (u, v) \<Longrightarrow> length v \<le> length x" for x u v
    by (drule rd_dest_le) (rule order_trans[OF _ rd_gap_a_le])
  assume "rd_inline_tail s = Some (d, t, r)"
  then show ?thesis
    unfolding rd_inline_tail_def
    by (auto split: list.splits if_splits option.splits dest!: dest rd_inline_close_lt;
        linarith)
qed

lemma rd_def_rest_le:
  "rd_def_rest lab d r4 = Some (lab', d', t', r') \<Longrightarrow> length r' \<le> length r4"
proof -
  have title: "rd_title (rd_gap_a x) = Some (a, b) \<Longrightarrow> length b < length x" for x a b
    by (drule rd_title_lt) (rule less_le_trans[OF _ rd_gap_a_le])
  have eol: "rd_eol y = Some z \<Longrightarrow> length y < length x \<Longrightarrow> length z \<le> length x"
    for x y z :: "scalar list"
    by (drule rd_eol_le) linarith
  assume "rd_def_rest lab d r4 = Some (lab', d', t', r')"
  then show ?thesis
    unfolding rd_def_rest_def
    by (auto split: option.splits if_splits prod.splits dest!: rd_eol_le title eol)
qed

lemma rd_def_dest_le: "rd_def_dest s = Some (d, r) \<Longrightarrow> length r \<le> length s"
  unfolding rd_def_dest_def
  by (auto simp del: rd_bare.simps(2) split: list.splits if_splits option.splits
           dest!: rd_angle_lt rd_bare_le intro: less_imp_le_nat)

lemma rd_def_lt: "rd_def s = Some (lab, d, t, r) \<Longrightarrow> length r < length s"
proof -
  have dest: "rd_def_dest (rd_gap_a x) = Some (u, v) \<Longrightarrow> length v \<le> length x" for x u v
    by (drule rd_def_dest_le) (rule order_trans[OF _ rd_gap_a_le])
  assume "rd_def s = Some (lab, d, t, r)"
  then show ?thesis
    unfolding rd_def_def
    by (auto split: option.splits list.splits if_splits prod.splits
        dest!: rd_label_scan_lt rd_def_rest_le dest; linarith)
qed

subsection \<open>Reference definitions\<close>

text \<open>@{text "read_defs text"}: the maximal run of definitions at the start of
  paragraph text (already stripped of indentation, lines joined by line feeds).
  Result: all definitions in document order, duplicates included, with normalized
  keys and decoded destinations and titles; and the exact leftover text. The
  accumulator holds the definitions in reverse. Every step consumes at least one
  scalar, which is the termination measure.\<close>

rtg_attribute rd_entry :: "source \<Rightarrow> source \<Rightarrow> source option \<Rightarrow> source \<times> target" where \<open>
  RdEntry(lab, d, t) ::=
    (label_key lab, Target (decode_markup d) (map_option decode_markup t))
\<close>

rtg_recursive rd_defs :: "references \<Rightarrow> source \<Rightarrow> references \<times> source" where \<open>
  rd_defs(acc, s) ::=
    match(rd_def s) {
      None => (rev acc, s)
    | Some (lab, d, t, r) => rd_defs (rd_entry lab d t # acc) r
    }
\<close>
  by pat_completeness auto

termination
  by (relation "measure (\<lambda>(acc, s). length s)") (auto dest: rd_def_lt)

rtg_attribute read_defs :: "source \<Rightarrow> references \<times> source" where \<open>
  ReadDefs(s) ::= rd_defs [] s
\<close>

subsection \<open>Link tails\<close>

text \<open>@{text "read_tail refs raw after"}: @{text raw} is the link text between the
  brackets, @{text after} the source following the closing bracket. An inline tail
  wins whenever it matches. Otherwise a following label makes a full reference (a
  failing lookup is final), a following @{text "[]"} a collapsed reference and
  nothing else a shortcut reference, the latter two keyed by the raw link text.
  The result is the target and the suffix after the whole tail.\<close>

rtg_attribute rd_lookup :: "references \<Rightarrow> source \<Rightarrow> source \<Rightarrow> (target \<times> source) option" where \<open>
  RdLookup(refs, lab, rest) ::=
    map_option (\<lambda>t. (t, rest)) (find_target refs (label_key lab))
\<close>

rtg_attribute rd_reference ::
  "references \<Rightarrow> source \<Rightarrow> source \<Rightarrow> (target \<times> source) option" where \<open>
  ReferenceTail(refs, raw, after) ::= match(after) {
      CollapsePossible: c # d # r => choose {
          Collapsed: point c = ASCII ''['' \<and> point d = ASCII '']'' =>
            test (rd_raw_ok raw) { rd_lookup refs raw r } otherwise { None }
        | _ => match(rd_label_scan after) {
              Full: Some (lab, rest) => rd_lookup refs lab rest
            | Shortcut: None =>
                test (rd_raw_ok raw) { rd_lookup refs raw after } otherwise { None } } }
    | NoCollapse: _ => match(rd_label_scan after) {
          Full: Some (lab, rest) => rd_lookup refs lab rest
        | Shortcut: None =>
            test (rd_raw_ok raw) { rd_lookup refs raw after } otherwise { None } } }
\<close>

rtg_attribute read_tail ::
  "references \<Rightarrow> source \<Rightarrow> source \<Rightarrow> (target \<times> source) option" where \<open>
  LinkTail(refs, raw, after) ::= match(rd_inline_tail after) {
      InlineLink: Some (d, t, rest) =>
        Some (Target (decode_markup d) (map_option decode_markup t), rest)
    | Reference: None => rd_reference refs raw after }
\<close>

lemma rd_reference_suffix:
  assumes "rd_reference refs raw after = Some (t, rest)"
  shows "length rest \<le> length after"
proof -
  have scan: "rd_label_scan x = Some (lab, r) \<Longrightarrow> length r \<le> length x" for x lab r
    by (drule rd_label_scan_lt) simp
  from assms show ?thesis
    unfolding rd_reference_def
    by (auto simp: rd_lookup_def split: list.splits option.splits if_splits dest: scan)
qed

lemma read_tail_suffix:
  assumes "read_tail refs raw after = Some (t, rest)"
  shows "length rest \<le> length after"
proof (cases "rd_inline_tail after")
  case (Some x)
  then show ?thesis
    using assms rd_inline_tail_lt[of after] by (cases x) (auto simp: read_tail_def)
next
  case None
  then show ?thesis
    using assms rd_reference_suffix by (simp add: read_tail_def)
qed

end
