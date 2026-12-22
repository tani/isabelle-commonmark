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

fun rd_gap_b :: "source \<Rightarrow> source" where
  "rd_gap_b [] = []"
| "rd_gap_b (c # cs) = (if horizontal c then rd_gap_b cs else c # cs)"

text \<open>Blanks that may contain one line ending.\<close>

fun rd_gap_a :: "source \<Rightarrow> source" where
  "rd_gap_a [] = []"
| "rd_gap_a (c # cs) =
    (if horizontal c then rd_gap_a cs
     else if point c = 10 then rd_gap_b cs
     else c # cs)"

text \<open>Whether the text starts with something the gap would consume.\<close>

definition rd_sep :: "source \<Rightarrow> bool" where
  "rd_sep s = (case s of c # _ \<Rightarrow> horizontal c \<or> point c = 10 | [] \<Rightarrow> False)"

text \<open>Rest of a line: only horizontal blanks up to a line feed or the end.\<close>

fun rd_eol :: "source \<Rightarrow> source option" where
  "rd_eol [] = Some []"
| "rd_eol (c # cs) =
    (if horizontal c then rd_eol cs
     else if point c = 10 then Some cs
     else None)"

subsection \<open>Labels\<close>

text \<open>After the opening bracket. The accumulator holds the label read so far,
  reversed. A backslash protects a following ASCII punctuation character.\<close>

fun rd_label :: "source \<Rightarrow> source \<Rightarrow> (source \<times> source) option" where
  "rd_label acc [] = None"
| "rd_label acc (c # cs) =
    (if point c = 93 then Some (rev acc, cs)
     else if point c = 91 then None
     else if point c = 92 then
       (case cs of
          d # ds \<Rightarrow> if ascii_punct d then rd_label (d # c # acc) ds
                    else rd_label (c # acc) cs
        | [] \<Rightarrow> None)
     else rd_label (c # acc) cs)"

definition rd_label_ok :: "source \<Rightarrow> bool" where
  "rd_label_ok l = (length l \<le> 999 \<and> list_ex (\<lambda>c. \<not> horizontal c \<and> point c \<noteq> 10) l)"

definition rd_label_scan :: "source \<Rightarrow> (source \<times> source) option" where
  "rd_label_scan s =
    (case s of
       c # cs \<Rightarrow>
         if point c = 91 then
           (case rd_label [] cs of
              Some (l, r) \<Rightarrow> if rd_label_ok l then Some (l, r) else None
            | None \<Rightarrow> None)
         else None
     | [] \<Rightarrow> None)"

text \<open>The link text of a collapsed or shortcut reference must itself read back as a
  complete label when closed by a bracket.\<close>

definition rd_raw_ok :: "source \<Rightarrow> bool" where
  "rd_raw_ok raw =
    (rd_label_ok raw \<and> rd_label [] (raw @ [scalar_of 93]) = Some (raw, []))"

subsection \<open>Destinations\<close>

text \<open>Pointy form, after the opening angle bracket.\<close>

fun rd_angle :: "source \<Rightarrow> source \<Rightarrow> (source \<times> source) option" where
  "rd_angle acc [] = None"
| "rd_angle acc (c # cs) =
    (if point c = 62 then Some (rev acc, cs)
     else if point c = 60 \<or> point c = 10 then None
     else if point c = 92 then
       (case cs of
          d # ds \<Rightarrow> if ascii_punct d then rd_angle (d # c # acc) ds
                    else rd_angle (c # acc) cs
        | [] \<Rightarrow> None)
     else rd_angle (c # acc) cs)"

text \<open>Bare form; the first argument counts the currently open parentheses. The
  scan ends before a space, control character or unmatched right parenthesis.\<close>

fun rd_bare :: "nat \<Rightarrow> source \<Rightarrow> source \<Rightarrow> (source \<times> source) option" where
  "rd_bare n acc [] = (if n = 0 then Some (rev acc, []) else None)"
| "rd_bare n acc (c # cs) =
    (if point c = 92 then
       (case cs of
          d # ds \<Rightarrow> if ascii_punct d then rd_bare n (d # c # acc) ds
                    else rd_bare n (c # acc) cs
        | [] \<Rightarrow> rd_bare n (c # acc) [])
     else if point c = 40 then rd_bare (Suc n) (c # acc) cs
     else if point c = 41 then
       (case n of 0 \<Rightarrow> Some (rev acc, c # cs) | Suc m \<Rightarrow> rd_bare m (c # acc) cs)
     else if point c = 32 \<or> ascii_control c then
       (if n = 0 then Some (rev acc, c # cs) else None)
     else rd_bare n (c # acc) cs)"

definition rd_dest :: "source \<Rightarrow> (source \<times> source) option" where
  "rd_dest s =
    (case s of
       c # cs \<Rightarrow> if point c = 60 then rd_angle [] cs else rd_bare 0 [] s
     | [] \<Rightarrow> Some ([], []))"

subsection \<open>Titles\<close>

text \<open>@{text "rd_title_body paren closer acc s"}: scan up to the unescaped closing
  character with code @{text closer}; the flag forbids an unescaped left
  parenthesis (parenthesized titles).\<close>

fun rd_title_body :: "bool \<Rightarrow> nat \<Rightarrow> source \<Rightarrow> source \<Rightarrow> (source \<times> source) option" where
  "rd_title_body p q acc [] = None"
| "rd_title_body p q acc (c # cs) =
    (if point c = q then Some (rev acc, cs)
     else if p \<and> point c = 40 then None
     else if point c = 92 then
       (case cs of
          d # ds \<Rightarrow> if ascii_punct d then rd_title_body p q (d # c # acc) ds
                    else rd_title_body p q (c # acc) cs
        | [] \<Rightarrow> None)
     else rd_title_body p q (c # acc) cs)"

text \<open>Blank-line check, as a state machine: the flag says that only blanks have been
  seen since the last line feed.\<close>

fun rd_clean :: "bool \<Rightarrow> source \<Rightarrow> bool" where
  "rd_clean b [] = True"
| "rd_clean b (c # cs) =
    (if point c = 10 then \<not> b \<and> rd_clean True cs
     else if horizontal c then rd_clean b cs
     else rd_clean False cs)"

definition rd_title :: "source \<Rightarrow> (source \<times> source) option" where
  "rd_title s =
    (case s of
       c # cs \<Rightarrow>
         (case (if point c = 34 \<or> point c = 39 then rd_title_body False (point c) [] cs
                else if point c = 40 then rd_title_body True 41 [] cs
                else None) of
            Some (t, r) \<Rightarrow> if rd_clean False t then Some (t, r) else None
          | None \<Rightarrow> None)
     | [] \<Rightarrow> None)"

subsection \<open>Inline link tail\<close>

text \<open>After the destination and its following gap: the closing parenthesis, or a
  title (which needs a separating gap) and the closing parenthesis.\<close>

definition rd_inline_close ::
  "source \<Rightarrow> source \<Rightarrow> (source \<times> source option \<times> source) option" where
  "rd_inline_close d r2 =
    (case rd_gap_a r2 of
       e # r4 \<Rightarrow>
         if point e = 41 then Some (d, None, r4)
         else if rd_sep r2 then
           (case rd_title (e # r4) of
              Some (t, r5) \<Rightarrow>
                (case rd_gap_a r5 of
                   f # r6 \<Rightarrow> if point f = 41 then Some (d, Some t, r6) else None
                 | [] \<Rightarrow> None)
            | None \<Rightarrow> None)
         else None
     | [] \<Rightarrow> None)"

definition rd_inline_tail :: "source \<Rightarrow> (source \<times> source option \<times> source) option" where
  "rd_inline_tail s =
    (case s of
       c # r \<Rightarrow>
         if point c = 40 then
           (case rd_dest (rd_gap_a r) of
              Some (d, r2) \<Rightarrow> rd_inline_close d r2
            | None \<Rightarrow> None)
         else None
     | [] \<Rightarrow> None)"

subsection \<open>Definitions\<close>

text \<open>The definition's destination, then optionally a title; the title only counts
  when nothing but blanks follow it on its line.\<close>

definition rd_def_rest ::
  "source \<Rightarrow> source \<Rightarrow> source \<Rightarrow> (source \<times> source \<times> source option \<times> source) option" where
  "rd_def_rest lab d r4 =
    (case (if rd_sep r4 then rd_title (rd_gap_a r4) else None) of
       Some (t, r6) \<Rightarrow>
         (case rd_eol r6 of
            Some r7 \<Rightarrow> Some (lab, d, Some t, r7)
          | None \<Rightarrow>
              (case rd_eol r4 of Some r7 \<Rightarrow> Some (lab, d, None, r7) | None \<Rightarrow> None))
     | None \<Rightarrow> (case rd_eol r4 of Some r7 \<Rightarrow> Some (lab, d, None, r7) | None \<Rightarrow> None))"

text \<open>The unpointed destination must be nonempty.\<close>

definition rd_def_dest :: "source \<Rightarrow> (source \<times> source) option" where
  "rd_def_dest r3 =
    (case r3 of
       e # r3' \<Rightarrow>
         if point e = 60 then rd_angle [] r3'
         else (case rd_bare 0 [] r3 of Some ([], _) \<Rightarrow> None | x \<Rightarrow> x)
     | [] \<Rightarrow> None)"

definition rd_def :: "source \<Rightarrow> (source \<times> source \<times> source option \<times> source) option" where
  "rd_def s =
    (case rd_label_scan s of
       Some (lab, c # r2) \<Rightarrow>
         if point c = 58 then
           (case rd_def_dest (rd_gap_a r2) of
              Some (d, r4) \<Rightarrow> rd_def_rest lab d r4
            | None \<Rightarrow> None)
         else None
     | _ \<Rightarrow> None)"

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

definition rd_entry :: "source \<Rightarrow> source \<Rightarrow> source option \<Rightarrow> source \<times> target" where
  "rd_entry lab d t = (label_key lab, Target (decode_markup d) (map_option decode_markup t))"

function rd_defs :: "references \<Rightarrow> source \<Rightarrow> references \<times> source" where
  "rd_defs acc s =
    (case rd_def s of
       None \<Rightarrow> (rev acc, s)
     | Some (lab, d, t, r) \<Rightarrow> rd_defs (rd_entry lab d t # acc) r)"
  by pat_completeness auto

termination
  by (relation "measure (\<lambda>(acc, s). length s)") (auto dest: rd_def_lt)

definition read_defs :: "source \<Rightarrow> references \<times> source" where
  "read_defs s = rd_defs [] s"

subsection \<open>Link tails\<close>

text \<open>@{text "read_tail refs raw after"}: @{text raw} is the link text between the
  brackets, @{text after} the source following the closing bracket. An inline tail
  wins whenever it matches. Otherwise a following label makes a full reference (a
  failing lookup is final), a following @{text "[]"} a collapsed reference and
  nothing else a shortcut reference, the latter two keyed by the raw link text.
  The result is the target and the suffix after the whole tail.\<close>

definition rd_lookup :: "references \<Rightarrow> source \<Rightarrow> source \<Rightarrow> (target \<times> source) option" where
  "rd_lookup refs lab rest = map_option (\<lambda>t. (t, rest)) (find_target refs (label_key lab))"

definition rd_reference ::
  "references \<Rightarrow> source \<Rightarrow> source \<Rightarrow> (target \<times> source) option" where
  "rd_reference refs raw after =
    (case after of
       c # d # r \<Rightarrow>
         if point c = 91 \<and> point d = 93
         then (if rd_raw_ok raw then rd_lookup refs raw r else None)
         else (case rd_label_scan after of
                 Some (lab, rest) \<Rightarrow> rd_lookup refs lab rest
               | None \<Rightarrow> if rd_raw_ok raw then rd_lookup refs raw after else None)
     | _ \<Rightarrow>
         (case rd_label_scan after of
            Some (lab, rest) \<Rightarrow> rd_lookup refs lab rest
          | None \<Rightarrow> if rd_raw_ok raw then rd_lookup refs raw after else None))"

definition read_tail ::
  "references \<Rightarrow> source \<Rightarrow> source \<Rightarrow> (target \<times> source) option" where
  "read_tail refs raw after =
    (case rd_inline_tail after of
       Some (d, t, rest) \<Rightarrow>
         Some (Target (decode_markup d) (map_option decode_markup t), rest)
     | None \<Rightarrow> rd_reference refs raw after)"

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
