theory Compact_Scan
imports Document_Machine
begin

section \<open>Executing an inline step on a compressed bracket stack\<close>

text \<open>The source is shared. A step reads the cursor and at most two
openers. The second opener remains present after a close. Its absolute
fields anchor the unchanged suffix of the difference code. All earlier
openers stay encoded throughout the transition.\<close>

type_synonym compact_scanner = "nat \<times> stack \<times> bracket_cell list"

definition squash :: "glyphs \<Rightarrow> scanner \<Rightarrow> compact_scanner" where
 "squash xs s = (prior s, pieces s, bracket_code xs s)"

fun skip_record :: "bracket_cell list \<Rightarrow> bracket_cell list" where
 "skip_record [] = []"
| "skip_record (AdvanceRaw # w) = skip_record w"
| "skip_record (LowerHeight # w) = skip_record w"
| "skip_record (LowerEpoch # w) = skip_record w"
| "skip_record (BracketFlag img # w) = w"

definition older_code where
 "older_code w = skip_record (skip_record (skip_record w))"

definition one_opener where
 "one_opener xs i w = (case read_one_bracket xs i w of None \<Rightarrow> [] | Some b \<Rightarrow> [b])"

definition front_scan :: "glyphs \<Rightarrow> compact_scanner \<Rightarrow> scanner" where
 "front_scan xs z = (case z of (c,ps,w) \<Rightarrow>
    case read_one_bracket xs 0 w of None \<Rightarrow> Scan [] c ps 0 [] 0
    | Some (Bracket ys h img e) \<Rightarrow>
       Scan ys c ps h (one_opener xs (Suc 0) w @ one_opener xs (Suc (Suc 0)) w) e)"

definition compact_next :: "tables \<Rightarrow> keys \<Rightarrow> glyphs \<Rightarrow> compact_scanner \<Rightarrow> compact_scanner" where
 "compact_next t ks xs z =
    (let v = advanceI t ks (front_scan xs z)
     in (prior v, pieces v, bracket_code xs v @ older_code (snd (snd z))))"

lemma skip_prefix [simp]:
 "skip_record (replicate n AdvanceRaw @ w) = skip_record w"
 "skip_record (replicate n LowerHeight @ w) = skip_record w"
 "skip_record (replicate n LowerEpoch @ w) = skip_record w"
 by (induction n) simp_all

lemma skip_store [simp]:
 "skip_record (store_chain r h e (Bracket ys k img j # bs)) =
   store_chain (length ys) k j bs"
 by (simp only: store_chain.simps skip_prefix skip_record.simps)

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

definition attach_older :: "scanner \<Rightarrow> bracket list \<Rightarrow> scanner" where
 "attach_older s bs =
   Scan (suffixI s) (prior s) (pieces s) (heightI s) (brackets s @ bs) (epoch s)"

definition keep_anchor where
 "keep_anchor b bs z v = (v = attach_older z bs \<and> (\<exists>u. brackets z = u @ [b]))"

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

theorem compact_next_correct:
 assumes "i \<le> length xs" "s = scanned t ks xs i"
 shows "compact_next t ks xs (squash xs s) = squash xs (advanceI t ks s)"
 by (rule compact_next_projection, rule scanner_bracket_bound(1)[OF nextInline_suffix assms])

primrec compact_scan :: "nat \<Rightarrow> tables \<Rightarrow> keys \<Rightarrow> glyphs \<Rightarrow> compact_scanner" where
 "compact_scan 0 t ks xs = squash xs (Scan xs lf [] 0 [] 0)"
| "compact_scan (Suc i) t ks xs = compact_next t ks xs (compact_scan i t ks xs)"

theorem compact_scan_correct:
 assumes "i \<le> length xs"
 shows "compact_scan i t ks xs = squash xs (scanned t ks xs i)"
 using assms
proof (induction i)
 case 0
 then show ?case by simp
next
 case (Suc i)
 have n: "i \<le> length xs" using Suc.prems by simp
 have step: "compact_next t ks xs (squash xs (scanned t ks xs i)) =
             squash xs (advanceI t ks (scanned t ks xs i))"
   by (rule compact_next_correct[OF n]) simp
 show ?case by (simp only: compact_scan.simps Suc.IH[OF n] step scan_last)
qed

definition compact_inlines where
 "compact_inlines t ks xs = resolveRuns (fst (snd (compact_scan (length xs) t ks xs)))"

theorem compact_inlines_correct:
 "compact_inlines t ks xs = inlines t ks xs"
 by (simp add: compact_inlines_def compact_scan_correct squash_def inlines_def scan_state_projection)


section \<open>Expanded snapshot space within a compact step\<close>

lemma snapshot_bound:
 assumes "read_one_chain xs r h e i w = Some b"
 shows "raw_length b \<le> length xs"
 using assms
proof (induction w arbitrary: r h e i)
 case Nil
 then show ?case by simp
next
 case (Cons a w)
 then show ?case by (cases a) (auto split: if_splits)
qed

lemma one_opener_bound:
 "raw_mass (one_opener xs i w) \<le> length xs"
 unfolding one_opener_def
 by (cases "read_one_bracket xs i w")
    (auto simp: raw_mass_def read_one_bracket_def dest: snapshot_bound)

lemma raw_mass_append [simp]:
 "raw_mass (u @ v) = raw_mass u + raw_mass v"
 by (simp add: raw_mass_def sum_list_append)

theorem front_scan_expanded:
 "length (suffixI (front_scan xs z)) \<le> length xs"
 "raw_mass (brackets (front_scan xs z)) \<le> 2 * length xs"
proof -
 obtain c ps w where z: "z=(c,ps,w)" by (metis prod.exhaust)
 have b: "raw_length a \<le> length xs" if "read_one_bracket xs 0 w=Some a" for a
   using that unfolding read_one_bracket_def by (rule snapshot_bound)
 show "length (suffixI (front_scan xs z)) \<le> length xs"
   by (auto simp: front_scan_def z split: option.splits bracket.splits dest!: b)
 have empty: "raw_mass []=0" by (simp add: raw_mass_def)
 show "raw_mass (brackets (front_scan xs z)) \<le> 2 * length xs"
   using one_opener_bound[of xs "Suc 0" w] one_opener_bound[of xs "Suc (Suc 0)" w]
   by (auto simp: front_scan_def z empty split: option.splits bracket.splits; arith)
qed

lemma step_raw_growth:
 "raw_mass (brackets (advanceI t ks s)) \<le> length (suffixI s) + raw_mass (brackets s)"
proof -
 have push: "raw_mass (brackets (pushPiece s p a rs)) = raw_mass (brackets s)" for p a rs
    by (simp add: pushPiece_def)
 have plain: "raw_mass (brackets (plainStep s c cs)) = raw_mass (brackets s)" for c cs
    by (simp add: plainStep_def Let_def push)
 have marker: "raw_mass (brackets (markerStep t s c cs)) = raw_mass (brackets s)" for c cs
    by (simp add: markerStep_def Let_def push)
 have space: "raw_mass (brackets (spaceStep s cs)) = raw_mass (brackets s)" for cs
    by (simp add: spaceStep_def Let_def push split: if_splits)
 have code_arm: "raw_mass (brackets (codeStep s cs)) = raw_mass (brackets s)" for cs
    by (simp add: codeStep_def Let_def push split: option.splits prod.splits)
 have angle: "raw_mass (brackets (angleStep s cs)) = raw_mass (brackets s)" for cs
    by (simp add: angleStep_def Let_def push plain split: option.splits prod.splits)
 have close_arm: "raw_mass (brackets (closeBracket t ks s cs)) \<le> raw_mass (brackets s)" for cs
    by (auto simp: closeBracket_def pushPiece_def raw_mass_def Let_def
        split: list.splits bracket.splits option.splits prod.splits)
 have close_le: "raw_mass (brackets (closeBracket t ks s cs)) \<le> Suc (length cs + raw_mass (brackets s))" for cs
    using close_arm[of cs] by arith
 have nxt: "raw_mass (brackets (nextInline t ks s c cs)) \<le> length (c#cs) + raw_mass (brackets s)" for c cs
    by (simp add: nextInline_def push plain marker space code_arm angle raw_mass_open close_le
          split: if_splits option.splits prod.splits)
 show ?thesis
 proof (cases "suffixI s")
  case Nil
  then show ?thesis by (simp add: advanceI_def)
 next
  case (Cons c cs)
  with nxt[of c cs] show ?thesis by (simp add: advanceI_def)
 qed
qed

theorem compact_step_expanded:
 "raw_mass (brackets (advanceI t ks (front_scan xs z))) \<le> 3 * length xs"
 using step_raw_growth[of t ks "front_scan xs z"] front_scan_expanded[of xs z] by arith

end
