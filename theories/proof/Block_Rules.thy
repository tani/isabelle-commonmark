theory Block_Rules
imports Wire Block_State
begin

text \<open>Implement the lexical and block decisions on structural codes. Separate loop
  estimates keep intermediate data within a constant multiple of the input size.\<close>

section \<open>Bounded folds for character references\<close>

text \<open>The number of digits is bounded by the grammar. Induction on
  that fixed bound gives a finite composition of digit steps, with no
  assumption on the values of the input characters.\<close>

text \<open>Compile a fold with a fixed iteration limit so intermediate growth has a uniform
  bound. Used in C_ref_digitsL.\<close>
lemma C_fold_boundedL:
 fixes op :: "'b::coded \<Rightarrow> 'a::coded \<Rightarrow> 'b"
 assumes act: "wire \<turnstile>\<^sub>C (\<lambda>p. op (fst p) (snd p))"
     and z: "A \<turnstile>\<^sub>C z" and xs: "A \<turnstile>\<^sub>C xs" and bound: "\<And>s. length (xs s) \<le> k"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. foldl op (z s) (xs s))"
 using z xs bound
proof (induction k arbitrary: z xs)
 case 0
 have empty: "xs s = []" for s using 0(3)[of s] by simp
 show ?case using 0(1) by (simp add: empty)
next
 case (Suc k)
 have act1: "A \<turnstile>\<^sub>C (\<lambda>s. op (z s) (hd (xs s)))"
   using C_comp[OF C_pair[OF Suc.prems(1) C_hd[OF Suc.prems(2)]] act] by simp
 have len: "length (tl (xs s)) \<le> k" for s using Suc.prems(3)[of s] by simp
 note rec = Suc.IH[OF act1 C_tl[OF Suc.prems(2)] len]
 show ?case
   apply (rule builds_change[OF C_if[OF C_null[OF Suc.prems(2)] Suc.prems(1) rec]])
   subgoal for s by (cases "xs s") auto
   done
qed

text \<open>Accumulate a bounded sequence of digits in the selected radix. Used in C_numeric.\<close>
lemma C_ref_digitsL:
 fixes b :: nat and d :: "nat \<Rightarrow> nat"
 assumes digit: "wire \<turnstile>\<^sub>C d" and xs: "A \<turnstile>\<^sub>C xs"
     and bound: "\<And>s. length (xs s) \<le> k"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. foldl (\<lambda>v x. b*v + d x) 0 (xs s))"
 by (rule C_fold_boundedL[OF C_add[OF C_mult_const[OF C_fst[OF C_id]]
         C_comp[OF C_snd[OF C_id] digit]] C_const xs bound])

text \<open>Account for the length of input consumed by a successful entity lookup. Used in
  C_numeric.\<close>
lemma entity_prefix_lengthL:
 "length (takeWhile p (take k xs)) \<le> k" by (rule order_trans[OF length_takeWhile_le]) simp

text \<open>Decode a numeric character reference with the grammar limits on digit count. The
  wire method applies this rule to matching goals.\<close>
lemma C_numeric [wired]:
 assumes src: "A \<turnstile>\<^sub>C xs"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. numeric base limit (xs s))"
proof -
 let ?ds = "\<lambda>s. takeWhile (\<lambda>d. hexDigit d < base) (take limit (xs s))"
 have digits: "A \<turnstile>\<^sub>C ?ds" by (wire src)
 have num: "A \<turnstile>\<^sub>C (\<lambda>s. number base (?ds s))"
   unfolding number_def
   by (rule C_ref_digitsL[OF C_hexDigit[OF C_id] digits entity_prefix_lengthL])
 show ?thesis unfolding numeric_def Let_def by (wire src num)
qed

text \<open>Choose a named or numeric entity expansion using the fixed tables. The wire method
  applies this rule to matching goals.\<close>
lemma C_entity [wired]:
 assumes src: "A \<turnstile>\<^sub>C xs"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. entity t (xs s))"
proof -
 let ?name = "\<lambda>s. takeWhile alnum (take 31 (xs s))"
 have chars: "A \<turnstile>\<^sub>C ?name" by (wire src)
 have key: "A \<turnstile>\<^sub>C (\<lambda>s. foldl (\<lambda>a c. 128*a+c) 0 (?name s))"
   by (rule C_ref_digitsL[OF C_id chars entity_prefix_lengthL])
 show ?thesis unfolding entity_def Let_def by (wire src key)
qed

section \<open>Escape decoding with an explicit fuel reserve\<close>

text \<open>Carry the remaining allowance, unprocessed characters and accumulator through
  escape decoding.\<close>
type_synonym escapeStateL = "nat \<times> glyphs \<times> glyphs"

text \<open>Perform one escape or entity decision and return either decoded text or a
  continuation.\<close>
definition escapeStepL :: "tables \<Rightarrow> escapeStateL \<Rightarrow> glyphs + escapeStateL" where
 "escapeStepL t u =
    (let n=fst u; xs=fst (snd u); acc=snd (snd u); j=n-1 in
     if n=0 then Inl (rev acc)
     else case xs of [] \<Rightarrow> Inl (rev acc) | c#cs \<Rightarrow>
       if c=slash \<and> punct (at0 cs) then Inr (j,tl cs,at0 cs#acc)
       else (case (if c=38 then entity t cs else None) of
         None \<Rightarrow> Inr (j,cs,c#acc)
       | Some (v,ys) \<Rightarrow> Inr (j,ys,rev v @ acc)))"

text \<open>Iterate the escape transition for the input allowance.\<close>
definition escapeRunL where
 "escapeRunL t u = decodeEsc (fst u) t (fst (snd u)) (snd (snd u))"

text \<open>Relate a single escape transition to the result of the recursive decoder. Used in
  C_escapeRunL.\<close>
lemma escapeStepL_correct:
 "(case escapeStepL t u of Inl y \<Rightarrow> y | Inr v \<Rightarrow> escapeRunL t v) = escapeRunL t u"
proof -
 obtain n xs acc where u: "u=(n,xs,acc)" by (cases u) auto
 show ?thesis by (cases n; cases xs; auto simp: u escapeStepL_def escapeRunL_def Let_def
                           split: option.splits prod.splits if_splits)
qed

text \<open>Justify iteration by showing that a continuing escape step makes progress. Used in
  C_escapeRunL.\<close>
lemma escapeStepL_decrease:
 "escapeStepL t u = Inr v \<Longrightarrow> fst v < fst u"
 by (auto simp: escapeStepL_def Let_def split: if_splits list.splits option.splits prod.splits)

text \<open>Choose a fixed upper bound for an entity expansion from the dictionary.\<close>
definition entityWidthL where
 "entityWidthL t = Suc (Suc (Max ((\<lambda>x. \<parallel>wire x\<parallel>) ` ref_chars t)) * refK t)"

text \<open>Bound the structural size of an entity value using the fixed tables. Used in
  entity_transfer_costL.\<close>
lemma entity_value_costL:
 assumes ent: "entity t xs = Some (v,ys)"
 shows "\<parallel>wire (rev v)\<parallel> \<le> entityWidthL t"
proof -
 let ?w = "\<lambda>x::nat. \<parallel>wire x\<parallel>"
 let ?m = "Max (?w ` ref_chars t)"
 have each: "\<And>x. x \<in> set (rev v) \<Longrightarrow> ?w x \<le> ?m"
   by (rule Max_ge[OF finite_imageI[OF finite_ref_chars]], rule imageI)
      (use ref_entity_chars[OF ent] in auto)
 have h: "Suc ?m * length (rev v) \<le> Suc ?m * refK t"
   by (rule mult_le_mono2) (simp add: entity_bound[OF ent])
 show ?thesis unfolding wire_list_def entityWidthL_def
   by (rule order_trans[OF listL_upper[where xs="rev v" and C="?m"]],
       rule each, assumption, rule Suc_le_mono[THEN iffD2, OF h])
qed

text \<open>Pay for the decoded entity from the consumed source characters. Used in
  escapeStepL_space.\<close>
lemma entity_transfer_costL:
 assumes ent: "entity t xs = Some (v,ys)"
 shows "\<parallel>wire ys\<parallel> + \<parallel>wire (rev v @ acc)\<parallel> \<le>
        \<parallel>wire xs\<parallel> + \<parallel>wire acc\<parallel> + entityWidthL t"
proof -
 obtain p where eq: "xs=p@ys" using entity_suffix[OF ent] by blast
 have h: "\<parallel>wire ys\<parallel> \<le> \<parallel>wire xs\<parallel>"
   using listL_append_cost[of wire p ys] bitsL_positive[of "listL wire p"]
   unfolding wire_list_def eq by arith
 show ?thesis using h entity_value_costL[OF ent] listL_append_cost[of wire "rev v" acc]
    unfolding wire_list_def by arith
qed

text \<open>Reserve space for both unread characters and accumulated expansions.\<close>
definition escapeSpaceL :: "tables \<Rightarrow> escapeStateL \<Rightarrow> nat" where
 "escapeSpaceL t u = \<parallel>wire u\<parallel> + entityWidthL t * fst u"

text \<open>Expose the components of the escape budget for arithmetic reasoning. Used in
  escapeStepL_space.\<close>
lemma escapeSpaceL_eq:
 "escapeSpaceL t (n,xs,acc) =
     3 + 2*n + \<parallel>wire xs\<parallel> + \<parallel>wire acc\<parallel> + entityWidthL t * n"
 by (simp add: escapeSpaceL_def wire_nat_def widthTree_cost; arith)

text \<open>Check the space allowance across every branch of an escape step. Used in
  C_escapeRunL.\<close>
lemma escapeStepL_space:
 assumes move: "escapeStepL t u = Inr z"
 shows "escapeSpaceL t z \<le> escapeSpaceL t u"
proof -
 obtain n xs acc where u: "u=(n,xs,acc)" by (cases u) auto
 obtain j where n: "n=Suc j" using move by (cases n) (auto simp: u escapeStepL_def)
 obtain c cs where xs: "xs=c#cs" using move by (cases xs) (auto simp: u n escapeStepL_def Let_def)
 have plain: "escapeSpaceL t (j,cs,c#acc) \<le> escapeSpaceL t u"
   by (simp add: u n xs escapeSpaceL_eq; arith)
 have esc: "escapeSpaceL t (j,tl cs,at0 cs#acc) \<le> escapeSpaceL t u"
   by (cases cs; simp add: u n xs escapeSpaceL_eq; arith)
 have ent: "escapeSpaceL t (j,ys,rev v @ acc) \<le> escapeSpaceL t u"
   if "entity t cs=Some (v,ys)" for v ys
   using entity_transfer_costL[OF that, where acc=acc] by (simp add: u n xs escapeSpaceL_eq; arith)
 show ?thesis using move plain esc ent
   by (auto simp: u n xs escapeStepL_def Let_def split: if_splits option.splits prod.splits)
qed

text \<open>Bound the initial escape budget by a multiple of the input code. Used in
  C_escapeRunL.\<close>
lemma escapeSpaceL_bound:
 "escapeSpaceL t u \<le> (1 + entityWidthL t) * \<parallel>wire u\<parallel>"
proof -
 have h: "fst u \<le> \<parallel>wire u\<parallel>" by (cases u) (simp add: wire_nat_def widthTree_cost)
 show ?thesis unfolding escapeSpaceL_def distrib_right
   by (simp only: mult_1 add_le_cancel_left, rule mult_le_mono2[OF h])
qed

text \<open>A single entity can expand to several characters. Each fuel
  unit reserves enough space for the largest expansion over the fixed
  tables. Ordinary characters are moved from the input to the accumulator,
  so no upper bound on the original input character values is required.\<close>

text \<open>Iterate the explicit escape step with its input and expansion allowance. Used in
  C_decodeEsc.\<close>
lemma C_escapeRunL: "wire \<turnstile>\<^sub>C (escapeRunL t)"
proof -
 have act: "wire \<turnstile>\<^sub>C (escapeStepL t)" unfolding escapeStepL_def[abs_def] Let_def by wire
 show ?thesis
   apply (rule C_tail_id[where m=fst and V="escapeSpaceL t" and K="1+entityWidthL t", OF act])
   subgoal by (rule escapeStepL_correct)
   subgoal by (rule escapeStepL_decrease)
   subgoal by (simp add: escapeSpaceL_def)
   subgoal by (rule escapeStepL_space)
   subgoal by (rule escapeSpaceL_bound)
   done
qed

text \<open>Recover the recursive escape decoder from the bounded iteration. The wire method
  applies this rule to matching goals.\<close>
lemma C_decodeEsc [wired]:
 assumes "A \<turnstile>\<^sub>C n" "A \<turnstile>\<^sub>C xs" "A \<turnstile>\<^sub>C acc"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. decodeEsc (n s) t (xs s) (acc s))"
 using C_comp[OF C_pair[OF assms(1) C_pair[OF assms(2,3)]] C_escapeRunL[of t]]
 by (simp add: escapeRunL_def)

text \<open>Apply the decoder with the initial accumulator for a complete field. Used in
  definition_chargeW.\<close>
lemma C_unescape [wired]:
 "A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. unescape t (xs s))"
 unfolding unescape_def by wire

section \<open>Reference labels and link targets\<close>

subsection \<open>Escaped fields\<close>

text \<open>The closing character, forbidden characters and the title flag
are data. The same scan therefore handles the varying quote marks in
titles and the fixed delimiters in labels and destinations.\<close>

text \<open>Expose the input, delimiter, accumulated text and flags of the delimited-field
  scan.\<close>
type_synonym enclosedStateW = "glyphs \<times> nat \<times> glyphs \<times> bool \<times> bool \<times> glyphs"

text \<open>Inspect the next escaped or ordinary character and decide whether the field ends.\<close>
definition enclosedStepW :: "enclosedStateW \<Rightarrow> glyphs reading + enclosedStateW" where
 "enclosedStepW = (\<lambda>(xs,stop,banned,title,esc,acc).
    case xs of [] \<Rightarrow> Inl None | c#cs \<Rightarrow>
     if esc \<and> punct c then Inr (cs,stop,banned,title,False,c#acc)
     else if c=stop then Inl (Some (rev acc,cs))
     else if has banned c \<or> (title \<and> c=lf \<and> at0 (dropWhile horizontal cs)=lf)
       then Inl None
     else Inr (cs,stop,banned,title,c=slash,c#acc))"

text \<open>Implement the loop that recognizes escaped characters and a closing delimiter. Used
  in C_enclosed.\<close>
lemma C_enclosed_loop:
 "wire \<turnstile>\<^sub>C (\<lambda>(xs,stop,banned,title,esc,acc). enclosed xs stop banned title esc acc)"
proof (rule C_tail_list[where step=enclosedStepW and D=2])
 show "wire \<turnstile>\<^sub>C enclosedStepW" unfolding enclosedStepW_def by wire
next
 fix u
 show "(case enclosedStepW u of Inl y \<Rightarrow> y
        | Inr z \<Rightarrow> (\<lambda>(xs,stop,banned,title,esc,acc). enclosed xs stop banned title esc acc) z)
       = (\<lambda>(xs,stop,banned,title,esc,acc). enclosed xs stop banned title esc acc) u"
   by (cases u, rename_tac xs stop banned title esc acc, case_tac xs)
      (simp_all add: enclosedStepW_def split: if_splits)
next
 show "\<And>u z. enclosedStepW u = Inr z \<Longrightarrow> length (fst z) < length (fst u)"
   by (auto simp: enclosedStepW_def split: if_splits prod.splits list.splits)
next
 show "\<And>u z. enclosedStepW u = Inr z \<Longrightarrow> \<parallel>wire z\<parallel> \<le> \<parallel>wire u\<parallel> + 2"
   by (auto simp: enclosedStepW_def wire_bool_def split: if_splits prod.splits list.splits; arith)
qed

text \<open>Start the delimiter loop with the fields required by the grammar. The wire method
  applies this rule to matching goals.\<close>
lemma C_enclosed [wired]:
 assumes "A \<turnstile>\<^sub>C xs" "A \<turnstile>\<^sub>C stop" "A \<turnstile>\<^sub>C banned" "A \<turnstile>\<^sub>C title" "A \<turnstile>\<^sub>C esc" "A \<turnstile>\<^sub>C acc"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. enclosed (xs s) (stop s) (banned s) (title s) (esc s) (acc s))"
proof -
 have src: "A \<turnstile>\<^sub>C (\<lambda>s. (xs s,stop s,banned s,title s,esc s,acc s))" by (wire assms)
 show ?thesis using C_comp[OF src C_enclosed_loop] by simp
qed

subsection \<open>Label normalization\<close>

text \<open>A deferred space has unary cost 65, plus one cell for the list
constructor. Two further cells cover a change to the pending flag.\<close>

text \<open>Track text, whitespace status and accumulated output during label normalization.\<close>
type_synonym collapseStateW = "glyphs \<times> bool \<times> glyphs"

text \<open>Consume one character while merging adjacent whitespace in a label.\<close>
definition collapseStepW :: "collapseStateW \<Rightarrow> glyphs + collapseStateW" where
 "collapseStepW = (\<lambda>(xs,pending,acc).
    case xs of [] \<Rightarrow> Inl (rev acc) | c#cs \<Rightarrow>
      if white c then Inr (cs,acc\<noteq>[],acc)
      else Inr (cs,False,c # (if pending then sp#acc else acc)))"

text \<open>Compile the scan that merges consecutive label whitespace. Used in C_collapse.\<close>
lemma C_collapse_loop:
 "wire \<turnstile>\<^sub>C (\<lambda>(xs,pending,acc). collapse xs pending acc)"
 apply (rule C_tail_list[where step=collapseStepW and D=68])
 subgoal unfolding collapseStepW_def by wire
 subgoal for u by (cases u, rename_tac xs p acc, case_tac xs)
   (simp_all add: collapseStepW_def split: if_splits)
 subgoal by (auto simp: collapseStepW_def split: if_splits prod.splits list.splits)
 by (auto simp: collapseStepW_def wire_bool_def wire_nat_def widthTree_cost
           split: if_splits prod.splits list.splits; arith)

text \<open>Use the whitespace scan to produce the normalized label text. The wire method
  applies this rule to matching goals.\<close>
lemma C_collapse [wired]:
 assumes "A \<turnstile>\<^sub>C xs" "A \<turnstile>\<^sub>C pending" "A \<turnstile>\<^sub>C acc"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. collapse (xs s) (pending s) (acc s))"
 using C_comp[OF C_pair[OF assms(1) C_pair[OF assms(2,3)]] C_collapse_loop] by simp

text \<open>Combine label recognition, case folding and whitespace normalization. The wire
  method applies this rule to matching goals.\<close>
lemma C_label [wired]: "A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. label t (xs s))"
 unfolding label_def by wire

subsection \<open>Balanced parentheses in destinations\<close>

text \<open>Transferring a character permits one extra unit of nesting and
a change to the escape flag. Each costs two cells.\<close>

text \<open>Carry the parenthesis depth, escape state and accumulated destination text.\<close>
type_synonym balancedStateW = "glyphs \<times> nat \<times> bool \<times> glyphs"

text \<open>Update the depth or return a complete balanced destination.\<close>
definition balancedStepW :: "balancedStateW \<Rightarrow> glyphs reading + balancedStateW" where
 "balancedStepW = (\<lambda>(xs,d,esc,acc).
   case xs of [] \<Rightarrow> Inl (if d=0 then Some (rev acc,[]) else None)
   | c#cs \<Rightarrow>
     if esc \<and> punct c then Inr (cs,d,False,c#acc)
     else if c \<le> 32 \<or> c=127 \<or> (c=41 \<and> d=0) then
        Inl (if d=0 then Some (rev acc,c#cs) else None)
     else Inr (cs,if c=40 then d+1 else if c=41 then d-1 else d,c=slash,c#acc))"

text \<open>Implement the depth counter used when scanning nested parentheses. Used in
  C_balanced.\<close>
lemma C_balanced_loop:
 "wire \<turnstile>\<^sub>C (\<lambda>(xs,d,esc,acc). balanced xs d esc acc)"
 apply (rule C_tail_list[where step=balancedStepW and D=4])
 subgoal unfolding balancedStepW_def by wire
 subgoal for u by (cases u, rename_tac xs d esc acc, case_tac xs)
   (simp_all add: balancedStepW_def split: if_splits)
 subgoal by (auto simp: balancedStepW_def split: if_splits prod.splits list.splits)
 by (auto simp: balancedStepW_def wire_bool_def wire_nat_def widthTree_cost
           split: if_splits prod.splits list.splits; arith)

text \<open>Recover balanced destination parsing from the explicit scan. The wire method
  applies this rule to matching goals.\<close>
lemma C_balanced [wired]:
 assumes "A \<turnstile>\<^sub>C xs" "A \<turnstile>\<^sub>C d" "A \<turnstile>\<^sub>C esc" "A \<turnstile>\<^sub>C acc"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. balanced (xs s) (d s) (esc s) (acc s))"
 using C_comp[OF C_pair[OF assms(1) C_pair[OF assms(2) C_pair[OF assms(3,4)]]]
                 C_balanced_loop] by simp

subsection \<open>Link targets and definitions\<close>

text \<open>Check the appropriate terminating condition for a definition or inline link. The
  wire method applies this rule to matching goals.\<close>
lemma C_finish [wired]:
 assumes src: "A \<turnstile>\<^sub>C xs" shows "A \<turnstile>\<^sub>C (\<lambda>s. finish e (xs s))"
proof (cases e)
 case RightParen show ?thesis unfolding RightParen finish.simps by (wire src)
next
 case LineEnd show ?thesis unfolding LineEnd finish.simps by (wire src)
qed

text \<open>Choose the delimited or bare destination program. The wire method applies this rule
  to matching goals.\<close>
lemma C_destination [wired]:
 "A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. destination t (xs s))"
 unfolding destination_def by wire

text \<open>Parse a title and enforce its surrounding terminator. The wire method applies this
  rule to matching goals.\<close>
lemma C_titled [wired]:
 "A \<turnstile>\<^sub>C url \<Longrightarrow> A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. titled t e (url s) (xs s))"
 unfolding titled_def by wire

text \<open>Combine the target fields in a bounded link body computation. The wire method
  applies this rule to matching goals.\<close>
lemma C_linkBody [wired]:
 "A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. linkBody t e (xs s))"
 unfolding linkBody_def by wire

text \<open>Check the parentheses around a complete inline target. The wire method applies this
  rule to matching goals.\<close>
lemma C_inlineTarget [wired]:
 "A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. inlineTarget t (xs s))"
 unfolding inlineTarget_def by wire

text \<open>Read one reference definition into a normalized key and target. The wire method
  applies this rule to matching goals.\<close>
lemma C_referenceDef [wired]:
 "A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. referenceDef t (xs s))"
 unfolding referenceDef_def by wire

section \<open>Collecting the reference tape\<close>

text \<open>The unary representation of a natural can have unbounded width.
We charge the three raw fields of a definition to the actual encoded
prefix consumed by the reference reader. This bound also covers inputs
outside the Unicode range.\<close>

text \<open>Measure reference text in its tree representation for the definition loop.\<close>
abbreviation refSizeW where "refSizeW xs \<equiv> \<parallel>wire (xs::glyphs)\<parallel>"

text \<open>Fold case and collapse whitespace to obtain the reference key whose storage must be
  bounded.\<close>
abbreviation refKeyW where
 "refKeyW t xs \<equiv> collapse (concat (map (casefold t) xs)) False []"

text \<open>Compute the reference charge of a concatenation. Used in refTailW.\<close>
lemma refAppendW:
 "refSizeW (xs@ys) + 1 = refSizeW xs + refSizeW ys"
 unfolding wire_list_def by (rule listL_append_cost)

text \<open>Compare the reference charge of an unread suffix with the original input. Used in
  enclosed_chargeW.\<close>
lemma refTailW:
 assumes "ref_tail xs ys"
 shows "refSizeW ys \<le> refSizeW xs"
proof -
 obtain p where eq: "xs=p@ys" using assms unfolding ref_tail_def by blast
 show ?thesis unfolding eq using refAppendW[of p ys] bitsL_positive[of "wire p"] by arith
qed

text \<open>Locate the source prefix consumed by a delimited field. Used in enclosed_chargeW.\<close>
lemma enclosed_prefixW:
 "enclosed xs stop banned title esc acc = Some (raw,ys) \<Longrightarrow>
   rev acc @ xs = raw @ stop#ys"
proof (induction xs arbitrary: esc acc)
 case Nil then show ?case by (auto split: if_splits)
next
 case (Cons c cs)
 show ?case using Cons.prems by (auto split: if_splits dest!: Cons.IH)
qed

text \<open>Locate the source prefix consumed by a balanced destination. Used in
  destination_chargeW.\<close>
lemma balanced_prefixW:
 "balanced xs d esc acc = Some (raw,ys) \<Longrightarrow> rev acc @ xs = raw@ys"
proof (induction xs arbitrary: d esc acc)
 case Nil then show ?case by (auto split: if_splits)
next
 case (Cons c cs)
 show ?case using Cons.prems by (auto split: if_splits dest!: Cons.IH)
qed

text \<open>Charge the retained delimited text against its input prefix. Used in
  destination_chargeW.\<close>
lemma enclosed_chargeW:
 assumes src: "enclosed (tl xs) stop banned title False [] = Some (raw,ys)"
 shows "refSizeW raw + refSizeW ys \<le> refSizeW xs + 1"
proof -
 have eq: "tl xs = raw @ stop#ys" using enclosed_prefixW[OF src] by simp
 have p: "refSizeW (raw @ stop#ys) \<le> refSizeW xs"
   using refTailW[OF ref_tail_tl, of xs] by (simp only: eq)
 show ?thesis using p refAppendW[of raw "stop#ys"] by (simp; arith)
qed

text \<open>Pay for a destination from the characters consumed by its parser. Used in
  target_chargeW.\<close>
lemma destination_chargeW:
 assumes src: "destination t xs = Some (u,ys)"
 obtains raw where "u = unescape t raw" "refSizeW raw + refSizeW ys \<le> refSizeW xs + 1"
proof -
 obtain raw where r: "(if at0 xs=60 then enclosed (tl xs) 62 [60,lf] False False []
     else balanced xs 0 False []) = Some (raw,ys)" "u=unescape t raw"
   using src unfolding destination_def by (auto simp: Option.bind_eq_Some_conv split: if_splits)
 show thesis
 proof (rule that[OF r(2)])
  show "refSizeW raw + refSizeW ys \<le> refSizeW xs + 1"
  proof (cases "at0 xs=60")
   case True then show ?thesis using r by (auto intro: enclosed_chargeW[simplified])
  next
   case False
   have b: "balanced xs 0 False [] = Some (raw,ys)" using False r by simp
   have "xs=raw@ys" using balanced_prefixW[OF b] by simp
   then show ?thesis using refAppendW[of raw ys] by simp
  qed
 qed
qed

text \<open>Pay for an optional title from the additional input it consumes. Used in
  target_chargeW.\<close>
lemma title_chargeW:
 assumes src: "titled t e url xs = Some ((u,v),ys)"
 obtains raw where "u=url" "v=unescape t raw" "refSizeW raw + refSizeW ys \<le> refSizeW xs + 1"
proof -
 obtain raw zs q where r: "enclosed (tl (gap xs)) (if q=40 then 41 else q) [q] True False []=Some (raw,zs)"
    "finish e zs = Some ys" "u=url" "v=unescape t raw"
    using src unfolding titled_def Let_def by (auto simp: Option.bind_eq_Some_conv)
 show thesis by (rule that[OF r(3,4)])
   (use enclosed_chargeW[OF r(1)] refTailW[OF finish_tail[OF r(2)]]
      refTailW[OF ref_tail_gap, of xs] in arith)
qed

text \<open>Combine the costs of a destination and title into the target allowance. Used in
  definition_rawW.\<close>
lemma target_chargeW:
 assumes src: "linkBody t e xs = Some ((u,v),ys)"
 obtains a b where "u=unescape t a" "v=unescape t b"
   "refSizeW a + refSizeW b + refSizeW ys \<le> refSizeW xs + 2"
proof -
 obtain url zs where d: "destination t xs=Some (url,zs)"
   "retry (titled t e url zs) (\<lambda>_. map_option (\<lambda>zs. ((url,[]),zs)) (finish e zs)) = Some ((u,v),ys)"
   using src unfolding linkBody_def by (auto simp: Option.bind_eq_Some_conv)
 obtain a where raw: "url=unescape t a" "refSizeW a + refSizeW zs \<le> refSizeW xs + 1"
    using destination_chargeW[OF d(1)] by blast
 show thesis
 proof (cases "titled t e url zs")
  case None
  with d(2) have absent: "u=url" "v=[]" "finish e zs = Some ys" by (auto simp: retry_def)
  show thesis by (rule that[where a=a and b="[]"])
      ((use raw absent refTailW[OF finish_tail[OF absent(3)]] in \<open>simp_all add: unescape_def; arith\<close>)+)
 next
  case (Some z)
  with d(2) have "titled t e url zs = Some ((u,v),ys)" by (simp add: retry_def)
  then obtain b where title: "u=url" "v=unescape t b" "refSizeW b + refSizeW ys \<le> refSizeW zs + 1"
     by (elim title_chargeW) blast
  show thesis by (rule that[OF trans[OF title(1) raw(1)] title(2)]) (use raw title in arith)
 qed
qed

text \<open>Recover the source material used by a complete reference definition. Used in
  definition_chargeW.\<close>
lemma definition_rawW:
 assumes src: "referenceDef t xs = Some (d,ys)"
 obtains a b c where "d=(refKeyW t a,unescape t b,unescape t c)"
    "refSizeW a + refSizeW b + refSizeW c + refSizeW ys \<le> refSizeW xs + 3"
proof -
 obtain key u v where eq: "d=(key,u,v)" by (cases d)
 let ?src = "drop (length (runOf sp (take 3 xs))) xs"
 obtain rs where read: "label t ?src = Some (key,rs)"
     "linkBody t LineEnd (gap (tl rs)) = Some ((u,v),ys)"
   using src unfolding eq referenceDef_def by (auto simp: Option.bind_eq_Some_conv)
 obtain a where r: "enclosed (tl ?src) 93 [91] False False [] = Some (a,rs)"
                  "key=refKeyW t a"
   using read(1) by (auto simp: label_def guardP_def Let_def Option.bind_eq_Some_conv
                           split: if_splits)
 have head: "refSizeW a + refSizeW rs \<le> refSizeW xs + 1"
   using enclosed_chargeW[OF r(1)] refTailW[OF ref_tail_drop, of "length (runOf sp (take 3 xs))" xs]
   by arith
 obtain b c where tail: "u=unescape t b" "v=unescape t c"
       "refSizeW b + refSizeW c + refSizeW ys \<le> refSizeW (gap (tl rs)) + 2"
   using target_chargeW[OF read(2)] by blast
 show thesis
   apply (rule that[where a=a and b=b and c=c])
   subgoal by (simp only: eq r(2) tail(1,2))
   using head tail(3) refTailW[OF ref_tail_gap, of "tl rs"] refTailW[OF ref_tail_tl, of rs] by arith
qed

text \<open>Derive an output size estimate from a bounded program witness. Used in
  definition_chargeW.\<close>
lemma wire_result_boundW:
 assumes f: "wire \<turnstile>\<^sub>C f"
 obtains k where "\<And>x. \<parallel>wire (f x)\<parallel> \<le> k * \<parallel>wire x\<parallel>"
proof -
 obtain p k where h: "\<And>x. (k * \<parallel>wire x\<parallel>) \<turnstile>\<^sub>E p : (wire x) \<Down> (wire (f x))"
   using f unfolding builds_def by blast
 show thesis by (rule that[of k]) (rule conjunct2[OF evalL_cost[OF h]])
qed

text \<open>The linear bounds for folding and unescaping are consequences
of the already compiled local transformations. The remaining constant
per definition pays for the three empty list terminators and the two
pair constructors.\<close>

text \<open>Transfer the cost of a new definition to the accumulated tape. Used in
  C_definitions_loop.\<close>
lemma definition_chargeW:
 obtains K where "1 \<le> K"
    "\<And>xs d ys. referenceDef t xs = Some (d,ys) \<Longrightarrow>
        \<parallel>wire d\<parallel> + K * refSizeW ys \<le> K * refSizeW xs + 3*K + 2"
proof -
 have key: "wire \<turnstile>\<^sub>C (\<lambda>xs. refKeyW t xs)" by wire
 have esc: "wire \<turnstile>\<^sub>C (unescape t)" by (rule C_unescape[OF C_id])
 obtain j where fold: "\<And>xs. refSizeW (refKeyW t xs) \<le> j * refSizeW xs"
   using wire_result_boundW[OF key] by blast
 obtain k where decode: "\<And>xs. refSizeW (unescape t xs) \<le> k * refSizeW xs"
   using wire_result_boundW[OF esc] by blast
 let ?K = "Suc (j+k)"
 show thesis
 proof (rule that[where K="?K"])
   show "1 \<le> ?K" by simp
   fix xs d ys assume h: "referenceDef t xs = Some (d,ys)"
   obtain a b c where r: "d=(refKeyW t a,unescape t b,unescape t c)"
        "refSizeW a + refSizeW b + refSizeW c + refSizeW ys \<le> refSizeW xs + 3"
     using definition_rawW[OF h] by blast
   have cost: "refSizeW (refKeyW t a) \<le> ?K * refSizeW a"
      "refSizeW (unescape t b) \<le> ?K * refSizeW b" "refSizeW (unescape t c) \<le> ?K * refSizeW c"
     by ((use fold[of a] decode[of b] decode[of c] in \<open>simp add: distrib_right; arith\<close>)+)
   have src: "?K * (refSizeW a + refSizeW b + refSizeW c + refSizeW ys) \<le> ?K * (refSizeW xs + 3)"
     by (rule mult_le_mono2[OF r(2)])
   show "\<parallel>wire d\<parallel> + ?K * refSizeW ys \<le> ?K * refSizeW xs + 3*?K + 2"
     using src cost by (simp add: r(1) distrib_left distrib_right; arith)
 qed
qed

subsection \<open>The definition loop\<close>

text \<open>Pair the definition countdown with the accumulated tape and unread paragraph.\<close>
type_synonym definitionStateW = "nat \<times> tape \<times> glyphs"

text \<open>Try one definition and either extend the tape or return the remaining paragraph.\<close>
definition definitionStepW :: "tables \<Rightarrow> definitionStateW \<Rightarrow> (tape \<times> glyphs) + definitionStateW" where
 "definitionStepW t = (\<lambda>(n,ds,xs).
    if n=0 then Inl (ds,trim xs)
    else case referenceDef t xs of None \<Rightarrow> Inl (ds,trim xs)
         | Some (d,ys) \<Rightarrow> Inr (n-1,d#ds,ys))"

text \<open>Allocate room for the growing tape from the countdown and the unread text.\<close>
definition definitionSpaceW :: "nat \<Rightarrow> definitionStateW \<Rightarrow> nat" where
 "definitionSpaceW K = (\<lambda>(n,ds,xs). (3+3*K)*n + \<parallel>wire ds\<parallel> + K * refSizeW xs + 3)"

text \<open>Bound a definition loop state by the available reference charge. Used in
  C_definitions_loop.\<close>
lemma definition_sizeW:
 assumes k: "1 \<le> K"
 shows "\<parallel>wire u\<parallel> \<le> definitionSpaceW K u"
       "definitionSpaceW K u \<le> (3+3*K) * \<parallel>wire u\<parallel>"
proof -
 obtain n ds xs where eq: "u=(n,ds,xs)" by (cases u)
 have a: "1*refSizeW xs \<le> K*refSizeW xs" by (rule mult_le_mono1[OF k])
 show "\<parallel>wire u\<parallel> \<le> definitionSpaceW K u"
   using a by (simp add: eq definitionSpaceW_def wire_nat_def widthTree_cost distrib_right; arith)
 show "definitionSpaceW K u \<le> (3+3*K) * \<parallel>wire u\<parallel>"
   by (simp add: eq definitionSpaceW_def wire_nat_def widthTree_cost distrib_right distrib_left
       mult.assoc; arith)
qed

text \<open>Preserve the definition loop allowance in the continuing case. Used in
  C_definitions_loop.\<close>
lemma definition_moreW:
 assumes h: "definitionStepW t u = Inr z"
 obtains n ds xs d ys where "u=(Suc n,ds,xs)" "z=(n,d#ds,ys)"
    "referenceDef t xs = Some (d,ys)"
proof -
 obtain m ds xs where eq: "u=(m,ds,xs)" by (cases u)
 obtain n where m: "m = Suc n" using h by (cases m) (auto simp: eq definitionStepW_def)
 obtain d ys where src: "referenceDef t xs = Some (d,ys)"
   using h by (cases "referenceDef t xs") (auto simp: eq m definitionStepW_def)
 have e: "z = (n,d#ds,ys)" using h by (simp add: eq m definitionStepW_def src)
 show thesis by (rule that[OF eq[unfolded m] e src])
qed

text \<open>Iterate definition recognition while paying for each stored binding from the
  source. Used in C_definitions.\<close>
lemma C_definitions_loop: "wire \<turnstile>\<^sub>C (\<lambda>(n,ds,xs). definitions n t ds xs)"
proof -
 obtain K where k: "1 \<le> K" and h: "\<And>xs d ys. referenceDef t xs = Some (d,ys) \<Longrightarrow>
     \<parallel>wire d\<parallel> + K * refSizeW ys \<le> K * refSizeW xs + 3*K + 2"
   using definition_chargeW[of t] by blast
 show ?thesis
   apply (rule C_tail_id[where step="definitionStepW t" and m=fst and V="definitionSpaceW K"
               and K="3+3*K"])
   subgoal unfolding definitionStepW_def by wire
   subgoal for u by (cases u, rename_tac n ds xs, case_tac n)
      (simp_all add: definitionStepW_def split: option.splits prod.splits)
   subgoal by (elim definition_moreW) simp
   subgoal by (rule definition_sizeW(1)[OF k])
   subgoal for u z
     apply (elim definition_moreW)
     subgoal for n ds xs d ys using h[of xs d ys] by (simp add: definitionSpaceW_def; arith)
     done
   by (rule definition_sizeW(2)[OF k])
qed

text \<open>Initialize the definition loop to separate bindings from remaining text. The wire
  method applies this rule to matching goals.\<close>
lemma C_definitions [wired]:
 assumes "A \<turnstile>\<^sub>C n" "A \<turnstile>\<^sub>C ds" "A \<turnstile>\<^sub>C xs"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. definitions (n s) t (ds s) (xs s))"
 using C_comp[OF C_pair[OF assms(1) C_pair[OF assms(2,3)]] C_definitions_loop[of t]] by simp

text \<open>Reassemble the text of paragraph rows with the specified line breaks. The wire
  method applies this rule to matching goals.\<close>
lemma C_joinLines [wired]:
 "A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. joinLines (xs s))"
 unfolding joinLines_def by wire

text \<open>Run definition collection and retain both the tape and the unused content. The wire
  method applies this rule to matching goals.\<close>
lemma C_collectDefs [wired]:
 "A \<turnstile>\<^sub>C ds \<Longrightarrow> A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. collectDefs t (ds s) (xs s))"
 unfolding collectDefs_def by wire

section \<open>Regular pattern operations on the source word\<close>

text \<open>The pattern is fixed at compilation. Literal comparison uses just
one head test for each letter. Search advances over suffixes. Repetition
also carries fuel, so it terminates even if the body accepts the empty word.\<close>

text \<open>Test a fixed prefix with the encoded list primitives. Used in C_through.\<close>
lemma C_begins_lit:
 fixes p :: glyphs
 assumes src: "A \<turnstile>\<^sub>C xs"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. begins p (xs s))"
 using src
proof (induction p arbitrary: xs)
 case Nil
 show ?case by (simp add: builds_const)
next
 case (Cons c p)
 have b: "A \<turnstile>\<^sub>C (\<lambda>s. xs s \<noteq> [] \<and> hd (xs s)=c \<and> begins p (tl (xs s)))"
  by (rule C_and[OF C_not[OF C_null[OF Cons.prems]]
        C_and[OF C_eq_nat[OF C_hd[OF Cons.prems] C_const] Cons.IH[OF C_tl[OF Cons.prems]]]])
 show ?case by (rule builds_change[OF b], rename_tac s, case_tac "xs s") simp_all
qed

text \<open>Advance the terminator search or return the suffix following a match.\<close>
definition throughStepL :: "glyphs \<Rightarrow> glyphs \<Rightarrow> glyphs option + glyphs" where
 "throughStepL stop xs = (if xs=[] then Inl None else
    if begins stop xs then Inl (Some (drop (length stop) xs)) else Inr (tl xs))"

text \<open>Scan through a given terminator and report the remaining input. Used in C_patternL.\<close>
lemma C_through [wired]:
 assumes src: "A \<turnstile>\<^sub>C xs"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. through (xs s) stop)"
proof -
 have step: "wire \<turnstile>\<^sub>C (throughStepL stop)"
   unfolding throughStepL_def
   by (rule C_if[OF C_null[OF C_id] C_const
       C_if[OF C_begins_lit[OF C_id] C_Inl[OF C_Some[OF C_drop[OF C_const C_id]]]
         C_Inr[OF C_tl[OF C_id]]]])
 have loop: "wire \<turnstile>\<^sub>C (\<lambda>ys. through ys stop)"
   apply (rule C_tail_id[OF step, where m=length and V="\<lambda>ys. \<parallel>wire ys\<parallel>" and K=1])
   subgoal for u by (cases u) (auto simp: throughStepL_def)
   subgoal for u z by (cases u) (auto simp: throughStepL_def split: if_splits)
   subgoal by simp
   subgoal for u z by (cases u) (auto simp: throughStepL_def split: if_splits)
   by simp
 show ?thesis by (rule C_comp[OF src loop])
qed

text \<open>Run a single repetition test and retain the continuation for another match.\<close>
definition repeatStepL :: "(glyphs \<Rightarrow> glyphs option) \<Rightarrow> nat \<times> glyphs \<Rightarrow> glyphs + (nat \<times> glyphs)" where
 "repeatStepL f s = (if fst s=0 then Inl (snd s)
     else case f (snd s) of None \<Rightarrow> Inl (snd s) | Some ys \<Rightarrow> Inr (fst s-1,ys))"

text \<open>Bound a lexical remainder by the input it follows. Used in C_repeatP.\<close>
lemma markup_suffix_cost:
 assumes "iRest xs ys"
 shows "\<parallel>wire ys\<parallel> \<le> \<parallel>wire xs\<parallel>"
proof -
 obtain zs where "xs = zs @ ys" using assms unfolding iRest_def by blast
 then show ?thesis
   using listL_append_cost[of wire zs ys] bitsL_positive[of "listL wire zs"]
   by (simp only: wire_list_def; arith)
qed

text \<open>Compile repetition using the suffix property and the remaining match allowance.
  Used in C_patternL.\<close>
lemma C_repeatP:
 fixes f :: "glyphs \<Rightarrow> glyphs option"
 assumes count: "A \<turnstile>\<^sub>C n" and src: "A \<turnstile>\<^sub>C xs" and body: "wire \<turnstile>\<^sub>C f"
     and suffix: "\<And>xs ys. f xs = Some ys \<Longrightarrow> iRest xs ys"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. repeatP (n s) f (xs s))"
proof -
 have step: "wire \<turnstile>\<^sub>C (repeatStepL f)"
   unfolding repeatStepL_def
   by (wire C_comp[OF C_snd[OF C_id] body])
 have loop: "wire \<turnstile>\<^sub>C (\<lambda>s. repeatP (fst s) f (snd s))"
 proof (rule C_tail_id[OF step, where m=fst and V="\<lambda>s. \<parallel>wire s\<parallel>" and K=1])
  fix u
  show "(case repeatStepL f u of Inl y \<Rightarrow> y | Inr z \<Rightarrow> repeatP (fst z) f (snd z))
        = repeatP (fst u) f (snd u)"
    by (cases "fst u") (auto simp: repeatStepL_def split: option.splits)
 next
  show "\<And>u z. repeatStepL f u = Inr z \<Longrightarrow> fst z < fst u"
    by (auto simp: repeatStepL_def split: if_splits option.splits)
 next
  fix u z assume run: "repeatStepL f u = Inr z"
  obtain k xs where u: "u=(Suc k,xs)" using run
    by (cases u, case_tac a) (auto simp: repeatStepL_def)
  obtain ys where f: "f xs = Some ys" and z: "z=(k,ys)" using run
    by (auto simp: u repeatStepL_def split: option.splits)
  show "\<parallel>wire z\<parallel> \<le> \<parallel>wire u\<parallel>"
    using markup_suffix_cost[OF suffix[OF f]] by (simp add: u z)
 qed simp_all
 show ?thesis using C_comp[OF C_pair[OF count src] loop] by simp
qed

text \<open>Decide whether the current character belongs to the requested lexical class. The
  wire method applies this rule to matching goals.\<close>
lemma C_accepts [wired]: "A \<turnstile>\<^sub>C c \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. accepts a (c s))"
 by (cases a; simp only: accepts.simps; wire)

text \<open>Induct on the fixed lexical pattern to construct its matching program. Used in
  C_readP.\<close>
lemma C_patternL: "wire \<turnstile>\<^sub>C (\<lambda>xs. readP p xs)"
proof (induction p)
 case (Lit xs)
 show ?case unfolding readP.simps by (wire C_begins_lit)
next
 case (Test a)
 show ?case unfolding readP.simps by (wire)
next
 case (ThenP p q)
 have tail: "wire \<turnstile>\<^sub>C (\<lambda>xs. readP q (the (readP p xs)))"
   by (rule C_comp[OF C_the[OF ThenP.IH(1)] ThenP.IH(2)])
 show ?case
   unfolding readP.simps by (rule C_bind, rule ThenP.IH(1), rule tail)
next
 case (EitherP p q)
 show ?case
   unfolding readP.simps by (rule C_retry, rule EitherP.IH(1), rule EitherP.IH(2))
next
 case (StarP p)
 show ?case
   unfolding readP.simps by (rule C_Some,
        rule C_repeatP[OF C_length[OF C_id] C_id StarP.IH iRest_pattern])
next
 case (Through stop)
 show ?case unfolding readP.simps by (rule C_through[OF C_id])
qed

text \<open>Apply the pattern construction to a computed source word. The wire method applies
  this rule to matching goals.\<close>
lemma C_readP [wired]:
 "A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. readP p (xs s))" by (rule C_comp[OF _ C_patternL])

section \<open>Autolinks and the mail domain splitter\<close>

text \<open>Collect the current component and finished components while splitting text.\<close>
type_synonym splitGlyphStateL = "glyphs \<times> glyphs \<times> glyphs list"

text \<open>Advance the character split while preserving component boundaries.\<close>
definition splitGlyphStepL :: "nat \<Rightarrow> splitGlyphStateL \<Rightarrow> glyphs list + splitGlyphStateL" where
 "splitGlyphStepL sep s =
  (let xs = fst s; part = fst (snd s); acc = snd (snd s) in
   case xs of [] \<Rightarrow> Inl (rev (rev part # acc))
   | c#cs \<Rightarrow> if c=sep then Inr (cs,[],rev part # acc) else Inr (cs,c#part,acc))"

text \<open>Preserve the character cost when reversing a lexical accumulator. Used in
  splitGlyph_cost.\<close>
lemma markup_rev_cost:
 "\<parallel>wire (rev xs)\<parallel> = \<parallel>wire xs\<parallel>"
 unfolding wire_list_def
proof (induction xs)
 case Nil
 show ?case by simp
next
 case (Cons x xs)
 show ?case using Cons.IH listL_append_cost[of wire "rev xs" "[x]"] by (simp; arith)
qed

text \<open>Charge the pieces of a split string to the original word. Used in C_splitGlyphs.\<close>
lemma splitGlyph_cost:
 assumes "splitGlyphStepL sep u = Inr z"
 shows "\<parallel>wire z\<parallel> \<le> \<parallel>wire u\<parallel>"
proof -
 obtain xs part acc where u: "u=(xs,part,acc)" by (cases u) auto
 show ?thesis
 proof (cases xs)
  case Nil
  then show ?thesis using assms by (simp add: splitGlyphStepL_def u)
 next
  case (Cons c cs)
  then show ?thesis using assms bitsL_positive[of "wire c"]
    by (cases "c=sep") (auto simp: splitGlyphStepL_def u markup_rev_cost Let_def intro: bitsL_positive[unfolded Suc_le_eq[symmetric]])
 qed
qed

text \<open>Accumulate separated fields without duplicating the input text. The wire method
  applies this rule to matching goals.\<close>
lemma C_splitGlyphs [wired]:
 assumes src: "A \<turnstile>\<^sub>C xs" and part: "A \<turnstile>\<^sub>C ys" and rest: "A \<turnstile>\<^sub>C zs"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. splitGlyphs (xs s) sep (ys s) (zs s))"
proof -
 let ?f = "\<lambda>s. splitGlyphs (fst s) sep (fst (snd s)) (snd (snd s))"
 have step: "wire \<turnstile>\<^sub>C (splitGlyphStepL sep)" unfolding splitGlyphStepL_def by wire
 have loop: "wire \<turnstile>\<^sub>C ?f"
 proof (rule C_tail_id[OF step, where m="\<lambda>s. length (fst s)" and V="\<lambda>s. \<parallel>wire s\<parallel>" and K=1])
  fix u
  show "(case splitGlyphStepL sep u of Inl y \<Rightarrow> y | Inr z \<Rightarrow> ?f z) = ?f u"
    by (cases "fst u") (simp_all add: splitGlyphStepL_def split: if_splits)
 next
  fix u z assume "splitGlyphStepL sep u = Inr z"
  then show "length (fst z) < length (fst u)"
    by (cases "fst u") (auto simp: splitGlyphStepL_def Let_def split: if_splits)
 next
  show "\<And>u z. splitGlyphStepL sep u = Inr z \<Longrightarrow> \<parallel>wire z\<parallel> \<le> \<parallel>wire u\<parallel>"
    by (rule splitGlyph_cost)
 qed simp_all
 show ?thesis using C_comp[OF C_pair[OF src C_pair[OF part rest]] loop] by simp
qed

text \<open>Test the allowed characters and length of an autolink scheme. The wire method
  applies this rule to matching goals.\<close>
lemma C_scheme [wired]:
 "A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. scheme (xs s))"
 unfolding scheme_def by wire

text \<open>Check one domain component before accepting an email link. The wire method applies
  this rule to matching goals.\<close>
lemma C_dnsLabel [wired]:
 "A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. dnsLabel (xs s))"
 unfolding dnsLabel_def by wire

text \<open>Combine the local-part test and the checks on all domain components. The wire
  method applies this rule to matching goals.\<close>
lemma C_email [wired]:
 "A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. email (xs s))"
 unfolding email_def by wire

text \<open>Construct the autolink parser from its URI and email alternatives. The wire method
  applies this rule to matching goals.\<close>
theorem C_autoLink [wired]:
 "A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. autoLink (xs s))"
 unfolding autoLink_def by wire

section \<open>Block opening decisions\<close>

text \<open>The projections of each tagged record are total. A field unused
by a constructor has a fixed default, so inspecting a tag requires no
partial selectors. The input line and glyphs are never duplicated among
two fields of the same record.\<close>

text \<open>Represent the possible HTML end conditions by a discriminator and text.\<close>
fun endFieldsW :: "htmlEnd \<Rightarrow> nat \<times> glyphs" where
 "endFieldsW Verbatim = (0,[])"
| "endFieldsW (Until p) = (1,p)"
| "endFieldsW UntilBlank = (2,[])"

text \<open>Begin the structural encoding of htmlEnd so bounded programs can pass values of
  this type through the common tree interface.\<close>
instantiation htmlEnd :: coded
begin

text \<open>Encode the HTML end condition through its fields for use by the literal parser.\<close>
definition wire_htmlEnd where "wire e = wire (endFieldsW e)"

text \<open>Register the encoding of htmlEnd for type inference when wire is applied to a value
  of this type.\<close>
instance ..
end

text \<open>Read the discriminator and payload of an HTML end condition. Used in C_untilBlank.\<close>
lemma C_endFieldsW [wired]: "A \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. endFieldsW (f s))"
 unfolding wire_htmlEnd_def by assumption

text \<open>Build an HTML end condition from a fixed closing sequence. The wire method applies
  this rule to matching goals.\<close>
lemma C_Until [wired]: "A \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. Until (f s))"
 unfolding wire_htmlEnd_def endFieldsW.simps by wire

text \<open>Choose the termination test according to the HTML end discriminator. The wire
  method applies this rule to matching goals.\<close>
lemma C_case_htmlEnd [wired]:
 assumes e: "A \<turnstile>\<^sub>C e" and v: "A \<turnstile>\<^sub>C v" and u: "A \<turnstile>\<^sub>C (\<lambda>s. u s (snd (endFieldsW (e s))))" and b: "A \<turnstile>\<^sub>C b"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. case e s of Verbatim \<Rightarrow> v s | Until p \<Rightarrow> u s p | UntilBlank \<Rightarrow> b s)"
proof -
 have sel: "A \<turnstile>\<^sub>C (\<lambda>s. if fst (endFieldsW (e s)) = 0 then v s
     else if fst (endFieldsW (e s)) = 1 then u s (snd (endFieldsW (e s))) else b s)"
   by (wire e v u b)
 show ?thesis by (rule builds_change[OF sel], rename_tac s, case_tac "e s") simp_all
qed

text \<open>Expose the fields needed to distinguish indented, fenced and HTML blocks.\<close>
fun literalFieldsW :: "literal \<Rightarrow> nat \<times> nat \<times> nat \<times> nat \<times> glyphs \<times> htmlEnd" where
 "literalFieldsW Indented = (0,0,0,0,[],Verbatim)"
| "literalFieldsW (Fenced c k i xs) = (1,c,k,i,xs,Verbatim)"
| "literalFieldsW (HtmlBlock h) = (2,0,0,0,[],h)"

text \<open>Begin the structural encoding of literal so bounded programs can pass values of
  this type through the common tree interface.\<close>
instantiation literal :: coded
begin

text \<open>Encode a literal specification through its common field layout.\<close>
definition wire_literal where "wire a = wire (literalFieldsW a)"

text \<open>Register the encoding of literal for type inference when wire is applied to a value
  of this type.\<close>
instance ..
end

text \<open>Project the stored fields of a literal block specification. The wire method applies
  this rule to matching goals.\<close>
lemma C_literalFieldsW [wired]: "A \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. literalFieldsW (f s))"
 unfolding wire_literal_def by assumption

text \<open>Construct a fence specification with its marker and information string. The wire
  method applies this rule to matching goals.\<close>
lemma C_Fenced [wired]:
 "A \<turnstile>\<^sub>C c \<Longrightarrow> A \<turnstile>\<^sub>C k \<Longrightarrow> A \<turnstile>\<^sub>C i \<Longrightarrow> A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. Fenced (c s) (k s) (i s) (xs s))"
 unfolding wire_literal_def literalFieldsW.simps by wire

text \<open>Construct a literal HTML block from the chosen end condition. The wire method
  applies this rule to matching goals.\<close>
lemma C_HtmlBlock [wired]: "A \<turnstile>\<^sub>C h \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. HtmlBlock (h s))"
 unfolding wire_literal_def literalFieldsW.simps by wire

text \<open>Read the opening marker when testing a closing fence.\<close>
abbreviation fenceMarkW where "fenceMarkW a \<equiv> fst (snd (literalFieldsW a))"

text \<open>Recover the minimum length of a closing fence.\<close>
abbreviation fenceCountW where "fenceCountW a \<equiv> fst (snd (snd (literalFieldsW a)))"

text \<open>Recover the indentation to remove from code lines.\<close>
abbreviation fenceIndentW where "fenceIndentW a \<equiv> fst (snd (snd (snd (literalFieldsW a))))"

text \<open>Select the information string used by the code block constructor.\<close>
abbreviation fenceInfoW where "fenceInfoW a \<equiv> fst (snd (snd (snd (snd (literalFieldsW a)))))"

text \<open>Extract the end condition when processing HTML literal lines.\<close>
abbreviation htmlEndW where "htmlEndW a \<equiv> snd (snd (snd (snd (snd (literalFieldsW a)))))"

text \<open>Select the indentation, fence or HTML branch of literal processing. The wire method
  applies this rule to matching goals.\<close>
lemma C_case_literal [wired]:
 assumes a: "A \<turnstile>\<^sub>C a" and i: "A \<turnstile>\<^sub>C i"
   and f: "A \<turnstile>\<^sub>C (\<lambda>s. f s (fenceMarkW (a s)) (fenceCountW (a s))
       (fenceIndentW (a s)) (fenceInfoW (a s)))"
   and h: "A \<turnstile>\<^sub>C (\<lambda>s. h s (htmlEndW (a s)))"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. case a s of Indented \<Rightarrow> i s | Fenced c k n xs \<Rightarrow> f s c k n xs | HtmlBlock e \<Rightarrow> h s e)"
proof -
 have sel: "A \<turnstile>\<^sub>C (\<lambda>s. if fst (literalFieldsW (a s)) = 0 then i s
     else if fst (literalFieldsW (a s)) = 1 then
       f s (fenceMarkW (a s)) (fenceCountW (a s)) (fenceIndentW (a s)) (fenceInfoW (a s))
     else h s (htmlEndW (a s)))" by (wire a i f h)
 show ?thesis by (rule builds_change[OF sel], rename_tac s, case_tac "a s") simp_all
qed

text \<open>Flatten the alternatives of a block opener into a uniform tuple.\<close>
fun openerFieldsW :: "opener \<Rightarrow> nat \<times> literal \<times> line \<times> nat \<times> nat option \<times> nat \<times> glyphs" where
 "openerFieldsW BlankLine = (0,Indented,Line 0 [],0,None,0,[])"
| "openerFieldsW (Literal a) = (1,a,Line 0 [],0,None,0,[])"
| "openerFieldsW (Quoted q) = (2,Indented,q,0,None,0,[])"
| "openerFieldsW (Heading k xs) = (3,Indented,Line 0 [],k,None,0,xs)"
| "openerFieldsW (Underline k) = (4,Indented,Line 0 [],k,None,0,[])"
| "openerFieldsW RuleLine = (5,Indented,Line 0 [],0,None,0,[])"
| "openerFieldsW (Item c a w q) = (6,Indented,q,c,a,w,[])"
| "openerFieldsW Prose = (7,Indented,Line 0 [],0,None,0,[])"

text \<open>Begin the structural encoding of opener so bounded programs can pass values of this
  type through the common tree interface.\<close>
instantiation opener :: coded
begin

text \<open>Use the opener tuple to pass the selected block start to a bounded program.\<close>
definition wire_opener where "wire a = wire (openerFieldsW a)"

text \<open>Register the encoding of opener for type inference when wire is applied to a value
  of this type.\<close>
instance ..
end

text \<open>Recover the argument tuple of the chosen opener. The wire method applies this rule
  to matching goals.\<close>
lemma C_openerFieldsW [wired]: "A \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. openerFieldsW (f s))"
 unfolding wire_opener_def by assumption

text \<open>Wrap a literal specification as an opener. The wire method applies this rule to
  matching goals.\<close>
lemma C_Literal [wired]: "A \<turnstile>\<^sub>C a \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. Literal (a s))"
 unfolding wire_opener_def openerFieldsW.simps by wire

text \<open>Build a quote opening with the partially consumed line. The wire method applies
  this rule to matching goals.\<close>
lemma C_Quoted [wired]: "A \<turnstile>\<^sub>C q \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. Quoted (q s))"
 unfolding wire_opener_def openerFieldsW.simps by wire

text \<open>Build a heading opening from its level and text. The wire method applies this rule
  to matching goals.\<close>
lemma C_Heading [wired]: "A \<turnstile>\<^sub>C k \<Longrightarrow> A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. Heading (k s) (xs s))"
 unfolding wire_opener_def openerFieldsW.simps by wire

text \<open>Record the level of a possible setext heading. The wire method applies this rule to
  matching goals.\<close>
lemma C_Underline [wired]: "A \<turnstile>\<^sub>C k \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. Underline (k s))"
 unfolding wire_opener_def openerFieldsW.simps by wire

text \<open>Combine list kind, start, width and remaining line into an item opener. The wire
  method applies this rule to matching goals.\<close>
lemma C_Item [wired]:
 "A \<turnstile>\<^sub>C c \<Longrightarrow> A \<turnstile>\<^sub>C a \<Longrightarrow> A \<turnstile>\<^sub>C w \<Longrightarrow> A \<turnstile>\<^sub>C q \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. Item (c s) (a s) (w s) (q s))"
 unfolding wire_opener_def openerFieldsW.simps by wire

text \<open>Read the discriminator before selecting opener-specific fields.\<close>
abbreviation opTagW where "opTagW p \<equiv> fst (openerFieldsW p)"

text \<open>Select the literal specification for a literal opener.\<close>
abbreviation opLitW where "opLitW p \<equiv> fst (snd (openerFieldsW p))"

text \<open>Obtain the remaining line for container descent.\<close>
abbreviation opLineW where "opLineW p \<equiv> fst (snd (snd (openerFieldsW p)))"

text \<open>Read the numeric parameter of the selected opener.\<close>
abbreviation opNumW where "opNumW p \<equiv> fst (snd (snd (snd (openerFieldsW p))))"

text \<open>Obtain the optional start value of an ordered list.\<close>
abbreviation opStartW where "opStartW p \<equiv> fst (snd (snd (snd (snd (openerFieldsW p)))))"

text \<open>Read the item indentation from the opener representation before entering its child
  context.\<close>
abbreviation opWidthW where "opWidthW p \<equiv> fst (snd (snd (snd (snd (snd (openerFieldsW p))))))"

text \<open>Select the textual payload carried by a heading or other textual opener.\<close>
abbreviation opTextW where "opTextW p \<equiv> snd (snd (snd (snd (snd (snd (openerFieldsW p))))))"

text \<open>Dispatch on the encoded block opener and recover the relevant arguments. The wire
  method applies this rule to matching goals.\<close>
lemma C_case_opener [wired]:
 assumes p: "A \<turnstile>\<^sub>C p" and b: "A \<turnstile>\<^sub>C b" and a: "A \<turnstile>\<^sub>C (\<lambda>s. a s (opLitW (p s)))"
   and q: "A \<turnstile>\<^sub>C (\<lambda>s. q s (opLineW (p s)))" and h: "A \<turnstile>\<^sub>C (\<lambda>s. h s (opNumW (p s)) (opTextW (p s)))"
   and u: "A \<turnstile>\<^sub>C (\<lambda>s. u s (opNumW (p s)))" and r: "A \<turnstile>\<^sub>C r"
   and i: "A \<turnstile>\<^sub>C (\<lambda>s. i s (opNumW (p s)) (opStartW (p s)) (opWidthW (p s)) (opLineW (p s)))"
   and z: "A \<turnstile>\<^sub>C z"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. case p s of BlankLine \<Rightarrow> b s | Literal x \<Rightarrow> a s x | Quoted l \<Rightarrow> q s l
    | Heading n xs \<Rightarrow> h s n xs | Underline n \<Rightarrow> u s n | RuleLine \<Rightarrow> r s
    | Item c start w l \<Rightarrow> i s c start w l | Prose \<Rightarrow> z s)"
proof -
 have sel: "A \<turnstile>\<^sub>C (\<lambda>s. if opTagW (p s)=0 then b s
     else if opTagW (p s)=1 then a s (opLitW (p s))
     else if opTagW (p s)=2 then q s (opLineW (p s))
     else if opTagW (p s)=3 then h s (opNumW (p s)) (opTextW (p s))
     else if opTagW (p s)=4 then u s (opNumW (p s))
     else if opTagW (p s)=5 then r s
     else if opTagW (p s)=6 then i s (opNumW (p s)) (opStartW (p s)) (opWidthW (p s)) (opLineW (p s))
     else z s)" by (wire p b a q h u r i z)
 show ?thesis by (rule builds_change[OF sel], rename_tac s, case_tac "p s") simp_all
qed

section \<open>Recognition of the line prefixes\<close>

text \<open>Compute the bounded list marker number from its digits. Used in C_listMarker.\<close>
lemma C_marker_number:
 assumes "A \<turnstile>\<^sub>C xs"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. number 10 (takeWhile digit (take 10 (xs s))))"
 unfolding number_def
 by (rule C_ref_digitsL[where k=10]) (wire, wire assms, rule entity_prefix_lengthL)

text \<open>Test the special starting value permitted for paragraph interruption. Used in
  C_listMarker.\<close>
lemma C_start_one:
 fixes n :: "'s \<Rightarrow> nat option"
 assumes "A \<turnstile>\<^sub>C n"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. n s = Some 1)"
 by (rule builds_change[OF C_if[OF C_none[OF assms] C_const[where a=False]
          C_eq_nat[OF C_the[OF assms] C_const[where a=1]]]],
     rename_tac s, case_tac "n s") simp_all

text \<open>Recognize an item and calculate its required body indentation. The wire method
  applies this rule to matching goals.\<close>
lemma C_listMarker [wired]:
 "A \<turnstile>\<^sub>C l \<Longrightarrow> A \<turnstile>\<^sub>C r \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. listMarker (l s) (r s))"
 unfolding listMarker_def by (wire C_start_one C_marker_number)

text \<open>Parse an ATX heading using bounded marker and text operations. The wire method
  applies this rule to matching goals.\<close>
lemma C_atx [wired]: "A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. atx (xs s))"
 unfolding atx_def by wire

text \<open>Identify a fence and retain its parameters for literal processing. The wire method
  applies this rule to matching goals.\<close>
lemma C_fence [wired]:
 "A \<turnstile>\<^sub>C i \<Longrightarrow> A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. fence t (i s) (xs s))"
 unfolding fence_def by (wire C_takeWhile[where p="(=)"])

text \<open>Test for a setext underline and recover its level. The wire method applies this
  rule to matching goals.\<close>
lemma C_setext [wired]:
 "A \<turnstile>\<^sub>C a \<Longrightarrow> A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. setext (a s) (xs s))"
 unfolding setext_def by (wire C_dropWhile[where p="(=)"])

text \<open>Check the repeated marker and permitted spacing of a thematic break. The wire
  method applies this rule to matching goals.\<close>
lemma C_thematic [wired]:
 "A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. thematic (xs s))"
 unfolding thematic_def
 by (wire C_filter[where p="(=)"] C_list_all[where p="\<lambda>c d. c=d \<or> horizontal d"])

section \<open>Termination of HTML blocks\<close>

text \<open>The closing delimiter of an HTML block may be supplied on the
work tape. While searching, each iteration retains the delimiter and
drops one character from the remaining input.\<close>

text \<open>Use the terminator program on a computed input word. The wire method applies this
  rule to matching goals.\<close>
lemma C_through_word [wired]:
 assumes xs: "A \<turnstile>\<^sub>C xs" and stop: "A \<turnstile>\<^sub>C p"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. through (xs s) (p s))"
proof -
 let ?step = "\<lambda>s::glyphs \<times> glyphs.
    if fst s=[] then Inl None else if begins (snd s) (fst s)
    then Inl (Some (drop (length (snd s)) (fst s))) else Inr (tl (fst s),snd s)"
 let ?f = "\<lambda>s::glyphs \<times> glyphs. through (fst s) (snd s)"
 have step: "wire \<turnstile>\<^sub>C ?step" by wire
 have search: "wire \<turnstile>\<^sub>C ?f"
 proof (rule C_tail_decreasing[OF step])
  fix u show "(case ?step u of Inl y \<Rightarrow> y | Inr z \<Rightarrow> ?f z) = ?f u" by (cases "fst u") simp_all
 next
  fix u z
  show "?step u = Inr z \<Longrightarrow> \<parallel>wire z\<parallel> < \<parallel>wire u\<parallel>"
    by (cases u, rename_tac xs p, case_tac xs) (auto split: if_splits)
 qed
 show ?thesis using C_comp[OF C_pair[OF xs stop] search] by simp
qed

text \<open>Decide whether the active HTML block ends on this line. The wire method applies
  this rule to matching goals.\<close>
lemma C_htmlCloses [wired]:
 assumes e: "A \<turnstile>\<^sub>C e" and xs: "A \<turnstile>\<^sub>C xs"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. htmlCloses (e s) (xs s))"
proof -
 have ver: "A \<turnstile>\<^sub>C (\<lambda>s. list_ex
       (\<lambda>p. through (map lower (xs s)) ([60,47] @ p @ [62]) \<noteq> None) verbatimTags)"
   by (rule C_list_ex[where p="\<lambda>ys p. through (map lower ys) ([60,47] @ p @ [62]) \<noteq> None",
                      OF xs C_const]) wire
 have eq: "htmlCloses stop ys = (case stop of
     Verbatim \<Rightarrow> list_ex (\<lambda>p. through (map lower ys) ([60,47] @ p @ [62]) \<noteq> None) verbatimTags
   | Until p \<Rightarrow> through ys p \<noteq> None | UntilBlank \<Rightarrow> False)" for stop ys
   by (cases stop) simp_all
 show ?thesis unfolding eq by (wire ver e xs)
qed

text \<open>Recognize a successful tag match with an empty remainder so block dispatch can
  require a complete match. Used in C_htmlStart.\<close>
lemma C_tag_end:
 fixes xs :: "'s \<Rightarrow> 'a::coded list option"
 assumes h: "A \<turnstile>\<^sub>C xs"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. xs s = Some [])"
 by (rule builds_change[OF C_if[OF C_none[OF h] C_const[where a=False] C_null[OF C_the[OF h]]]],
     rename_tac s, case_tac "xs s") simp_all

text \<open>Select the applicable HTML block termination convention. The wire method applies
  this rule to matching goals.\<close>
lemma C_htmlStart [wired]:
 "A \<turnstile>\<^sub>C interrupt \<Longrightarrow> A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. htmlStart (interrupt s) (xs s))"
 unfolding htmlStart_def by (wire C_tag_end)

text \<open>Respect the precedence of the possible block starters under the current context.
  The wire method applies this rule to matching goals.\<close>
theorem C_openLine [wired]:
 "A \<turnstile>\<^sub>C i \<Longrightarrow> A \<turnstile>\<^sub>C p \<Longrightarrow> A \<turnstile>\<^sub>C l \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. openLine t (i s) (p s) (l s))"
 unfolding openLine_def id_def comp_def by wire

section \<open>Literal block lines\<close>

text \<open>Represent the possible literal actions by a tag and their retained text.\<close>
fun actionFieldsW :: "action \<Rightarrow> nat \<times> glyphs" where
 "actionFieldsW (Keep xs) = (0,xs)"
| "actionFieldsW (FinalLine xs) = (1,xs)"
| "actionFieldsW CloseFence = (2,[])"
| "actionFieldsW Leave = (3,[])"

text \<open>Begin the structural encoding of action so bounded programs can pass values of this
  type through the common tree interface.\<close>
instantiation action :: coded
begin

text \<open>Encode a literal line decision for use in bounded iteration.\<close>
definition wire_action where "wire a = wire (actionFieldsW a)"

text \<open>Register the encoding of action for type inference when wire is applied to a value
  of this type.\<close>
instance ..
end

text \<open>Expose the tag and payload of a literal action. The wire method applies this rule
  to matching goals.\<close>
lemma C_actionFieldsW [wired]: "A \<turnstile>\<^sub>C a \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. actionFieldsW (a s))"
 unfolding wire_action_def by assumption

text \<open>Construct the action that retains text and continues the literal body. The wire
  method applies this rule to matching goals.\<close>
lemma C_Keep [wired]: "A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. Keep (xs s))"
 unfolding wire_action_def actionFieldsW.simps by wire

text \<open>Construct an action for the final retained line. The wire method applies this rule
  to matching goals.\<close>
lemma C_FinalLine [wired]: "A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. FinalLine (xs s))"
 unfolding wire_action_def actionFieldsW.simps by wire

text \<open>Dispatch on the encoded literal action when deciding whether to continue. The wire
  method applies this rule to matching goals.\<close>
lemma C_case_action [wired]:
 assumes a: "A \<turnstile>\<^sub>C a" and k: "A \<turnstile>\<^sub>C (\<lambda>s. k s (snd (actionFieldsW (a s))))"
  and f: "A \<turnstile>\<^sub>C (\<lambda>s. f s (snd (actionFieldsW (a s))))" and c: "A \<turnstile>\<^sub>C c" and l: "A \<turnstile>\<^sub>C l"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. case a s of
           Keep xs \<Rightarrow> k s xs | FinalLine xs \<Rightarrow> f s xs | CloseFence \<Rightarrow> c s | Leave \<Rightarrow> l s)"
proof -
 have sel: "A \<turnstile>\<^sub>C (\<lambda>s. if fst (actionFieldsW (a s))=0 then k s (snd (actionFieldsW (a s)))
       else if fst (actionFieldsW (a s))=1 then f s (snd (actionFieldsW (a s)))
       else if fst (actionFieldsW (a s))=2 then c s else l s)" by (wire a k f c l)
 show ?thesis by (rule builds_change[OF sel], rename_tac s, case_tac "a s") simp_all
qed

text \<open>Test the blank-line termination case of an HTML block. The wire method applies this
  rule to matching goals.\<close>
lemma C_untilBlank [wired]: "A \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. f s = UntilBlank)"
 by (rule builds_change[OF C_eq_nat[OF C_fst[OF C_endFieldsW] C_const[where a=2]]],
     assumption, rename_tac s, case_tac "f s") simp_all

text \<open>Select the appropriate action for the current literal block and line. The wire
  method applies this rule to matching goals.\<close>
lemma C_literalAction [wired]:
 assumes "A \<turnstile>\<^sub>C k" "A \<turnstile>\<^sub>C l"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. literalAction (k s) (l s))"
proof -
 have eq: "literalAction a x = (case a of
     Indented \<Rightarrow> (let p = strip 4 x in
       if column p < column x + 4 \<and> \<not> blank p then Leave else Keep (content p))
   | Fenced c n i info \<Rightarrow>
       (let xs=content (strip 3 x); w=length (runOf c xs) in
        if w\<ge>n \<and> list_all horizontal (drop w xs) then CloseFence else Keep (content (strip i x)))
   | HtmlBlock e \<Rightarrow>
       (if e=UntilBlank \<and> blank x then Leave
        else if htmlCloses e (content x) then FinalLine (content x) else Keep (content x)))"
   for a x by (cases a) simp_all
 show ?thesis unfolding eq by (wire assms C_takeWhile[where p="(=)"])
qed

text \<open>Apply the saved first line or the container path before classifying literal
  content.\<close>
definition literalLineW where
 "literalLineW x path kind fl =
   (let (l,present) = (case fl of Some p \<Rightarrow> (p,True) | None \<Rightarrow> view path (Line 0 x))
    in if present then literalAction kind l else Leave)"

text \<open>Choose the saved or newly viewed line before running literal dispatch. The wire
  method applies this rule to matching goals.\<close>
lemma C_literalLineW [wired]:
 "A \<turnstile>\<^sub>C x \<Longrightarrow> A \<turnstile>\<^sub>C p \<Longrightarrow> A \<turnstile>\<^sub>C k \<Longrightarrow> A \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. literalLineW (x s) (p s) (k s) (f s))"
 unfolding literalLineW_def by wire

text \<open>Retain the source, path, literal parameters and accumulated lines across steps.\<close>
type_synonym literalStateW = "linesCM \<times> pathCM \<times> literal \<times> line option \<times> linesCM"

text \<open>Decide whether to consume another literal line or finish the body.\<close>
definition literalStepW :: "literalStateW \<Rightarrow> (linesCM \<times> linesCM) + literalStateW" where
 "literalStepW s = (case s of (src,path,kind,fl,acc) \<Rightarrow> case src of
    [] \<Rightarrow> Inl (acc,[])
  | x#xs \<Rightarrow> (case literalLineW x path kind fl of
     Keep y \<Rightarrow> Inr (xs,path,kind,None,y#acc)
   | FinalLine y \<Rightarrow> Inl (y#acc,xs)
   | CloseFence \<Rightarrow> Inl (acc,xs)
   | Leave \<Rightarrow> Inl (acc,x#xs)))"

text \<open>Compute one bounded transition of the literal body loop. Used in C_literalBody.\<close>
lemma C_literalStepW: "wire \<turnstile>\<^sub>C literalStepW" unfolding literalStepW_def by wire

section \<open>Storage for the live lines and the accumulated prefix\<close>

text \<open>Pay for interpreting a line through its container path. Used in literalLine_payW.\<close>
lemma view_payW:
 assumes "view path l = (q,present)"
 shows "linePay q \<le> linePay l"
 using assms
proof (induction path arbitrary: l)
 case Nil then show ?case by simp
next
 case (Cons f fs)
 show ?case
 proof (cases "peel f l")
  case None then show ?thesis using Cons.prems by simp
 next
  case (Some p)
  have h: "view fs p=(q,present)" using Cons.prems Some by simp
  show ?thesis by (rule order_trans[OF Cons.IH[OF h] linePay_peel[OF Some]])
 qed
qed

text \<open>Bound the material retained when a literal line is kept. Used in literalLine_payW.\<close>
lemma kept_payW:
 assumes "literalAction k l = Keep xs"
 shows "\<parallel>wire xs\<parallel> \<le> linePay l"
proof -
 have raw: "\<parallel>wire (content p)\<parallel> \<le> linePay p" for p
    using glyphPay_bound[of "content p"] by (simp add: linePay_def)
 have strip: "\<parallel>wire (content (strip i l))\<parallel> \<le> linePay l" for i
   by (rule order_trans[OF raw linePay_strip])
 show ?thesis using assms by (cases k)
   (auto simp: Let_def split: if_splits intro: strip raw)
qed

text \<open>Charge the remaining rows for their structural encoding.\<close>
primrec rowPayW :: "linesCM \<Rightarrow> nat" where
 "rowPayW [] = 1"
| "rowPayW (x#xs) = 3 + glyphPay x + rowPayW xs"

text \<open>Allow for the optional first line already exposed by the opener.\<close>
fun initialPayW :: "line option \<Rightarrow> nat" where
 "initialPayW None = 1"
| "initialPayW (Some p) = 2 + linePay p"

text \<open>Compare the row allowance with the cost of its structural representation. Used in
  literalPayW_bound.\<close>
lemma rowPayW_bound:
 "\<parallel>wire xs\<parallel> \<le> rowPayW xs \<and> rowPayW xs \<le> 14 * \<parallel>wire xs\<parallel>"
proof (induction xs)
 case Nil then show ?case by simp
next
 case (Cons x xs) show ?case using Cons.IH glyphPay_bound[of x] by (simp; arith)
qed

text \<open>Relate the first-line allowance to the initial literal state. Used in
  literalPayW_bound.\<close>
lemma initialPayW_bound:
 "\<parallel>wire f\<parallel> \<le> initialPayW f \<and> initialPayW f \<le> 14 * \<parallel>wire f\<parallel>"
proof (cases f)
 case None then show ?thesis by simp
next
 case (Some p) show ?thesis using linePay_bound[of p] by (simp add: Some; arith)
qed

text \<open>Combine unread rows and retained literal fields into a loop budget.\<close>
definition literalPayW where
 "literalPayW s = (case s of (src,path::pathCM,k::literal,fl,acc::linesCM) \<Rightarrow>
     4 + rowPayW src + \<parallel>wire path\<parallel> + \<parallel>wire k\<parallel> + initialPayW fl + \<parallel>wire acc\<parallel>)"

text \<open>Bound the combined literal allowance by the input code. Used in C_literalBody.\<close>
lemma literalPayW_bound:
 "\<parallel>wire s\<parallel> \<le> literalPayW s \<and> literalPayW s \<le> 14 * \<parallel>wire s\<parallel>"
proof -
 obtain src path k fl acc where h: "s=(src,path,k,fl,acc)" by (cases s) auto
 show ?thesis using rowPayW_bound[of src] initialPayW_bound[of fl]
   by (simp add: literalPayW_def h; arith)
qed

text \<open>Charge the selected literal line action to the current row. Used in
  literal_transferW.\<close>
lemma literalLine_payW:
 assumes kept: "literalLineW x path k fl = Keep y"
 shows "\<parallel>wire y\<parallel> \<le> 1 + glyphPay x + initialPayW fl"
proof (cases fl)
 case None
 obtain q b where h: "view path (Line 0 x) = (q,b)" by (cases "view path (Line 0 x)") simp
 have keep: "literalAction k q = Keep y"
   using kept None h by (cases b) (simp_all add: literalLineW_def)
 show ?thesis by (rule order_trans[OF kept_payW[OF keep] order_trans[OF view_payW[OF h]]])
    (simp add: linePay_def None)
next
 case (Some q)
 have keep: "literalAction k q = Keep y" using kept Some by (simp add: literalLineW_def)
 show ?thesis by (rule order_trans[OF kept_payW[OF keep]]) (simp add: Some)
qed

text \<open>Transfer the charge from unread rows to accumulated literal content. Used in
  C_literalBody.\<close>
lemma literal_transferW:
 assumes "literalStepW u=Inr z"
 shows "length (fst z) < length (fst u) \<and> literalPayW z \<le> literalPayW u"
proof -
 obtain src path k fl acc where h: "u=(src,path,k,fl,acc)" by (cases u) auto
 show ?thesis
 proof (cases src)
  case Nil then show ?thesis using assms by (simp add: h literalStepW_def)
 next
  case (Cons x xs)
  obtain y where kept: "literalLineW x path k fl=Keep y"
   and z: "z=(xs,path,k,None,y#acc)" using assms
   by (cases "literalLineW x path k fl") (auto simp: h Cons literalStepW_def)
  show ?thesis using literalLine_payW[OF kept] by (simp add: z h Cons literalPayW_def; arith)
 qed
qed

text \<open>Iterate literal collection within the allowance for retained and unread rows. The
  wire method applies this rule to matching goals.\<close>
lemma C_literalBody [wired]:
 assumes src: "A \<turnstile>\<^sub>C src" and path: "A \<turnstile>\<^sub>C path" and kind: "A \<turnstile>\<^sub>C k" and first: "A \<turnstile>\<^sub>C fl" and acc: "A \<turnstile>\<^sub>C acc"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. literalBody (src s) (path s) (k s) (fl s) (acc s))"
proof -
 let ?f = "\<lambda>s::literalStateW. case s of (xs,p,a,f,ys) \<Rightarrow> literalBody xs p a f ys"
 have run: "wire \<turnstile>\<^sub>C ?f"
 proof (rule C_tail_id[OF C_literalStepW, where m="\<lambda>s. length (fst s)" and V=literalPayW and K=14])
  fix u :: literalStateW
  obtain xs p a f ys where h: "u=(xs,p,a,f,ys)" by (cases u) auto
  show "(case literalStepW u of Inl y \<Rightarrow> y | Inr z \<Rightarrow> ?f z) = ?f u"
    by (cases xs) (simp_all add: h literalStepW_def literalLineW_def Let_def
       split: prod.splits action.splits)
 next
  fix u z show "literalStepW u = Inr z \<Longrightarrow> length (fst z) < length (fst u)"
    by (rule conjunct1[OF literal_transferW])
 next
  fix u show "\<parallel>wire u\<parallel> \<le> literalPayW u" by (rule conjunct1[OF literalPayW_bound])
 next
  fix u z show "literalStepW u=Inr z \<Longrightarrow> literalPayW z \<le> literalPayW u"
    by (rule conjunct2[OF literal_transferW])
 next
  fix u show "literalPayW u \<le> 14 * \<parallel>wire u\<parallel>" by (rule conjunct2[OF literalPayW_bound])
 qed
 have init: "A \<turnstile>\<^sub>C (\<lambda>s. (src s,path s,k s,fl s,acc s))" by (wire assms)
 show ?thesis using C_comp[OF init run] by simp
qed

text \<open>Obtain the text retained for a physical line. The wire method applies this rule to
  matching goals.\<close>
lemma C_lineText [wired]: "A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. lineText (xs s))"
 unfolding lineText_def by wire

text \<open>Combine the literal body and metadata to return a leaf. The wire method applies
  this rule to matching goals.\<close>
theorem C_literalLeaf [wired]:
 "A \<turnstile>\<^sub>C p \<Longrightarrow> A \<turnstile>\<^sub>C k \<Longrightarrow> A \<turnstile>\<^sub>C l \<Longrightarrow> A \<turnstile>\<^sub>C xs \<Longrightarrow>
   A \<turnstile>\<^sub>C (\<lambda>s. literalLeaf (p s) (k s) (l s) (xs s))"
 unfolding literalLeaf_def by wire

section \<open>Paragraph continuations and setext headings\<close>

text \<open>The previous definition tape is a suffix of the updated one.
Only the newly read entries must be charged to the current paragraph.
This avoids multiplying the bound for old entries at every setext line.\<close>

text \<open>Identify the suffix remaining after successive definitions. Used in
  collect_suffixW.\<close>
lemma definitions_suffixW:
 "definitions n t (ds @ tail) xs =
   (fst (definitions n t ds xs) @ tail, snd (definitions n t ds xs))"
 by (induction n arbitrary: ds xs) (simp_all del: append_Cons add: append_Cons[symmetric] split: option.splits prod.splits)

text \<open>Recover the unconsumed suffix of the paragraph after collecting definitions. Used
  in collect_chargeW.\<close>
lemma collect_suffixW:
 "fst (collectDefs t ds acc) = fst (collectDefs t [] acc) @ ds"
 using definitions_suffixW[of "length acc" t "[]" ds "joinLines (rev acc)"]
 by (simp add: collectDefs_def)

text \<open>Charge the resulting definitions and paragraph remainder together. Used in
  C_paragraphResultW.\<close>
lemma collect_chargeW:
 obtains K where "\<And>ds acc. \<parallel>wire (fst (collectDefs t ds acc))\<parallel> \<le>
                           \<parallel>wire ds\<parallel> + K * \<parallel>wire acc\<parallel>"
proof -
 have fresh: "wire \<turnstile>\<^sub>C (\<lambda>acc. fst (collectDefs t [] acc))" by wire
 obtain K where bound: "\<And>acc. \<parallel>wire (fst (collectDefs t [] acc))\<parallel> \<le> K * \<parallel>wire acc\<parallel>"
   using wire_result_boundW[OF fresh] by blast
 show thesis
 proof (rule that[of K])
  fix ds acc
  let ?env = "fst (collectDefs t [] acc)"
  show "\<parallel>wire (fst (collectDefs t ds acc))\<parallel> \<le> \<parallel>wire ds\<parallel> + K * \<parallel>wire acc\<parallel>"
    apply (subst collect_suffixW)
    using listL_append_cost[of wire ?env ds] bound[of acc] by (simp only: wire_list_def; arith)
 qed
qed

text \<open>Control the cost of applying the inherited path to a paragraph row. Used in
  prose_chargeW.\<close>
lemma view_chargeW:
 "linePay (fst (view path l)) \<le> linePay l"
proof (induction path arbitrary: l)
 case Nil show ?case by simp
next
 case (Cons f fs)
 show ?case
 proof (cases "peel f l")
   case None then show ?thesis by simp
 next
   case (Some q)
   then show ?thesis using Cons.IH[of q] linePay_peel[OF Some] by simp
 qed
qed

text \<open>Pay for the new text retained by a paragraph continuation. Used in paragraph_moreW.\<close>
lemma prose_chargeW:
 assumes h: "view path (Line 0 x) = (l,present)"
 shows "refSizeW (dropWhile white (content l)) + 2 \<le> 20 * Suc (refSizeW x)"
proof -
 have p: "linePay l \<le> linePay (Line 0 x)"
   using view_chargeW[of path "Line 0 x"] by (simp add: h)
 have d: "refSizeW (dropWhile white (content l)) \<le> refSizeW (content l)"
   by (rule refTailW[OF ref_tail_dwhile])
 show ?thesis using p d glyphPay_bound[of "content l"] glyphPay_bound[of x]
   by (simp add: linePay_def; arith)
qed

text \<open>Finalize a paragraph with its definitions and unconsumed source. The wire method
  applies this rule to matching goals.\<close>
lemma C_endParagraph [wired]:
 "A \<turnstile>\<^sub>C ds \<Longrightarrow> A \<turnstile>\<^sub>C acc \<Longrightarrow> A \<turnstile>\<^sub>C rest \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. endParagraph t (ds s) (acc s) (rest s))"
 unfolding endParagraph_def by wire

text \<open>Save the unread lines, path, reference tape and accumulated paragraph.\<close>
type_synonym paragraphStateW = "linesCM \<times> pathCM \<times> tape \<times> linesCM"

text \<open>Advance paragraph recognition or return a completed leaf result.\<close>
definition paragraphStepW :: "tables \<Rightarrow> paragraphStateW \<Rightarrow> leafResult + paragraphStateW" where
 "paragraphStepW t = (\<lambda>(rows,path,ds,acc).
   case rows of [] \<Rightarrow> Inl (endParagraph t ds acc [])
   | x#xs \<Rightarrow>
     (let (l,present) = view path (Line 0 x); body = dropWhile white (content l)
      in case openLine t True present l of
       Prose \<Rightarrow> Inr (xs,path,ds,body#acc)
     | Underline k \<Rightarrow> (let (env,txt) = collectDefs t ds acc in
         if txt=[] then Inr (xs,path,env,[body]) else Inl (Some (Header k txt),env,xs))
     | _ \<Rightarrow> Inl (endParagraph t ds acc (x#xs))))"

text \<open>Compute one transition of the paragraph state machine. Used in C_paragraphResultW.\<close>
lemma C_paragraphStepW: "wire \<turnstile>\<^sub>C (paragraphStepW t)"
 unfolding paragraphStepW_def by wire

text \<open>Interpret a paragraph state by the result of completing its parse.\<close>
definition paragraphResultW where
 "paragraphResultW t = (\<lambda>(rows,path,ds,acc). parseParagraph rows t path ds acc)"

text \<open>Preserve the final paragraph result across one explicit step. Used in
  C_paragraphResultW.\<close>
lemma paragraph_step_resultW:
 "(case paragraphStepW t u of Inl y \<Rightarrow> y | Inr z \<Rightarrow> paragraphResultW t z)
     = paragraphResultW t u" by (cases u, rename_tac rows path ds acc, case_tac rows)
    (simp_all add: paragraphStepW_def paragraphResultW_def Let_def
                split: prod.splits opener.splits if_splits)

text \<open>Track progress and remaining credit when a paragraph continues. Used in
  paragraph_spaceW.\<close>
lemma paragraph_moreW:
 assumes h: "paragraphStepW t u = Inr z"
 obtains x xs path ds acc body where
    "u=(x#xs,path,ds,acc)"
    "refSizeW body + 2 \<le> 20 * Suc (refSizeW x)"
    "z=(xs,path,ds,body#acc) \<or> z=(xs,path,fst (collectDefs t ds acc),[body])"
proof -
 obtain rows path ds acc where eq: "u=(rows,path,ds,acc)" by (cases u)
 obtain x xs where r: "rows=x#xs"
   using h unfolding eq paragraphStepW_def by (cases rows) auto
 obtain l present where v: "view path (Line 0 x) = (l,present)" by (cases "view path (Line 0 x)")
 obtain env rest where c: "collectDefs t ds acc = (env,rest)" by (cases "collectDefs t ds acc")
 show thesis
   apply (rule that[OF eq[unfolded r] prose_chargeW[OF v]])
   using h unfolding eq r paragraphStepW_def
   by (cases "openLine t True present l") (auto simp: v c Let_def split: if_splits)
qed

text \<open>One unit of work on a row reserves its expanded text and the
cost of adding the resulting definitions to the tape. When a setext
line follows definitions alone, that line starts a new accumulator.
The credit for the preceding accumulator then pays for the new entries.\<close>

text \<open>Account jointly for paragraph text, definitions and unconsumed rows.\<close>
definition paragraphSpaceW :: "nat \<Rightarrow> paragraphStateW \<Rightarrow> nat" where
 "paragraphSpaceW K = (\<lambda>(rows,path,ds,acc).
   (20 * Suc K) * \<parallel>wire rows\<parallel> + \<parallel>wire path\<parallel>
    + \<parallel>wire ds\<parallel> + Suc K * \<parallel>wire acc\<parallel> + 3)"

text \<open>Keep the paragraph iteration within its allocated space. Used in
  C_paragraphResultW.\<close>
lemma paragraph_spaceW:
 assumes h: "paragraphStepW t u = Inr z"
   and env: "\<And>ds acc. \<parallel>wire (fst (collectDefs t ds acc))\<parallel> \<le> \<parallel>wire ds\<parallel> + K * \<parallel>wire acc\<parallel>"
 shows "paragraphSpaceW K z \<le> paragraphSpaceW K u"
proof -
 obtain x xs path ds acc body where u: "u=(x#xs,path,ds,acc)"
    and b: "refSizeW body + 2 \<le> 20 * Suc (refSizeW x)"
    and branches: "z=(xs,path,ds,body#acc) \<or> z=(xs,path,fst (collectDefs t ds acc),[body])"
   using paragraph_moreW[OF h] by blast
 have bound: "Suc K * (refSizeW body + 2) \<le> Suc K * (20 * Suc (refSizeW x))"
   by (rule mult_le_mono2[OF b])
 show ?thesis
   using branches bound env[of ds acc]
   by (elim disjE; simp add: u paragraphSpaceW_def distrib_left distrib_right
          mult.assoc mult.left_commute; arith)
qed

text \<open>Compare the paragraph budget to the initial structural representation. Used in
  C_paragraphResultW.\<close>
lemma paragraph_sizeW:
 "\<parallel>wire u\<parallel> \<le> paragraphSpaceW K u"
 "paragraphSpaceW K u \<le> (20 * Suc K) * \<parallel>wire u\<parallel>"
 by (cases u; simp add: paragraphSpaceW_def distrib_left distrib_right mult.assoc; arith)+

text \<open>Implement the completion of a paragraph from its intermediate state. Used in
  C_parseParagraph.\<close>
lemma C_paragraphResultW: "wire \<turnstile>\<^sub>C (paragraphResultW t)"
proof -
 obtain K where env: "\<And>ds acc. \<parallel>wire (fst (collectDefs t ds acc))\<parallel> \<le>
                           \<parallel>wire ds\<parallel> + K * \<parallel>wire acc\<parallel>"
   using collect_chargeW[of t] by blast
 show ?thesis
   apply (rule C_tail_id[where m="\<lambda>u. length (fst u)" and V="paragraphSpaceW K"
            and K="20 * Suc K", OF C_paragraphStepW paragraph_step_resultW])
   subgoal by (elim paragraph_moreW) auto
   subgoal by (rule paragraph_sizeW(1))
   subgoal by (rule paragraph_spaceW[OF _ env]) assumption
   by (rule paragraph_sizeW(2))
qed

text \<open>Initialize paragraph iteration under the inherited container path. The wire method
  applies this rule to matching goals.\<close>
theorem C_parseParagraph [wired]:
 assumes "A \<turnstile>\<^sub>C rows" "A \<turnstile>\<^sub>C path" "A \<turnstile>\<^sub>C ds" "A \<turnstile>\<^sub>C acc"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. parseParagraph (rows s) t (path s) (ds s) (acc s))"
 using C_comp[OF C_pair[OF assms(1) C_pair[OF assms(2) C_pair[OF assms(3,4)]]]
       C_paragraphResultW[of t]] by (simp add: paragraphResultW_def)

section \<open>Choosing a block action\<close>

text \<open>Choose the correct leaf program from a block opener. The wire method applies this
  rule to matching goals.\<close>
lemma C_leaf [wired]:
 "A \<turnstile>\<^sub>C path \<Longrightarrow> A \<turnstile>\<^sub>C opn \<Longrightarrow> A \<turnstile>\<^sub>C l \<Longrightarrow> A \<turnstile>\<^sub>C ds \<Longrightarrow> A \<turnstile>\<^sub>C src \<Longrightarrow>
   A \<turnstile>\<^sub>C (\<lambda>s. leaf t (path s) (opn s) (l s) (ds s) (src s))"
 unfolding leaf_def by wire

text \<open>Compute the next block decision from a cursor and its context. The wire method
  applies this rule to matching goals.\<close>
theorem C_decision [wired]:
 "A \<turnstile>\<^sub>C path \<Longrightarrow> A \<turnstile>\<^sub>C fl \<Longrightarrow> A \<turnstile>\<^sub>C e \<Longrightarrow> A \<turnstile>\<^sub>C c \<Longrightarrow>
   A \<turnstile>\<^sub>C (\<lambda>s. decision t (path s) (fl s) (e s) (c s))"
 unfolding decision_def by wire

section \<open>Stepping a block machine\<close>

text \<open>Unfold the control dispatch once, leaving each call to a leaf,
the path projection and the return to a parent as a separate expression.
The natural predecessor is used only in the positive-fuel branch.\<close>

text \<open>Express the next block transition using operations on explicitly coded fields. Used
  in C_block_step.\<close>
lemma block_stepW:
 "block_step t b =
   (case b of
      InvokeB n fl e c ks \<Rightarrow>
       (if n=0 then Some (YieldB 0 c ks)
        else case decision t (stack_path ks) fl e c of
           StopB \<Rightarrow> Some (YieldB n c ks)
         | AdvanceB a z \<Rightarrow> Some (InvokeB (n-1) None a z (Spent#ks))
         | DescendB r s p a z \<Rightarrow> Some (InvokeB (n-1) (Some p) a z (Saved r s#ks)))
    | YieldB n c ks \<Rightarrow>
       (case ks of [] \<Rightarrow> None | k#rest \<Rightarrow>
         (case k of Spent \<Rightarrow> Some (YieldB (Suc n) c rest)
          | Saved r s \<Rightarrow> Some (InvokeB n None False (resumeB r s c) (Spent#rest)))))"
proof (cases b)
 case (InvokeB n fl e c ks)
 show ?thesis unfolding InvokeB by (cases n) (simp_all split: decisionB.splits)
next
 case (YieldB n c ks)
 show ?thesis unfolding YieldB by (cases ks) (simp, case_tac a, simp_all)
qed

text \<open>Realize the whole optional block transition in the structural representation. Used
  in builds_activeResultL.\<close>
theorem C_block_step: "wire \<turnstile>\<^sub>C (\<lambda>b. block_step t b)"
 unfolding block_stepW by wire

end
