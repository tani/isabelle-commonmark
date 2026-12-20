theory Leaf_Work
imports Leaf_Alphabet
begin

section \<open>Live paragraph and literal accumulators\<close>

text \<open>The two reachability judgements take a source call as a parameter
and expose the arguments of every successive tail call. The parent path
is shared across iterations. The other branches of the respective HOL
equations return without another call. The weight of an accumulator
includes a separator even for an empty row.\<close>

inductive paragraph_at for t path src ds seed where
 paragraph_start: "paragraph_at t path src ds seed src ds seed"
| paragraph_continue:
  "paragraph_at t path src ds seed (x#xs) env acc \<Longrightarrow>
   view path (Line 0 x) = (l,pres) \<Longrightarrow> openLine t True pres l = Prose \<Longrightarrow>
   paragraph_at t path src ds seed xs env (dropWhile white (content l)#acc)"
| paragraph_restart:
  "paragraph_at t path src ds seed (x#xs) env acc \<Longrightarrow>
   view path (Line 0 x) = (l,pres) \<Longrightarrow> openLine t True pres l = Underline k \<Longrightarrow>
   collectDefs t env acc = (env2,[]) \<Longrightarrow>
   paragraph_at t path src ds seed xs env2 [dropWhile white (content l)]"

inductive literal_at for path kind src firstLine seed where
 literal_start: "literal_at path kind src firstLine seed src firstLine seed"
| literal_continue:
  "literal_at path kind src firstLine seed (x#xs) fl acc \<Longrightarrow>
   (case fl of Some p \<Rightarrow> (p,True) | None \<Rightarrow> view path (Line 0 x)) = (l,True) \<Longrightarrow>
   literalAction kind l = Keep s \<Longrightarrow>
   literal_at path kind src firstLine seed xs None (s#acc)"

lemma paragraph_at_result:
 "paragraph_at t path src ds seed ys env acc \<Longrightarrow>
  parseParagraph ys t path env acc = parseParagraph src t path ds seed"
 by (induction rule: paragraph_at.induct) (simp_all add: Let_def)

lemma literal_at_result:
 "literal_at path kind src firstLine seed ys fl acc \<Longrightarrow>
  literalBody ys path kind fl acc = literalBody src path kind firstLine seed"
 by (induction rule: literal_at.induct) (simp_all add: Let_def)

lemma paragraph_view_budget:
 assumes vl: "view path (Line 0 x) = (l,pres)"
 shows "length (dropWhile white (content l)) \<le> colmass x"
 using length_dropWhile_le[of white "content l"] length_colmass[of "content l"] view_mass[OF vl] by arith

theorem paragraph_work:
 "paragraph_at t path src ds seed ys env acc \<Longrightarrow>
  tape_mass env + refK t * (text_mass acc + rows_mass ys)
       \<le> tape_mass ds + refK t * (text_mass seed + rows_mass src)"
proof (induction rule: paragraph_at.induct)
 case paragraph_start
 then show ?case by simp
next
 case (paragraph_continue x xs env acc l pres)
 have b: "refK t * length (dropWhile white (content l)) \<le> refK t * colmass x"
   by (rule mult_le_mono2[OF paragraph_view_budget[OF paragraph_continue.hyps(2)]])
 show ?case using paragraph_continue.IH b by (simp add: distrib_left; arith)
next
 case (paragraph_restart x xs env acc l pres k env2)
 have b: "refK t * (text_mass [dropWhile white (content l)] + rows_mass xs) \<le> refK t * rows_mass (x#xs)"
   by (rule mult_le_mono2) (use paragraph_view_budget[OF paragraph_restart.hyps(2)] in simp)
 have e: "tape_mass env2 \<le> tape_mass env + refK t * text_mass acc"
   using collect_space[OF paragraph_restart.hyps(4)] by simp
 show ?case using paragraph_restart.IH b e by (simp only: distrib_left; arith)
qed

theorem paragraph_live:
 assumes cap: "colmass (content l) \<le> colmass x"
   and reach: "paragraph_at t path xs ds [dropWhile white (content l)] ys env acc"
 shows "tape_mass env + text_mass acc + rows_mass ys \<le> tape_mass ds + refK t * rows_mass (x#xs)"
proof -
 have len: "length (dropWhile white (content l)) \<le> colmass x"
   by (rule order_trans[OF length_dropWhile_le order_trans[OF length_colmass cap]])
 have up: "refK t * (text_mass [dropWhile white (content l)] + rows_mass xs) \<le> refK t * rows_mass (x#xs)"
   by (rule mult_le_mono2) (use len in simp)
 show ?thesis using paragraph_work[OF reach] up refK_lower[of "text_mass acc + rows_mass ys" t] by arith
qed

abbreviation first_fits where
 "first_fits fl src \<equiv> (\<forall>q x xs. fl = Some q \<longrightarrow> src = x#xs \<longrightarrow> colmass (content q) \<le> colmass x)"

theorem literal_work:
 assumes reach: "literal_at path kind src firstLine seed ys fl acc"
     and fit: "first_fits firstLine src"
 shows "text_mass acc + rows_mass ys \<le> text_mass seed + rows_mass src \<and> first_fits fl ys"
 using reach
proof (induction rule: literal_at.induct)
 case literal_start
 then show ?case using fit by simp
next
 case (literal_continue x xs fl acc l s)
 have a: "colmass (content l) \<le> colmass x"
   using literal_continue.hyps(2) literal_continue.IH by (cases fl) (auto dest: view_mass)
 have b: "length s \<le> colmass x"
   by (rule order_trans[OF action_short[where kind=kind] a]) (simp add: literal_continue.hyps(3))
 show ?case using literal_continue.IH b by (simp; arith)
qed

theorem literal_live:
 assumes cap: "colmass (content l) \<le> colmass x"
     and reach: "literal_at path kind (x#xs) (Some l) [] ys fl acc"
 shows "text_mass acc + rows_mass ys \<le> rows_mass (x#xs)"
 using literal_work[OF reach] cap by simp

theorem fenced_live:
 assumes reach: "literal_at path kind xs None [] ys fl acc"
 shows "text_mass acc + rows_mass ys \<le> rows_mass xs"
 using literal_work[OF reach] by simp

section \<open>Alphabet invariants along the same calls\<close>

theorem paragraph_at_chars:
 assumes reach: "paragraph_at t path src ds seed ys env acc"
     and start: "rows_valid t src" "tape_valid t ds" "rows_valid t seed"
 shows "rows_valid t ys \<and> tape_valid t env \<and> rows_valid t acc"
 using reach
proof (induction rule: paragraph_at.induct)
 case paragraph_start
 then show ?case using start by blast
next
 case (paragraph_continue x xs env acc l pres)
 have x: "valid_ref_word t x" using paragraph_continue.IH by simp
 have v: "valid_ref_word t (dropWhile white (content l))"
   by (rule leaf_drop_chars[OF view_chars[OF paragraph_continue.hyps(2) x]])
 show ?case using paragraph_continue.IH v by simp
next
 case (paragraph_restart x xs env acc l pres k env2)
 have x: "valid_ref_word t x" and a: "rows_valid t acc" and e: "tape_valid t env"
   using paragraph_restart.IH by simp_all
 have v: "valid_ref_word t (dropWhile white (content l))"
   by (rule leaf_drop_chars[OF view_chars[OF paragraph_restart.hyps(2) x]])
 have d: "tape_valid t env2"
   using collect_valid[OF a e paragraph_restart.hyps(4)] by simp
 show ?case using paragraph_restart.IH d v by simp
qed

theorem literal_at_chars:
 assumes reach: "literal_at path kind src firstLine seed ys fl acc"
     and start: "rows_valid t src" "rows_valid t seed"
          "\<forall>l. firstLine=Some l \<longrightarrow> valid_ref_word t (content l)"
 shows "rows_valid t ys \<and> rows_valid t acc \<and> (\<forall>l. fl=Some l \<longrightarrow> valid_ref_word t (content l))"
 using reach
proof (induction rule: literal_at.induct)
 case literal_start
 then show ?case using start by blast
next
 case (literal_continue x xs fl acc l s)
 have x: "valid_ref_word t x" using literal_continue.IH by simp
 have a: "valid_ref_word t (content l)"
 proof (cases fl)
  case None
  with literal_continue.hyps(2) have "view path (Line 0 x)=(l,True)" by simp
  then show ?thesis by (rule view_chars[OF _ x])
 next
  case (Some p)
  with literal_continue.hyps(2) literal_continue.IH show ?thesis by simp
 qed
 have b: "valid_ref_word t s"
   by (rule action_valid[where kind=kind, OF a]) (simp add: literal_continue.hyps(3))
 show ?case using literal_continue.IH b by simp
qed

section \<open>Finite words for the live accumulators\<close>

text \<open>A row is a sequence of tagged glyphs terminated by one separator.
The accumulator and remaining input occupy separate words over the same
finite alphabet as the reference tape. The display order is the physical
order in each list, including the reversed accumulator.\<close>

primrec accumulator_word :: "linesCM \<Rightarrow> nat option list" where
 "accumulator_word [] = []"
| "accumulator_word (x#xs) = ref_field x @ accumulator_word xs"

lemma accumulator_word_inj:
 "accumulator_word xs = accumulator_word ys \<Longrightarrow> xs=ys"
 by (induction xs arbitrary: ys) (case_tac ys; auto)+

lemma accumulator_word_size:
 "length (accumulator_word acc) = text_mass acc"
 by (induction acc) (simp_all add: ref_field_def)

lemma accumulator_word_chars:
 "rows_valid t acc \<Longrightarrow> set (accumulator_word acc) \<subseteq> ref_alphabet t"
 by (induction acc) (auto simp: ref_field_def ref_alphabet_def)

lemma acc_rows_mass: "text_mass xs \<le> rows_mass xs"
 by (induction xs) (auto intro: add_mono length_colmass)

theorem paragraph_words:
 assumes cap: "colmass (content l) \<le> colmass x"
   and reach: "paragraph_at t path xs ds [dropWhile white (content l)] ys env acc"
 shows "length (encode_refs env) + length (accumulator_word acc) + length (accumulator_word ys)
        \<le> 3 * (tape_mass ds + refK t * rows_mass (x#xs))"
 using paragraph_live[OF cap reach] ref_code_length[of env] acc_rows_mass[of ys]
 by (simp only: accumulator_word_size; arith)

theorem literal_words:
 assumes reach: "literal_at path kind src firstLine seed ys fl acc"
     and fit: "first_fits firstLine src"
 shows "length (accumulator_word acc) + length (accumulator_word ys)
       \<le> text_mass seed + rows_mass src"
 using literal_work[OF reach fit] acc_rows_mass[of ys]
 by (simp only: accumulator_word_size; arith)
end
