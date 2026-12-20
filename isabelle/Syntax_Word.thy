theory Syntax_Word
imports Block_Word Inline_Alphabet
begin

section \<open>A self-delimiting word for an unresolved document\<close>

type_synonym syntax_cell = "nat option + (tagB + span_cell option) option"
definition output_cells :: "tables \<Rightarrow> syntax_cell set" where
 "output_cells t = Inl ` ref_alphabet t \<union> Inr ` insert None
    (Some ` (Inl ` block_tags t \<union> Inr ` insert None (Some ` span_alphabet (ref_chars t))))"

lemma output_finite: "finite (output_cells t)"
 by (simp add: output_cells_def finite_block_tags finite_span_alphabet)

abbreviation outTag :: "tagB \<Rightarrow> syntax_cell" where "outTag d \<equiv> Inr (Some (Inl d))"
abbreviation outSpan :: "span_cell option \<Rightarrow> syntax_cell" where "outSpan c \<equiv> Inr (Some (Inr c))"

definition writeRefs :: "tape \<Rightarrow> syntax_cell list" where
 "writeRefs ds = map Inl (encode_refs ds) @ [Inr None]"
definition writeSpans :: "inline list \<Rightarrow> syntax_cell list" where
 "writeSpans xs = map (\<lambda>c. outSpan (Some c)) (enc_nodes xs) @ [outSpan None]"
fun writeTree :: "inline list event list \<Rightarrow> syntax_cell list" where
 "writeTree [] = []"
| "writeTree (Inl tag#xs) = outTag tag # writeTree xs"
| "writeTree (Inr v#xs) = writeSpans v @ writeTree xs"

definition encodeDoc :: "documentCM \<Rightarrow> syntax_cell list" where
 "encodeDoc d = writeRefs (fst d) @ writeTree (streamB (snd d))"

lemma refs_cancel:
 "writeRefs ds @ x = writeRefs es @ y \<Longrightarrow> ds=es \<and> x=y"
proof -
 have h: "map Inl us @ Inr None # x = map Inl vs @ Inr None # y \<Longrightarrow> us=vs \<and> x=y"
   for us vs :: "nat option list"
 proof (induction us arbitrary: vs)
  case Nil
  then show ?case by (cases vs) auto
 next
  case (Cons u us)
  then show ?case by (cases vs) auto
 qed
 show "writeRefs ds @ x = writeRefs es @ y \<Longrightarrow> ds=es \<and> x=y"
   using h[of "encode_refs ds" "encode_refs es"] by (auto simp: writeRefs_def intro: ref_code_inject)
qed

lemma span_cancel:
 "writeSpans xs @ x = writeSpans ys @ y \<Longrightarrow> xs=ys \<and> x=y"
proof -
 have h: "map (\<lambda>c. outSpan (Some c)) us @ outSpan None # x =
     map (\<lambda>c. outSpan (Some c)) vs @ outSpan None # y \<Longrightarrow> us=vs \<and> x=y" for us vs
 proof (induction us arbitrary: vs)
  case Nil
  then show ?case by (cases vs) auto
 next
  case (Cons u us)
  then show ?case by (cases vs) auto
 qed
 show "writeSpans xs @ x = writeSpans ys @ y \<Longrightarrow> xs=ys \<and> x=y"
   using h[of "enc_nodes xs" "enc_nodes ys"] by (auto simp: writeSpans_def intro: enc_nodes_inj)
qed

lemma span_separate [simp]:
 "writeSpans xs @ x \<noteq> outTag d # y"
 "writeSpans xs @ x \<noteq> []"
 by (cases "enc_nodes xs"; simp add: writeSpans_def)+

lemma writeSpans_nonempty [simp]: "writeSpans xs \<noteq> []" by (simp add: writeSpans_def)
lemma tag_separate [simp]: "outTag d # y \<noteq> writeSpans xs @ x" by (cases "enc_nodes xs") (simp_all add: writeSpans_def)
lemma tree_cancel: "writeTree xs = writeTree ys \<Longrightarrow> xs=ys"
proof (induction xs arbitrary: ys)
 case Nil
 show ?case
 proof (cases ys)
  case Nil
  then show ?thesis by simp
 next
  case (Cons b bs)
  with Nil show ?thesis by (cases b) auto
 qed
next
 case (Cons a xs)
 show ?case
 proof (cases ys)
  case Nil
  with Cons.prems show ?thesis by (cases a) auto
 next
  case (Cons b bs)
  with Cons.prems Cons.IH show ?thesis
    by (cases a; cases b) (auto dest: span_cancel)
 qed
qed

theorem syntax_recovery: "encodeDoc a = encodeDoc b \<Longrightarrow> a=b"
 unfolding encodeDoc_def
 by (cases a; cases b) (auto dest: refs_cancel tree_cancel stream_injective)

definition live_events :: "tables \<Rightarrow> glyphs event list \<Rightarrow> bool" where
 "live_events t es = (\<forall>e\<in>set es. case e of Inl tag \<Rightarrow> tag\<in>block_tags t | Inr x \<Rightarrow> valid_ref_word t x)"
abbreviation event_mass where "event_mass es \<equiv> sum_list (map event_cost es)"
abbreviation printed where "printed t ds es \<equiv> writeTree (map (onText (inlines t (map fst ds))) es)"

lemma printed_simps:
 "printed t ds (Inl d#es) = outTag d # printed t ds es"
 "printed t ds (Inr xs#es) = writeSpans (inlines t (map fst ds) xs) @ printed t ds es"
 by simp_all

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

lemma parse_word:
 assumes ex: "extractBlocks t (normalize xs) = (bs,ds)"
 shows "encodeDoc (parse t xs) = writeRefs ds @ printed t ds (streamB bs)"
proof -
 have eq: "parse t xs = (ds,map (buildTree t (map fst ds)) bs)"
   by (simp add: parse_def grammar_result[OF ex])
 show ?thesis unfolding eq encodeDoc_def by (simp only: fst_conv snd_conv stream_build)
qed
end
