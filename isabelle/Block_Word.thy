theory Block_Word
imports Block_Events Leaf_Alphabet Sequence_Space
begin
fun event_cost :: "glyphs event \<Rightarrow> nat" where
 "event_cost (Inl tag) = 1"
| "event_cost (Inr x) = Suc (length x)"

definition block_tags :: "tables \<Rightarrow> tagB set" where
 "block_tags t = {ParaT,RuleT,CodeT,RawT,QuoteT,MoreT,EndT} \<union>
   HeadT ` {..6} \<union> LetterT ` ref_chars t \<union>
   (\<lambda>(k,b). ListT k b) ` (insert None (Some ` {..<10^9}) \<times> UNIV)"

definition block_cells :: "tables \<Rightarrow> (tagB + nat option) set" where
 "block_cells t = Inl ` block_tags t \<union> Inr ` insert None (Some ` ref_chars t)"

fun pack_events :: "glyphs event list \<Rightarrow> (tagB + nat option) list" where
 "pack_events [] = []"
| "pack_events (Inl tag#es) = Inl tag#pack_events es"
| "pack_events (Inr xs#es) = map (\<lambda>c. Inr (Some c)) xs @ Inr None # pack_events es"

definition pack_blocks :: "block list \<Rightarrow> (tagB + nat option) list" where
 "pack_blocks bs = pack_events (streamB bs)"


section \<open>Prefix-free scalar fields\<close>

lemma packed_field [simp]:
 "(map (\<lambda>c. Inr (Some c)) xs @ Inr None # us =
   map (\<lambda>c. Inr (Some c)) ys @ Inr None # vs) \<longleftrightarrow> xs = ys \<and> us = vs"
proof (induction xs arbitrary: ys)
 case Nil
 then show ?case by (cases ys) simp_all
next
 case (Cons c cs)
 then show ?case by (cases ys) (simp_all add: conj_assoc)
qed

lemma packed_field_tag [simp]:
 "(map (\<lambda>c. Inr (Some c)) xs @ Inr None # us) \<noteq> Inl tag # vs"
 by (cases xs) simp_all

lemma packed_tag_field [simp]:
 "Inl tag # vs \<noteq> (map (\<lambda>c. Inr (Some c)) xs @ Inr None # us)"
 by (cases xs) simp_all

lemma pack_events_injective: "pack_events es = pack_events fs \<Longrightarrow> es = fs"
proof (induction es arbitrary: fs rule: pack_events.induct)
 case 1
 then show ?case by (cases fs) (auto, case_tac a, auto)
next
 case (2 tag es)
 show ?case
 proof (cases fs)
  case Nil
  with 2 show ?thesis by simp
 next
  case (Cons x xs)
  with 2 show ?thesis by (cases x; auto)
 qed
next
 case (3 head es)
 show ?case
 proof (cases fs)
  case Nil
  with 3 show ?thesis by simp
 next
  case (Cons x xs)
  with 3 show ?thesis by (cases x; auto)
 qed
qed

lemma pack_injective: "pack_blocks bs=pack_blocks cs \<Longrightarrow> bs=cs"
 unfolding pack_blocks_def by (rule stream_injective, rule pack_events_injective)

section \<open>Aggregate cost including every list boundary\<close>

abbreviation ecost where "ecost es \<equiv> sum_list (map event_cost es)"

lemma pack_events_length: "length (pack_events es) = sum_list (map event_cost es)"
 by (induction es rule: pack_events.induct) simp_all

lemma chunks_mass:
 assumes "\<And>x. x\<in>set xs \<Longrightarrow> Suc (ecost (f x)) \<le> 6 * m x"
 shows "ecost (chunks (map f xs)) \<le> Suc (6 * sum_list (map m xs))"
 using assms
proof (induction xs)
 case Nil
 then show ?case by simp
next
 case (Cons x xs)
 have u: "Suc (ecost (f x)) \<le> 6 * m x" by (rule Cons.prems) simp
 have v: "ecost (chunks (map f xs)) \<le> Suc (6 * sum_list (map m xs))"
   by (rule Cons.IH) (auto intro: Cons.prems)
 show ?case using u v by (simp add: distrib_left; arith)
qed

lemma textB_cost: "ecost (textB xs) = Suc (length xs)"
 unfolding textB_def by (induction xs) simp_all

lemma events_mass: "Suc (ecost (events b)) \<le> 6 * leaf_mass b"
proof (induction b)
 case (Quote bs)
 have u: "ecost (chunks (map events bs)) \<le> Suc (6 * forestB_mass bs)"
   by (rule chunks_mass) (auto intro: Quote.IH)
 show ?case using u by (simp; arith)
next
 case (Listing st tight bss)
 have u: "Suc (ecost (chunks (map events bs))) \<le> 6 * Suc (forestB_mass bs)"
   if h: "bs\<in>set bss" for bs
 proof -
  have v: "ecost (chunks (map events bs)) \<le> Suc (6 * forestB_mass bs)"
    by (rule chunks_mass) (auto intro: Listing.IH h)
  show ?thesis using v by (simp; arith)
 qed
 have v: "ecost (chunks (map (\<lambda>bs. chunks (map events bs)) bss))
    \<le> Suc (6 * sum_list (map (\<lambda>bs. Suc (forestB_mass bs)) bss))"
   by (rule chunks_mass) (rule u)
 show ?case using v by (simp add: comp_def; arith)
next
 case (Paragraph xs) then show ?case by (simp; arith)
next
 case (Header k xs) then show ?case by (simp; arith)
next
 case Thematic then show ?case by simp
next
 case (CodeBlock u v) then show ?case by (simp add: textB_cost; arith)
next
 case (RawBlock u) then show ?case by (simp add: textB_cost; arith)
qed

lemma streamB_mass: "sum_list (map event_cost (streamB bs)) \<le> 6 * forestB_mass bs + 1"
proof -
 have "ecost (chunks (map events bs)) \<le> Suc (6 * forestB_mass bs)"
   by (rule chunks_mass, rule events_mass)
 then show ?thesis by (simp add: streamB_def)
qed

lemma pack_length: "length (pack_blocks bs) \<le> 6 * forestB_mass bs + 1"
 unfolding pack_blocks_def pack_events_length by (rule streamB_mass)

section \<open>Finite cell alphabet\<close>

lemma finite_block_tags: "finite (block_tags t)"
 by (simp add: block_tags_def)

lemma pack_finite: "finite (block_cells t)"
 by (simp add: block_cells_def finite_block_tags)

lemma base_tags [simp]:
 "ParaT\<in>block_tags t" "RuleT\<in>block_tags t" "CodeT\<in>block_tags t"
 "RawT\<in>block_tags t" "QuoteT\<in>block_tags t"
 "MoreT\<in>block_tags t" "EndT\<in>block_tags t"
 by (simp_all add: block_tags_def)

lemma letter_tag: "c\<in>ref_chars t \<Longrightarrow> LetterT c\<in>block_tags t"
 by (auto simp: block_tags_def)
lemma heading_tag: "k\<le>6 \<Longrightarrow> HeadT k\<in>block_tags t"
 by (auto simp: block_tags_def)
lemma list_tag: "(\<forall>n. st=Some n \<longrightarrow> n < 10^9) \<Longrightarrow> ListT st b\<in>block_tags t"
proof -
 assume h: "\<forall>n. st=Some n \<longrightarrow> n < 10^9"
 have item: "(st,b) \<in> (insert None (Some ` {..<10^9}) \<times> UNIV)"
   using h by (cases st) auto
 show ?thesis unfolding block_tags_def by (intro UnI2) (use imageI[OF item, of "\<lambda>(k,b). ListT k b"] in simp)
qed

abbreviation word_events where
 "word_events t es \<equiv> (\<forall>e\<in>set es. case e of Inl tag \<Rightarrow> tag\<in>block_tags t | Inr xs \<Rightarrow> valid_ref_word t xs)"

lemma chunks_valid:
 assumes "\<And>x. x\<in>set xs \<Longrightarrow> word_events t (f x)"
 shows "word_events t (chunks (map f xs))"
 using assms
proof (induction xs)
 case Nil
 then show ?case by simp
next
 case (Cons x xs)
 have h: "word_events t (f x)" by (rule Cons.prems) simp
 have r: "word_events t (chunks (map f xs))" by (rule Cons.IH, rule Cons.prems) simp
 then show ?case using h by auto
qed

lemma textB_valid: "valid_ref_word t xs \<Longrightarrow> word_events t (textB xs)"
 by (auto simp: textB_def intro: letter_tag)

lemma events_valid: "leaf_valid t b \<Longrightarrow> word_events t (events b)"
proof (induction b)
 case (Quote bs)
 have h: "word_events t (chunks (map events bs))"
   by (rule chunks_valid, rule Quote.IH) (use Quote.prems in \<open>auto simp: list_all_iff\<close>)
 show ?case using h by simp
next
 case (Listing st tight bss)
 have h: "word_events t (chunks (map (\<lambda>bs. chunks (map events bs)) bss))"
   by (rule chunks_valid, rule chunks_valid) (use Listing.IH Listing.prems in \<open>auto simp: list_all_iff\<close>)
 have q: "ListT st tight \<in> block_tags t" by (rule list_tag) (use Listing.prems in simp)
 show ?case using h q by (simp add: comp_def)
next
 case (Paragraph xs) then show ?case by simp
next
 case (Header k xs) then show ?case by (auto intro: heading_tag)
next
 case Thematic then show ?case by simp
next
 case (CodeBlock u v)
 then have a: "valid_ref_word t u" "valid_ref_word t v" by simp_all
 then show ?case using textB_valid[OF a(1)] textB_valid[OF a(2)] by auto
next
 case (RawBlock u)
 then have a: "valid_ref_word t u" by simp
 then show ?case using textB_valid[OF a] by simp
qed

lemma streamB_valid:
 "(\<forall>b\<in>set bs. leaf_valid t b) \<Longrightarrow>
   (\<forall>e\<in>set (streamB bs). case e of Inl tag \<Rightarrow> tag\<in>block_tags t | Inr xs \<Rightarrow> valid_ref_word t xs)"
 unfolding streamB_def by (intro chunks_valid events_valid) simp

lemma pack_events_valid: "word_events t es \<Longrightarrow> set (pack_events es) \<subseteq> block_cells t"
 by (induction es rule: pack_events.induct) (auto simp: block_cells_def image_iff)

lemma pack_valid: "(\<forall>b\<in>set bs. leaf_valid t b) \<Longrightarrow> set (pack_blocks bs) \<subseteq> block_cells t"
 unfolding pack_blocks_def by (rule pack_events_valid, rule streamB_valid)
end
