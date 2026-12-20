theory Block_Code
imports Block_Alphabet Block_Budget Block_Word
begin

section \<open>One finite word for all live block data\<close>

text \<open>The code of a pending list uses the same listing as the emitted
forest. Only the presence of a pending list, its marker, and the sibling flags
have to be recorded separately. Numeric budgets and columns use unary words.
The slot codes store neither their own copies of a path nor source positions.\<close>

datatype bcell = ModeC "bool option" | DotC
   | FlagC "nat option \<times> bool \<times> bool \<times> bool"
   | RetC "return_kind option" | BlockC "tagB + nat option"
   | DataC "nat option" | GlyphC nat

type_synonym bword = "bcell option list"

definition fieldB :: "('a \<Rightarrow> bcell) \<Rightarrow> 'a list \<Rightarrow> bword" where
 "fieldB f xs = map (Some \<circ> f) xs @ [None]"

lemma fieldB_prefix:
 assumes inj: "inj f"
 shows "(fieldB f xs @ u = fieldB f ys @ v) \<longleftrightarrow> (xs=ys \<and> u=v)"
 unfolding fieldB_def
 by (induction xs arbitrary: ys) (case_tac ys; simp add: inj_eq[OF inj] conj_assoc)+

lemma inj_BlockC: "inj BlockC" by (simp add: inj_def)
lemma inj_DataC: "inj DataC" by (simp add: inj_def)
lemma inj_GlyphC: "inj GlyphC" by (simp add: inj_def)

lemmas fieldsB [simp] = fieldB_prefix[OF inj_BlockC] fieldB_prefix[OF inj_DataC] fieldB_prefix[OF inj_GlyphC]

definition unaryB :: "nat \<Rightarrow> bword" where
 "unaryB n = replicate n (Some DotC) @ [None]"

lemma unaryB_prefix [simp]:
 "(unaryB m @ u = unaryB n @ v) \<longleftrightarrow> (m=n \<and> u=v)"
 unfolding unaryB_def
 by (induction m arbitrary: n) (case_tac n; simp)+

fun rows_code :: "linesCM \<Rightarrow> bword" where
 "rows_code [] = [None]"
| "rows_code (x#xs) = Some DotC # fieldB GlyphC x @ rows_code xs"

lemma rows_code_prefix [simp]:
 "(rows_code xs @ u = rows_code ys @ v) \<longleftrightarrow> (xs=ys \<and> u=v)"
 by (induction xs arbitrary: ys) (case_tac ys; simp add: conj_assoc)+

fun line_code :: "line option \<Rightarrow> bword" where
 "line_code None = [None]"
| "line_code (Some l) = Some DotC # unaryB (column l) @ fieldB GlyphC (content l)"

lemma line_code_prefix [simp]:
 "(line_code l @ u = line_code m @ v) \<longleftrightarrow> (l=m \<and> u=v)"
proof (cases l)
 case None
 then show ?thesis by (cases m) simp_all
next
 case (Some x)
 then show ?thesis
 proof (cases m)
  case None
  with Some show ?thesis by simp
 next
  case (Some y)
  have eq: "x=y \<longleftrightarrow> column x=column y \<and> content x=content y" by (cases x; cases y) simp
  with Some \<open>l=Some x\<close> show ?thesis by (simp add: conj_assoc)
 qed
qed

fun batch_marker :: "batch option \<Rightarrow> nat option" where
 "batch_marker None = None"
| "batch_marker (Some (Batch d k tight items)) = Some d"

definition flagsB where
 "flagsB s = (batch_marker (pendingB s), seenB s, separated s, gapB s)"

definition siblings_code :: "siblings \<Rightarrow> bword" where
 "siblings_code s = Some (FlagC (flagsB s)) # fieldB BlockC (pack_blocks (flushB s))"

lemma flushed_injective:
 assumes "flagsB s = flagsB p" "flushB s = flushB p"
 shows "s = p"
proof -
 obtain xs a f g h where s: "s=Siblings xs a f g h" by (cases s)
 obtain ys b i j k where p: "p=Siblings ys b i j k" by (cases p)
 show ?thesis using assms unfolding s p flagsB_def flushB_def
   by (cases a; cases b) (auto split: batch.splits)
qed

lemma siblings_code_prefix [simp]:
 "(siblings_code s @ u = siblings_code p @ v) \<longleftrightarrow> (s=p \<and> u=v)"
 by (auto simp: siblings_code_def dest: pack_injective intro: flushed_injective)

fun slots_code :: "block_slot list \<Rightarrow> bword" where
 "slots_code [] = [None]"
| "slots_code (Spent#ks) = Some (RetC None)#slots_code ks"
| "slots_code (Saved r s#ks) = Some (RetC (Some r))#siblings_code s @ slots_code ks"

lemma slots_code_prefix [simp]:
 "(slots_code ks @ u = slots_code js @ v) \<longleftrightarrow> (ks=js \<and> u=v)"
proof (induction ks arbitrary: js)
 case Nil
 show ?case
 proof (cases js)
  case Nil
  then show ?thesis by simp
 next
  case (Cons j rest)
  then show ?thesis by (cases j) simp_all
 qed
next
 case (Cons k ks)
 show ?case
 proof (cases js)
  case Nil
  then show ?thesis by (cases k) simp_all
 next
  case (Cons j rest)
  with \<open>\<And>js. (slots_code ks @ u = slots_code js @ v) \<longleftrightarrow> (ks=js \<and> u=v)\<close>
    show ?thesis by (cases k; cases j) (simp_all add: conj_assoc)
 qed
qed

lemma slots_code_inj [simp]: "(slots_code ks = slots_code js) \<longleftrightarrow> ks=js"
 using slots_code_prefix[of ks "[]" js "[]"] by (simp only: append_Nil2 simp_thms)

fun cursor_code :: "cursorB \<Rightarrow> bword" where
 "cursor_code (Cursor s ds rows) = siblings_code s @ fieldB DataC (encode_refs ds) @ rows_code rows"

lemma cursor_code_prefix [simp]:
 "(cursor_code a @ u = cursor_code b @ v) \<longleftrightarrow> (a=b \<and> u=v)"
 by (cases a; cases b) (auto dest: ref_code_inject)

fun modeB :: "block_machine \<Rightarrow> bool option" where
 "modeB (InvokeB n fl e c ks) = Some e"
| "modeB (YieldB n c ks) = None"

definition machine_code :: "block_machine \<Rightarrow> bword" where
 "machine_code u = Some (ModeC (modeB u)) #
   unaryB (active_fuel u) @ line_code (firstB u) @
   cursor_code (currentB u) @ slots_code (callsB u) @ [None]"

theorem machine_code_injective: "machine_code u = machine_code v \<Longrightarrow> u=v"
 by (cases u; cases v) (auto simp: machine_code_def)

section \<open>Length of the complete encoding\<close>

lemma fieldB_size [simp]: "length (fieldB f xs) = Suc (length xs)"
 by (simp add: fieldB_def)

lemma unaryB_size [simp]: "length (unaryB n) = Suc n"
 by (simp add: unaryB_def)

lemma rows_code_size: "length (rows_code rows) \<le> 2 * rows_mass rows + 1"
proof (induction rows)
 case Nil
 show ?case by simp
next
 case (Cons x xs)
 show ?case using Cons.IH length_colmass[of x] by (simp; arith)
qed

lemma line_code_size: "length (line_code (firstB u)) \<le> line_cost u + 3"
 unfolding line_cost_def by (cases "firstB u") (simp_all add: length_colmass)

lemma siblings_code_size: "length (siblings_code s) \<le> 6 * sib_mass s + 3"
 using pack_length[of "flushB s"] by (simp add: siblings_code_def sib_mass_def)

lemma slots_code_size:
 "length (slots_code ks) \<le> 6 * saved_cost sib_mass ks + 4 * length ks + 1"
proof (induction ks)
 case Nil
 show ?case by simp
next
 case (Cons k ks)
 show ?case
 proof (cases k)
  case Spent
  then show ?thesis using Cons.IH by (simp; arith)
 next
  case (Saved r s)
  then show ?thesis using Cons.IH siblings_code_size[of s] by (simp; arith)
 qed
qed

lemma cursor_code_size:
 "length (cursor_code c) \<le> 6 * cursor_cost sib_mass tape_mass c + 2 * rows_mass (sourceB c) + 5"
proof (cases c)
 case (Cursor s ds rows)
 show ?thesis using siblings_code_size[of s] ref_code_length[of ds] rows_code_size[of rows]
   by (simp add: Cursor; arith)
qed

theorem machine_code_length: "length (machine_code u) \<le> 12 * Suc (spaceB u)"
 using cursor_code_size[of "currentB u"] slots_code_size[of "callsB u"] line_code_size[of u]
 by (simp add: machine_code_def spaceB_def payloadB_def; arith)

section \<open>Fixed cell alphabet\<close>

definition flags_alphabet :: "(nat option \<times> bool \<times> bool \<times> bool) set" where
 "flags_alphabet = insert None (Some ` {..127}) \<times> UNIV"

definition machine_alphabet :: "tables \<Rightarrow> bcell option set" where
 "machine_alphabet t = insert None (Some ` (
    {DotC} \<union> ModeC ` UNIV \<union> FlagC ` flags_alphabet \<union> RetC ` return_alphabet \<union>
    BlockC ` block_cells t \<union> DataC ` ref_alphabet t \<union> GlyphC ` ref_chars t))"

theorem machine_alphabet_finite: "finite (machine_alphabet t)"
 by (simp add: machine_alphabet_def flags_alphabet_def finite_return_alphabet pack_finite)

lemma code_letters:
 "None \<in> machine_alphabet t"
 "Some DotC \<in> machine_alphabet t"
 "Some (ModeC m) \<in> machine_alphabet t"
 "k \<in> return_alphabet \<Longrightarrow> Some (RetC k) \<in> machine_alphabet t"
 "f \<in> flags_alphabet \<Longrightarrow> Some (FlagC f) \<in> machine_alphabet t"
 "b \<in> block_cells t \<Longrightarrow> Some (BlockC b) \<in> machine_alphabet t"
 "d \<in> ref_alphabet t \<Longrightarrow> Some (DataC d) \<in> machine_alphabet t"
 "x \<in> ref_chars t \<Longrightarrow> Some (GlyphC x) \<in> machine_alphabet t"
 unfolding machine_alphabet_def by (auto intro: imageI)

lemma unaryB_valid: "set (unaryB n) \<subseteq> machine_alphabet t"
 by (auto simp: unaryB_def intro: code_letters)

lemma fieldB_valid:
 assumes "set xs \<subseteq> A" "\<And>x. x \<in> A \<Longrightarrow> Some (f x) \<in> machine_alphabet t"
 shows "set (fieldB f xs) \<subseteq> machine_alphabet t"
 using assms by (auto simp: fieldB_def intro: code_letters)

lemma rows_code_valid:
 "rows_valid t xs \<Longrightarrow> set (rows_code xs) \<subseteq> machine_alphabet t"
proof (induction xs)
 case Nil
 show ?case by (simp add: code_letters)
next
 case (Cons x xs)
 have f: "set (fieldB GlyphC x) \<subseteq> machine_alphabet t"
   by (rule fieldB_valid[OF _ code_letters(8)]) (use Cons.prems in auto)
 have g: "set (rows_code xs) \<subseteq> machine_alphabet t"
   by (rule Cons.IH) (use Cons.prems in auto)
 show ?case by (simp add: code_letters f g)
qed

lemma line_code_valid:
 "(\<forall>l. fl=Some l \<longrightarrow> valid_ref_word t (content l)) \<Longrightarrow>
   set (line_code fl) \<subseteq> machine_alphabet t"
proof (cases fl)
 case None
 then show ?thesis by (simp add: code_letters)
next
 case (Some l)
 assume h: "\<forall>l. fl=Some l \<longrightarrow> valid_ref_word t (content l)"
 have f: "set (fieldB GlyphC (content l)) \<subseteq> machine_alphabet t"
   by (rule fieldB_valid[OF _ code_letters(8)]) (use h Some in auto)
 show ?thesis by (simp add: Some code_letters unaryB_valid f)
qed

lemma flagsB_valid:
 assumes sv: "siblings_valid t s"
 shows "flagsB s \<in> flags_alphabet"
proof (cases "pendingB s")
 case None
 then show ?thesis by (simp add: flagsB_def flags_alphabet_def)
next
 case (Some a)
 obtain d st tight items where h: "a=Batch d st tight items" by (cases a)
 have d: "d\<le>127" using sv Some h unfolding siblings_valid_def by blast
 show ?thesis by (simp add: flagsB_def flags_alphabet_def Some h d)
qed

lemma siblings_code_valid:
 assumes sv: "siblings_valid t s"
 shows "set (siblings_code s) \<subseteq> machine_alphabet t"
proof -
 have f: "set (fieldB BlockC (pack_blocks (flushB s))) \<subseteq> machine_alphabet t"
   by (rule fieldB_valid[OF pack_valid code_letters(6)]) (use sv in \<open>auto simp: siblings_valid_def\<close>)
 show ?thesis by (simp add: siblings_code_def code_letters(5)[OF flagsB_valid[OF sv]] f)
qed

lemma slots_code_valid:
 "(\<forall>k\<in>set ks. slot_valid t k) \<Longrightarrow> set (slots_code ks) \<subseteq> machine_alphabet t"
proof (induction ks)
 case Nil
 show ?case by (simp add: code_letters)
next
 case (Cons k ks)
 have tail: "set (slots_code ks) \<subseteq> machine_alphabet t" by (rule Cons.IH) (use Cons.prems in auto)
 show ?case
 proof (cases k)
  case Spent
  have valid: "None \<in> return_alphabet" by (simp add: return_alphabet_def)
  show ?thesis by (simp add: Spent tail code_letters(4)[OF valid])
 next
  case (Saved r s)
  have r: "Some r \<in> return_alphabet" using Cons.prems Saved by (auto simp: return_alphabet_def)
  have s: "set (siblings_code s) \<subseteq> machine_alphabet t"
    by (rule siblings_code_valid) (use Cons.prems Saved in auto)
  show ?thesis by (simp add: Saved tail s code_letters(4)[OF r])
 qed
qed

lemma cursor_code_valid:
 assumes c: "cursor_valid t z"
 shows "set (cursor_code z) \<subseteq> machine_alphabet t"
proof (cases z)
 case (Cursor s ds xs)
 have h: "siblings_valid t s" "tape_valid t ds" "rows_valid t xs" using c Cursor by simp_all
 have tape: "set (fieldB DataC (encode_refs ds)) \<subseteq> machine_alphabet t"
   by (rule fieldB_valid[OF h(2) code_letters(7)])
 show ?thesis by (simp add: Cursor siblings_code_valid[OF h(1)] rows_code_valid[OF h(3)] tape)
qed

theorem machine_code_valid:
 assumes "machine_valid t u"
 shows "set (machine_code u) \<subseteq> machine_alphabet t"
proof -
 have data: "cursor_valid t (currentB u)" "\<forall>k\<in>set (callsB u). slot_valid t k"
     "\<forall>l. firstB u=Some l \<longrightarrow> valid_ref_word t (content l)"
   using assms unfolding machine_valid_def by blast+
 show ?thesis by (simp add: machine_code_def code_letters unaryB_valid line_code_valid[OF data(3)]
     cursor_code_valid[OF data(1)] slots_code_valid[OF data(2)])
qed

end
