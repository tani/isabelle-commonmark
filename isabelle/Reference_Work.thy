theory Reference_Work
imports Reference_Encoding
begin

section \<open>Intermediate configurations of reference extraction\<close>

text \<open>The cursor contains exactly one suffix and the ordered tape accumulated
so far. A successful production exchanges a nonempty prefix of the suffix
for one record. The final step trims the residual text. The fuel is stored
in unary, so the bound applies also when a paragraph has many short lines.
Each step here is a call to a grammar production.\<close>

datatype def_state = DefScan nat tape glyphs | DefStop tape glyphs

fun def_next :: "tables \<Rightarrow> def_state \<Rightarrow> def_state option" where
 "def_next t (DefScan 0 ds xs) = Some (DefStop ds (trim xs))"
| "def_next t (DefScan (Suc n) ds xs) =
    (case referenceDef t xs of None \<Rightarrow> Some (DefStop ds (trim xs))
     | Some (d,ys) \<Rightarrow> Some (DefScan n (d#ds) ys))"
| "def_next t (DefStop ds xs) = None"

inductive def_reaches for t where
 here: "def_reaches t s s"
| more: "def_next t s = Some u \<Longrightarrow> def_reaches t u v \<Longrightarrow> def_reaches t s v"

fun def_value :: "tables \<Rightarrow> def_state \<Rightarrow> tape \<times> glyphs" where
 "def_value t (DefScan n ds xs) = definitions n t ds xs"
| "def_value t (DefStop ds xs) = (ds,xs)"

lemma def_preserves_value:
 "def_next t s = Some u \<Longrightarrow> def_value t s = def_value t u"
 by (induction t s rule: def_next.induct) (auto split: option.splits prod.splits)

theorem definitions_invariant:
 "def_reaches t s u \<Longrightarrow> def_value t s = def_value t u"
 by (induction rule: def_reaches.induct) (auto dest: def_preserves_value)

theorem definitions_run:
 assumes "definitions n t ds xs = (es,ys)"
 shows "def_reaches t (DefScan n ds xs) (DefStop es ys)"
 using assms
proof (induction n arbitrary: ds xs)
 case 0
 then show ?case by (intro def_reaches.more[OF _ def_reaches.here]) simp
next
 case (Suc n)
 show ?case
 proof (cases "referenceDef t xs")
  case None
  with Suc.prems show ?thesis by (intro def_reaches.more[OF _ def_reaches.here]) simp
 next
  case (Some z)
  obtain d rs where z: "z=(d,rs)" by (cases z) simp
  have s: "definitions n t (d#ds) rs = (es,ys)" using Suc.prems Some z by simp
  show ?thesis by (rule def_reaches.more[OF _ Suc.IH[OF s]]) (simp add: Some z)
 qed
qed

fun pack_defs :: "def_state \<Rightarrow> nat option list" where
 "pack_defs (DefScan n ds xs) = None # (ref_field (replicate n 0) @ ref_field xs @ encode_refs ds)"
| "pack_defs (DefStop ds xs) = Some 0 # (ref_field xs @ encode_refs ds)"

lemma def_repl_eq: "replicate n (0::nat) = replicate m 0 \<Longrightarrow> n=m"
 by (drule arg_cong[where f=length]) simp

lemma pack_defs_inject: "pack_defs s = pack_defs u \<Longrightarrow> s=u"
 by (cases s; cases u) (auto dest: ref_code_inject def_repl_eq)

fun def_budget :: "tables \<Rightarrow> def_state \<Rightarrow> nat" where
 "def_budget t (DefScan n ds xs) = 3 + n + 3 * (tape_mass ds + refK t * length xs)"
| "def_budget t (DefStop ds xs) = 2 + 3 * (tape_mass ds + refK t * length xs)"

fun def_valid :: "tables \<Rightarrow> def_state \<Rightarrow> bool" where
 "def_valid t (DefScan n ds xs) = (valid_ref_word t xs \<and> tape_valid t ds)"
| "def_valid t (DefStop ds xs) = (valid_ref_word t xs \<and> tape_valid t ds)"

lemma def_pack_chars:
 "def_valid t s \<Longrightarrow> set (pack_defs s) \<subseteq> ref_alphabet t"
proof -
 have zero: "0 \<in> ref_chars t" by (simp add: ref_chars_def)
 show "def_valid t s \<Longrightarrow> set (pack_defs s) \<subseteq> ref_alphabet t"
  by (cases s) (auto simp: ref_field_def ref_alphabet_def zero)
qed

lemma def_pack_bound: "length (pack_defs s) \<le> def_budget t s"
proof (cases s)
 case (DefScan n ds xs)
 have h: "length xs \<le> refK t * length xs"
   using mult_le_mono1[OF refK_pos[of t], of "length xs"] by simp
 show ?thesis using h ref_code_length[of ds] by (simp add: DefScan ref_field_def; arith)
next
 case (DefStop ds xs)
 have h: "length xs \<le> refK t * length xs"
   using mult_le_mono1[OF refK_pos[of t], of "length xs"] by simp
 show ?thesis using h ref_code_length[of ds] by (simp add: DefStop ref_field_def; arith)
qed

lemma def_stop_step:
 assumes "def_valid t (DefScan n ds xs)"
 shows "def_valid t (DefStop ds (trim xs)) \<and>
    def_budget t (DefStop ds (trim xs)) \<le> def_budget t (DefScan n ds xs)"
proof -
 have v: "valid_ref_word t xs" using assms by simp
 have d: "tape_valid t ds" using assms by simp
 have h: "refK t * length (trim xs) \<le> refK t * length xs"
   by (rule mult_le_mono2[OF ref_trim])
 show ?thesis using h by (simp add: d ref_valid_trim[OF v]; arith)
qed

lemma def_step_space:
 assumes a: "def_next t s = Some u" and b: "def_valid t s"
 shows "def_valid t u \<and> def_budget t u \<le> def_budget t s"
proof (cases s)
 case (DefStop ds xs)
 with a show ?thesis by simp
next
 case (DefScan n ds xs)
 have v: "def_valid t (DefScan n ds xs)" using b DefScan by simp
 have z: "valid_ref_word t xs" and d: "tape_valid t ds" using v by simp_all
 show ?thesis
 proof (cases n)
  case 0
  with a DefScan def_stop_step[OF v] show ?thesis by simp
 next
  case (Suc m)
  show ?thesis
  proof (cases "referenceDef t xs")
   case None
   with a DefScan Suc def_stop_step[OF v] show ?thesis by simp
  next
   case (Some x)
   obtain k url title rs where x: "x=((k,url,title),rs)" by (metis prod.exhaust)
   have r: "referenceDef t xs = Some ((k,url,title),rs)" using Some x by simp
   have successor: "u = DefScan m ((k,url,title)#ds) rs" using a r DefScan Suc by simp
   have chars: "valid_ref_word t k" "valid_ref_word t url" "valid_ref_word t title" "valid_ref_word t rs"
     using ref_def_chars[OF r z] by blast+
   have vv: "def_valid t u" using chars(4) ref_code_cons[OF chars(1,2,3) d] by (simp add: successor)
   have mass: "Suc (length k + length url + length title) + refK t * length rs \<le> refK t * length xs"
     using referenceDef_space[OF r] unfolding ref_cost_def by blast
   have "def_budget t u \<le> def_budget t s" using mass by (simp add: DefScan Suc successor tape_mass_def; arith)
   with vv show ?thesis by blast
  qed
 qed
qed

lemma def_all_space:
 assumes "def_reaches t s u" "def_valid t s"
 shows "def_valid t u \<and> def_budget t u \<le> def_budget t s"
 using assms
proof (induction rule: def_reaches.induct)
 case (here s)
 then show ?case by simp
next
 case (more s u v)
 have a: "def_valid t u \<and> def_budget t u \<le> def_budget t s" by (rule def_step_space[OF more.hyps(1) more.prems])
 from more.IH[OF conjunct1[OF a]] a show ?case by (blast intro: order_trans)
qed

theorem definitions_prefix:
 assumes w: "valid_ref_word t xs" and d: "tape_valid t ds" and r: "def_reaches t (DefScan n ds xs) u"
 shows "set (pack_defs u) \<subseteq> ref_alphabet t \<and>
     length (pack_defs u) \<le> 3 + n + 3 * (tape_mass ds + refK t * length xs)"
proof -
 have v: "def_valid t (DefScan n ds xs)" by (simp add: w d)
 have a: "def_valid t u" and b: "def_budget t u \<le> def_budget t (DefScan n ds xs)"
   using def_all_space[OF r v] by blast+
 show ?thesis using def_pack_chars[OF a] order_trans[OF def_pack_bound b] by simp
qed


section \<open>Recursive calls inside the lexical productions\<close>

text \<open>These configurations expose the current suffix and reversed payload.
The transition relation lists the tail calls of the lexical helpers; when
there is no such call the production returns immediately. Delimiter tests
and dictionary lookups are fixed operations at this level. The balancing
depth and the unescape counter are charged in unary.\<close>

datatype ref_mode =
   QuotedRef nat glyphs bool bool
 | NestedRef nat bool
 | UnescapeRef nat
 | CollapseRef bool
 | FoldRef

datatype ref_aux = Aux ref_mode glyphs glyphs

fun aux_value :: "tables \<Rightarrow> ref_aux \<Rightarrow> glyphs reading" where
 "aux_value t (Aux (QuotedRef q ban ttl esc) xs acc) = enclosed xs q ban ttl esc acc"
| "aux_value t (Aux (NestedRef d esc) xs acc) = balanced xs d esc acc"
| "aux_value t (Aux (UnescapeRef n) xs acc) = Some (decodeEsc n t xs acc,[])"
| "aux_value t (Aux (CollapseRef p) xs acc) = Some (collapse xs p acc,[])"
| "aux_value t (Aux FoldRef xs acc) = Some (rev acc @ concat (map (casefold t) xs),[])"

abbreviation ref_escape where "ref_escape c cs \<equiv> (c=slash \<and> punct (at0 cs))"

inductive aux_move for t where
 quote_escaped: "esc \<and> punct c \<Longrightarrow>
   aux_move t (Aux (QuotedRef q ban ttl esc) (c#cs) a) (Aux (QuotedRef q ban ttl False) cs (c#a))"
| quote_next: "\<not>(esc \<and> punct c) \<Longrightarrow> c\<noteq>q \<Longrightarrow>
   \<not>(has ban c \<or> (ttl \<and> c=lf \<and> at0 (dropWhile horizontal cs)=lf)) \<Longrightarrow>
   aux_move t (Aux (QuotedRef q ban ttl esc) (c#cs) a) (Aux (QuotedRef q ban ttl (c=slash)) cs (c#a))"
| nest_escaped: "esc \<and> punct c \<Longrightarrow>
   aux_move t (Aux (NestedRef d esc) (c#cs) a) (Aux (NestedRef d False) cs (c#a))"
| nest_next: "\<not>(esc \<and> punct c) \<Longrightarrow> \<not>(c\<le>32 \<or> c=127 \<or> (c=41 \<and> d=0)) \<Longrightarrow>
   aux_move t (Aux (NestedRef d esc) (c#cs) a)
     (Aux (NestedRef (if c=40 then d+1 else if c=41 then d-1 else d) (c=slash)) cs (c#a))"
| decode_escaped: "ref_escape c cs \<Longrightarrow>
   aux_move t (Aux (UnescapeRef (Suc n)) (c#cs) a) (Aux (UnescapeRef n) (tl cs) (at0 cs#a))"
| decode_plain: "\<not>ref_escape c cs \<Longrightarrow> (if c=38 then entity t cs else None) = None \<Longrightarrow>
   aux_move t (Aux (UnescapeRef (Suc n)) (c#cs) a) (Aux (UnescapeRef n) cs (c#a))"
| decode_entity: "entity t cs = Some (v,ys) \<Longrightarrow>
   aux_move t (Aux (UnescapeRef (Suc n)) (38#cs) a) (Aux (UnescapeRef n) ys (rev v@a))"
| collapse_white: "white c \<Longrightarrow>
   aux_move t (Aux (CollapseRef p) (c#cs) a) (Aux (CollapseRef (a\<noteq>[])) cs a)"
| collapse_char: "\<not>white c \<Longrightarrow>
   aux_move t (Aux (CollapseRef p) (c#cs) a) (Aux (CollapseRef False) cs (c#(if p then sp#a else a)))"
| fold_char:
  "aux_move t (Aux FoldRef (c#cs) a) (Aux FoldRef cs (rev (casefold t c)@a))"

fun aux_extra :: "ref_mode \<Rightarrow> nat" where
 "aux_extra (QuotedRef q ban ttl esc) = Suc (length ban)"
| "aux_extra (NestedRef d esc) = d"
| "aux_extra (UnescapeRef n) = n"
| "aux_extra (CollapseRef p) = 0"
| "aux_extra FoldRef = 0"

fun aux_width :: "ref_aux \<Rightarrow> nat" where
 "aux_width (Aux m xs a) = length xs"

fun aux_credit :: "tables \<Rightarrow> ref_aux \<Rightarrow> nat" where
 "aux_credit t (Aux m xs a) = Suc (aux_extra m + (2 + refK t)*length xs + length a)"

fun aux_cells :: "ref_aux \<Rightarrow> nat" where
 "aux_cells (Aux m xs a) = Suc (aux_extra m + length xs + length a)"

lemma aux_cells_le: "aux_cells s \<le> aux_credit t s"
 by (cases s) (simp add: distrib_right; arith)

lemma aux_semantics: "aux_move t s u \<Longrightarrow> aux_value t s = aux_value t u"
 by (induction rule: aux_move.induct) (auto split: if_splits)

lemma aux_decrease: "aux_move t s u \<Longrightarrow> aux_width u < aux_width s"
proof (induction rule: aux_move.induct)
 case (decode_entity cs v ys n a)
 then show ?case using entity_suffix[OF decode_entity.hyps] by auto
qed (auto; arith)+

lemma ref_fold_bound: "length (casefold t c) \<le> refK t"
proof -
 have aux: "Suc k \<le> Suc (m + 2 * (Suc k * n))" if "1 \<le> n" for k m n :: nat
 proof -
   have h: "Suc k * 1 \<le> Suc k * n" by (rule mult_le_mono2[OF that])
   show ?thesis using h by (simp only: mult_1_right; arith)
 qed
 show ?thesis unfolding refK_def by (rule order_trans[OF ref_casefold aux]) simp
qed

lemma aux_debit: "aux_move t s u \<Longrightarrow> aux_credit t u \<le> aux_credit t s"
proof (induction rule: aux_move.induct)
 case (decode_escaped c cs n a)
 have h: "(2 + refK t) * length (tl cs) \<le> (2 + refK t) * length cs"
   by (rule mult_le_mono2) simp
 show ?case using h by (simp; arith)
next
 case (decode_entity cs v ys n a)
 have l: "length ys \<le> length cs" using entity_suffix[OF decode_entity.hyps] by auto
 have h: "(2 + refK t) * length ys \<le> (2 + refK t) * length cs"
   by (rule mult_le_mono2[OF l])
 show ?case using h entity_bound[OF decode_entity.hyps] by (simp; arith)
next
 case (fold_char c cs a)
 show ?case using ref_fold_bound[of t c] by (simp; arith)
qed (simp split: if_splits; arith)+

theorem reference_aux_prefix:
 assumes "rtranclp (aux_move t) s u"
 shows "aux_value t s = aux_value t u \<and> aux_cells u \<le> aux_credit t s"
proof -
 have "aux_value t s = aux_value t u \<and> aux_credit t u \<le> aux_credit t s"
   using assms
 proof (induction rule: rtranclp_induct)
  case base
  show ?case by simp
 next
  case (step a b)
  have eq: "aux_value t a = aux_value t b" by (rule aux_semantics[OF step.hyps(2)])
  have le: "aux_credit t b \<le> aux_credit t a" by (rule aux_debit[OF step.hyps(2)])
  show ?case using eq le step.IH by (auto intro: order_trans)
 qed
 then show ?thesis using aux_cells_le[of u t] by (auto intro: order_trans)
qed

section \<open>Encoding of the lexical registers\<close>

fun ref_bit :: "bool \<Rightarrow> nat" where
 "ref_bit True = 1" | "ref_bit False = 0"

fun mode_word :: "ref_mode \<Rightarrow> glyphs" where
 "mode_word (QuotedRef q ban ttl esc) = 0 # ref_bit ttl # ref_bit esc # q # ban"
| "mode_word (NestedRef d esc) = 1 # ref_bit esc # replicate d 0"
| "mode_word (UnescapeRef n) = 2 # replicate n 0"
| "mode_word (CollapseRef p) = [3,ref_bit p]"
| "mode_word FoldRef = [4]"

lemma bit_eq [simp]: "ref_bit b = ref_bit c \<longleftrightarrow> b=c"
 by (cases b; cases c) simp_all

lemma mode_word_inject: "mode_word m = mode_word n \<Longrightarrow> m=n"
 by (cases m; cases n) (auto dest: def_repl_eq)

fun pack_aux :: "ref_aux \<Rightarrow> nat option list" where
 "pack_aux (Aux m xs acc) = ref_field (mode_word m) @ ref_field xs @ ref_field acc"

lemma ref_field_eq: "ref_field x = ref_field y \<Longrightarrow> x=y"
 using field_prefix[of x "[]" y "[]"] by simp

lemma pack_aux_inject: "pack_aux x = pack_aux y \<Longrightarrow> x=y"
 by (cases x; cases y) (auto dest: mode_word_inject ref_field_eq)

lemma mode_word_length: "length (mode_word m) \<le> 3 + aux_extra m"
 by (cases m) simp_all

lemma pack_aux_length: "length (pack_aux x) \<le> 5 + aux_cells x"
proof (cases x)
 case (Aux m xs a)
 show ?thesis using mode_word_length[of m] by (simp add: Aux ref_field_def; arith)
qed

fun aux_valid :: "tables \<Rightarrow> ref_aux \<Rightarrow> bool" where
 "aux_valid t (Aux m xs acc) =
   (valid_ref_word t (mode_word m) \<and> valid_ref_word t xs \<and> valid_ref_word t acc)"

lemma pack_aux_valid:
 "aux_valid t x \<Longrightarrow> set (pack_aux x) \<subseteq> ref_alphabet t"
 by (cases x) (auto simp: ref_alphabet_def ref_field_def)

context
begin

lemma ref_bit_valid [simp]: "ref_bit b \<in> ref_chars t"
 by (cases b) (simp_all add: ref_chars_def)

lemma aux_zero [simp]: "0 \<in> ref_chars t" by (simp add: ref_chars_def)
lemma aux_one [simp]: "1 \<in> ref_chars t" by (simp add: ref_chars_def)
lemma aux_two [simp]: "2 \<in> ref_chars t" by (simp add: ref_chars_def)
lemma aux_three [simp]: "3 \<in> ref_chars t" by (simp add: ref_chars_def)
lemma aux_four [simp]: "4 \<in> ref_chars t" by (simp add: ref_chars_def)
lemma aux_space [simp]: "sp \<in> ref_chars t" by (simp add: ref_chars_def)
lemma aux_rep [simp]: "set (replicate n 0) \<subseteq> ref_chars t" by auto

lemma aux_move_valid:
 assumes h: "aux_move t s u" "aux_valid t s"
 shows "aux_valid t u"
 using h
proof (induction rule: aux_move.induct)
 case (decode_entity cs v ys n a)
 have pre: "valid_ref_word t cs" "valid_ref_word t a" using decode_entity.prems by simp_all
 have rem: "ref_tail cs ys" unfolding ref_tail_def by (rule entity_suffix[OF decode_entity.hyps])
 have ok: "valid_ref_word t ys" by (rule ref_word_tail[OF rem pre(1)])
 show ?case using ok pre ref_entity_chars[OF decode_entity.hyps] by simp
next
 case (decode_escaped c cs n a)
 have pre: "valid_ref_word t cs" "valid_ref_word t a" using decode_escaped.prems by simp_all
 show ?case using pre ref_word_at0[OF pre(1)] ref_word_tl[OF pre(1)] by simp
next
 case (fold_char c cs a)
 have pre: "c \<in> ref_chars t" "valid_ref_word t cs" "valid_ref_word t a" using fold_char.prems by simp_all
 show ?case using pre ref_fold_chars[OF pre(1)] by simp
qed (auto split: if_splits)

theorem reference_aux_encoding:
 assumes reach: "rtranclp (aux_move t) s u" and valid: "aux_valid t s"
 shows "set (pack_aux u) \<subseteq> ref_alphabet t \<and> length (pack_aux u) \<le> 5 + aux_credit t s"
proof -
 have v: "aux_valid t u" using reach valid
   by (induction rule: rtranclp_induct) (auto intro: aux_move_valid)
 have bound: "length (pack_aux u) \<le> 5 + aux_credit t s"
   using pack_aux_length[of u] conjunct2[OF reference_aux_prefix[OF reach]] by arith
 show ?thesis using pack_aux_valid[OF v] bound by blast
qed

end

end
