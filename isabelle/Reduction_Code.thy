theory Reduction_Code
imports Scanner_Code
begin

section \<open>Finite words for the delimiter machine\<close>

text \<open>The scanner stores a single width per run. During reduction the
residual width can differ from the initial one. Encode each run by two
ordinary scanner runs, carrying the residual width and the initial width
modulo three. The second run retains the complete compact delimiter.\<close>

primrec width_pairs :: "stack \<Rightarrow> stack" where
 "width_pairs [] = []"
| "width_pairs (p#ps) = (case p of
      Node v \<Rightarrow> Node v # width_pairs ps
    | Run d k \<Rightarrow> Run (Delim (mark d) k (opens d) (closes d)) k #
                   Run d (initial d) # width_pairs ps)"

fun unpair_widths :: "stack \<Rightarrow> stack" where
 "unpair_widths (Node v # ps) = Node v # unpair_widths ps"
| "unpair_widths (Run a k # Run d j # ps) = Run d k # unpair_widths ps"
| "unpair_widths _ = []"

lemma width_pair_inverse [simp]: "unpair_widths (width_pairs ps) = ps"
 by (induction ps) (auto split: piece.splits)

lemma width_pair_canonical:
 "small_ps ps \<Longrightarrow> \<forall>p\<in>set (width_pairs ps). run_canonical p"
 by (induction ps) (auto simp: small_d_def split: piece.splits)

lemma width_pair_letters: "stack_letters (width_pairs ps) = stack_letters ps"
proof (induction ps)
 case Nil then show ?case by simp
next
 case (Cons p ps)
 then show ?case by (cases p) auto
qed

lemma width_pair_bound: "small_ps ps \<Longrightarrow> stack_mass (width_pairs ps) \<le> 4 * stack_mass ps"
proof (induction ps)
 case Nil then show ?case by simp
next
 case (Cons p ps)
 have h: "stack_mass (width_pairs ps) \<le> 4 * stack_mass ps"
   by (rule Cons.IH) (use Cons.prems in simp)
 show ?case
 proof (cases p)
  case (Node v) with h show ?thesis by (simp; arith)
 next
  case (Run d k)
  have "initial d < 3" using Cons.prems by (simp add: Run small_d_def)
  with h show ?thesis by (simp add: Run; arith)
 qed
qed

definition run_word where "run_word ps = enc_stack (width_pairs ps)"

lemma run_word_inj:
 assumes h: "run_word ps = run_word qs" and p: "small_ps ps" and q: "small_ps qs"
 shows "ps = qs"
proof -
 have "width_pairs ps = width_pairs qs"
   using h unfolding run_word_def
   by (rule enc_stack_inj[OF _ width_pair_canonical[OF p] width_pair_canonical[OF q]])
 then show ?thesis by (metis width_pair_inverse)
qed

lemma length_run_word:
 "small_ps ps \<Longrightarrow> length (run_word ps) \<le> 24 * stack_mass ps + 1"
 using length_enc_stack[of "width_pairs ps"] width_pair_bound[of ps] unfolding run_word_def by arith

lemma run_word_alphabet:
 "valid_stack A ps \<Longrightarrow> set (run_word ps) \<subseteq> span_alphabet A"
 unfolding run_word_def by (rule enc_stack_alphabet) (simp only: width_pair_letters)

section \<open>Framing the work fields in a single word\<close>

text \<open>A tag selects the phase. A reserved separator ends each field.
Fuel is unary. The search phase explicitly stores both the original
piece stack and the still unexamined suffix, alongside the pending
pieces, current run, and already collected inline nodes.\<close>

definition reduction_alphabet where
 "reduction_alphabet t = insert None (image Some (span_alphabet (ref_chars t)))"

lemma finite_reduction_alphabet: "finite (reduction_alphabet t)"
 by (simp add: reduction_alphabet_def finite_span_alphabet)

definition red_field :: "span_cell list \<Rightarrow> span_cell option list" where
 "red_field ws = map Some ws @ [None]"

lemma red_field_prefix [simp]:
 "red_field xs @ u = red_field ys @ v \<longleftrightarrow> xs=ys \<and> u=v"
 by (induction xs arbitrary: ys) (case_tac ys; simp_all add: red_field_def)+

lemma red_field_inj [simp]: "red_field xs = red_field ys \<longleftrightarrow> xs = ys"
 using red_field_prefix[of xs "[]" ys "[]"] by simp

lemma length_red_field [simp]: "length (red_field ws) = length ws + 1"
 by (simp add: red_field_def)

primrec enc_reduction :: "reduction \<Rightarrow> span_cell option list" where
 "enc_reduction (RScan ps todo) =
    Some BeginStack # (red_field (run_word ps) @ red_field (run_word todo))"
| "enc_reduction (RClose n b k ps todo) = Some BeginWidth #
    (red_field (replicate n IncWidth) @ red_field (run_word (Run b k#ps)) @ red_field (run_word todo))"
| "enc_reduction (RFind n b k ps todo rs acc) = Some AddPiece #
    (red_field (replicate n IncWidth) @ red_field (run_word (Run b k#ps)) @
     red_field (run_word todo) @ red_field (run_word rs) @ red_field (enc_nodes acc))"
| "enc_reduction (RFinish ps acc) =
    Some BeginNodes # (red_field (run_word ps) @ red_field (enc_nodes acc))"

lemma run_word_eq:
 "small_ps ps \<Longrightarrow> small_ps qs \<Longrightarrow> (run_word ps = run_word qs) = (ps = qs)"
 using run_word_inj by blast

lemma unary_width_eq [simp]: "(replicate n IncWidth = replicate m IncWidth) = (n = m)"
 by (metis length_replicate)

theorem enc_reduction_inj:
 assumes "small_red s" "small_red u" "enc_reduction s = enc_reduction u"
 shows "s=u"
 using assms
 by (cases s; cases u) (auto simp: run_word_eq dest: enc_nodes_inj)


theorem length_enc_reduction:
 assumes "small_red r"
 shows "length (enc_reduction r) \<le> 24 * reduction_mass r + 10"
proof (cases r)
 case (RScan ps todo)
 have p: "small_ps ps" and q: "small_ps todo" using assms by (simp_all add: RScan)
 show ?thesis using length_run_word[OF p] length_run_word[OF q] by (simp add: RScan; arith)
next
 case (RClose n b k ps todo)
 have p: "small_ps (Run b k#ps)" and q: "small_ps todo" using assms by (auto simp: RClose)
 show ?thesis using length_run_word[OF p] length_run_word[OF q] by (simp add: RClose; arith)
next
 case (RFind n b k ps todo rs acc)
 have p: "small_ps (Run b k#ps)" and q: "small_ps todo" and s: "small_ps rs"
   using assms by (auto simp: RFind)
 show ?thesis using length_run_word[OF p] length_run_word[OF q] length_run_word[OF s] length_enc_nodes[of acc]
   by (simp add: RFind; arith)
next
 case (RFinish ps acc)
 have p: "small_ps ps" using assms by (simp add: RFinish)
 show ?thesis using length_run_word[OF p] length_enc_nodes[of acc] by (simp add: RFinish; arith)
qed

lemma red_field_alphabet:
 "set ws \<subseteq> span_alphabet (ref_chars t) \<Longrightarrow> set (red_field ws) \<subseteq> reduction_alphabet t"
 by (auto simp: reduction_alphabet_def red_field_def)

theorem enc_reduction_alphabet:
 assumes h: "red_letters (ref_chars t) r"
 shows "set (enc_reduction r) \<subseteq> reduction_alphabet t"
proof -
 let ?A = "reduction_alphabet t"
 let ?B = "ref_chars t"
 have tag: "set (Some a#ws) \<subseteq> ?A" if "a \<in> span_alphabet ?B" "set ws \<subseteq> ?A" for a ws
   using that by (simp add: reduction_alphabet_def)
 have app: "set (ws@vs) \<subseteq> ?A" if "set ws \<subseteq> ?A" "set vs \<subseteq> ?A" for ws vs
   using that by simp
 have st: "set (red_field (run_word ps)) \<subseteq> ?A" if "valid_stack ?B ps" for ps
   by (rule red_field_alphabet[OF run_word_alphabet[OF that]])
 have nd: "set (red_field (enc_nodes vs)) \<subseteq> ?A" if "valid_nodes ?B vs" for vs
   by (rule red_field_alphabet[OF enc_nodes_alphabet[OF that]])
 have fuel: "set (red_field (replicate n IncWidth)) \<subseteq> ?A" for n
   by (rule red_field_alphabet) auto
 have add: "valid_stack ?B (Run b k#ps)" if "mark b \<in> ?B" "valid_stack ?B ps" for b k ps
   using that by auto
 from h show ?thesis
   apply (cases r)
   apply (simp_all only: red_letters.simps enc_reduction.simps)
   apply ((elim conjE, intro tag tag_cells app st nd fuel add, (assumption+)?)+)
   done
qed

section \<open>All reduction calls made by the scanner\<close>

lemma red_initial_letters:
 assumes h: "valid_stack A ps"
 shows "red_letters A (RScan [] (rev (map compact_piece ps)))"
proof -
 have c: "piece_letters (compact_piece p) = piece_letters p" for p by (cases p) simp_all
 have m: "stack_letters (map compact_piece ps) = stack_letters ps"
   by (induction ps) (simp_all add: c)
 show ?thesis by (simp only: red_letters.simps rev_map[symmetric] set_rev m h) simp
qed

lemma red_reaches_letters:
 "red_reaches s r \<Longrightarrow> red_letters A s \<Longrightarrow> red_letters A r"
 by (induction rule: red_reaches.induct) (blast intro: red_letters_next)+

lemma stack_mass_take: "stack_mass (take n ps) \<le> stack_mass ps"
proof -
 have "stack_mass (take n ps) + stack_mass (drop n ps) = stack_mass ps"
   using sum_list_append[of "map piece_mass (take n ps)" "map piece_mass (drop n ps)"]
   by (simp only: map_append[symmetric] append_take_drop_id)
 then show ?thesis by arith
qed

text \<open>Closing a bracket reduces a prefix of the piece stack. The final
call reduces the entire stack, obtained by choosing its length for the
prefix parameter. This bound covers every configuration of either call.\<close>

theorem reduction_from_scan:
 assumes src: "valid_ref_word t xs" and n: "i \<le> length xs"
     and sub: "ps = take j (pieces (scanned t ks xs i))"
     and path: "red_reaches (RScan [] (rev (map compact_piece ps))) r"
 shows "small_red r"
       "red_letters (ref_chars t) r"
       "set (enc_reduction r) \<subseteq> reduction_alphabet t"
       "length (enc_reduction r) \<le> 72 * (inlineK t * length xs) + 10"
proof -
 let ?s = "scanned t ks xs i"
 have state: "?s = scanState i t ks (Scan xs lf [] 0 [] 0)" by simp
 have canon: "\<forall>p\<in>set (pieces ?s). run_canonical p"
   by (rule scanner_bracket_bound(4)[OF nextInline_suffix n state])
 have marks: "mark d = 42 \<or> mark d = 95" if "Run d k \<in> set ps" for d k
 proof -
  have "Run d k \<in> set (pieces ?s)" using that unfolding sub by (rule in_set_takeD)
  with canon have "run_canonical (Run d k)" by blast
  then show ?thesis by simp
 qed
 have small: "small_red r" and b: "reduction_mass r \<le> 3 * stack_mass ps"
   using reduction_prefix_bound[OF marks path] by auto
 have v: "valid_stack (ref_chars t) ps"
   unfolding sub by (rule stack_take_letters[OF scan_letters[OF src]])
 have letters: "red_letters (ref_chars t) r"
   by (rule red_reaches_letters[OF path red_initial_letters[OF v]])
 show "small_red r" by (rule small)
 show "red_letters (ref_chars t) r" by (rule letters)
 show "set (enc_reduction r) \<subseteq> reduction_alphabet t" by (rule enc_reduction_alphabet[OF letters])
 have m: "stack_mass (pieces ?s) \<le> inlineK t * length xs"
   using scan_mass[of i t ks "Scan xs lf [] 0 [] 0"] by (simp; arith)
 have q: "stack_mass ps \<le> inlineK t * length xs"
   unfolding sub by (rule order_trans[OF stack_mass_take m])
 show "length (enc_reduction r) \<le> 72 * (inlineK t * length xs) + 10"
   using length_enc_reduction[OF small] b q by arith
qed

end
