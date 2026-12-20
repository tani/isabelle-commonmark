theory Scanner_Code
imports Span_Code Inline_Alphabet
begin

section \<open>Combined finite-alphabet word for each reachable scanner state\<close>

type_synonym scanner_cell = "nat + (bracket_cell + span_cell)"

definition scanner_cells :: "tables \<Rightarrow> scanner_cell set" where
 "scanner_cells t = image Inl (ref_chars t) \<union>
   image Inr (image Inl UNIV \<union> image Inr (span_alphabet (ref_chars t)))"

definition enc_scanner :: "glyphs \<Rightarrow> scanner \<Rightarrow> scanner_cell list" where
 "enc_scanner xs s = Inl (prior s) #
   map Inr (map Inl (bracket_code xs s) @ map Inr (enc_stack (pieces s)))"

abbreviation scanned where
 "scanned t ks xs n \<equiv> scanState n t ks (Scan xs lf [] 0 [] 0)"

lemma scanner_cells_finite: "finite (scanner_cells t)"
proof -
 have r: "finite (ref_chars t)" by (simp add: ref_chars_def)
 show ?thesis using r finite_span_alphabet[OF r] bracket_alphabet_finite
   by (simp add: scanner_cells_def)
qed

lemma separated_tracks:
 fixes a b :: "'a list" and c d :: "'b list"
 assumes "map Inl a @ map Inr c = map Inl b @ map Inr d"
 shows "a = b \<and> c = d"
 using assms
proof (induction a arbitrary: b)
 case Nil
 then show ?case by (cases b; cases c) (auto simp: inj_on_def)
next
 case (Cons x a)
 then show ?case by (cases b; cases d) (auto simp: inj_on_def)
qed

theorem enc_scanner_inj:
 assumes i: "i \<le> length xs" and j: "j \<le> length xs"
   and same: "enc_scanner xs (scanned t ks xs i) = enc_scanner xs (scanned t' ks' xs j)"
 shows "scanned t ks xs i = scanned t' ks' xs j"
proof -
 let ?s = "scanned t ks xs i"
 let ?z = "scanned t' ks' xs j"
 have st: "?s = scanState i t ks (Scan xs lf [] 0 [] 0)" by simp
 have zt: "?z = scanState j t' ks' (Scan xs lf [] 0 [] 0)" by simp
 note p = scanner_bracket_bound[OF nextInline_suffix i st]
 note q = scanner_bracket_bound[OF nextInline_suffix j zt]
 have pr: "prior ?s = prior ?z" using same by (simp add: enc_scanner_def)
 have code: "map Inl (bracket_code xs ?s) @ map Inr (enc_stack (pieces ?s)) =
             map Inl (bracket_code xs ?z) @ map Inr (enc_stack (pieces ?z))"
   using same by (simp add: enc_scanner_def inj_on_def del: map_append map_map)
 have words: "bracket_code xs ?s = bracket_code xs ?z" "enc_stack (pieces ?s) = enc_stack (pieces ?z)"
   using separated_tracks[OF code] by auto
 have v: "bracket_view ?s = bracket_view ?z"
   using p(1) q(1) words(1) by simp
 have equal: "pieces ?s = pieces ?z" by (rule enc_stack_inj[OF words(2) p(4) q(4)])
 show ?thesis using v pr equal by (cases ?s; cases ?z) auto
qed

lemma prior_plain:
 assumes "valid_ref_word t (c#cs)"
 shows "prior (plainStep s c cs) \<in> ref_chars t"
proof -
 have h: "set (c # takeWhile ordinary cs) \<subseteq> set (c#cs)"
    by (auto dest: set_takeWhileD)
 have "last (c#takeWhile ordinary cs) \<in> ref_chars t"
   by (rule subsetD[OF assms], rule subsetD[OF h], rule last_in_set) simp
 then show ?thesis by (simp add: plainStep_def pushPiece_def Let_def)
qed

lemma prior_close:
 "prior (closeBracket t ks s cs) \<in> ref_chars t"
proof -
 have c: "c = 41 \<or> c = 93" if "linkEnd t ks raw cs = Some ((d,c),ys)" for raw d c ys
    using that by (auto simp: linkEnd_def retry_def split: option.splits prod.splits)
 have ch: "c \<in> ref_chars t" if "linkEnd t ks raw cs = Some ((d,c),ys)" for raw d c ys
    using c[OF that] by (auto simp: ref_chars_def)
 have ok: "93 \<in> ref_chars t" by (simp add: ref_chars_def)
 show ?thesis by (auto simp: closeBracket_def pushPiece_def Let_def ok
                   split: list.splits bracket.splits option.splits if_splits prod.splits intro: ch)
qed

lemma prior_step:
 assumes src: "valid_ref_word t (c#cs)"
 shows "prior (nextInline t ks s c cs) \<in> ref_chars t"
proof -
 have a: "at0 cs \<in> ref_chars t" using src by (cases cs) (auto simp: ref_chars_def)
 have small: "lf \<in> ref_chars t" "sp \<in> ref_chars t" "tick \<in> ref_chars t"
      "59 \<in> ref_chars t" "62 \<in> ref_chars t" "91 \<in> ref_chars t"
      "42 \<in> ref_chars t" "95 \<in> ref_chars t" by (simp_all add: ref_chars_def)
 have plain: "prior (plainStep s c cs) \<in> ref_chars t" by (rule prior_plain[OF src])
 have p60: "prior (plainStep s 60 cs) \<in> ref_chars t"
   by (rule prior_plain) (use src in \<open>auto simp: ref_chars_def\<close>)
 have p38: "prior (plainStep s 38 cs) \<in> ref_chars t"
   by (rule prior_plain) (use src in \<open>auto simp: ref_chars_def\<close>)
 have cc: "c \<in> ref_chars t" using src by simp
 show ?thesis by (simp add: nextInline_def angleStep_def codeStep_def markerStep_def
    spaceStep_def openBracket_def pushPiece_def Let_def small plain p60 p38 prior_close cc a
    split: if_splits option.splits prod.splits)
qed

lemma prior_all:
 assumes "valid_ref_word t (suffixI s)" "prior s \<in> ref_chars t"
 shows "prior (scanState n t ks s) \<in> ref_chars t"
 using assms
proof (induction n arbitrary: s)
 case 0
 then show ?case by simp
next
 case (Suc n)
 show ?case
 proof (cases "suffixI s")
  case Nil
  with Suc.prems show ?thesis by simp
 next
  case (Cons c cs)
  with Suc.prems have h: "valid_ref_word t (c#cs)" by simp
  obtain zs where eq: "cs = zs @ suffixI (nextInline t ks s c cs)"
    using nextInline_suffix[of cs t ks s c] by blast
  have y: "valid_ref_word t (suffixI (nextInline t ks s c cs))"
    using h by (subst (asm) eq, simp)
  show ?thesis using Suc.IH[OF y prior_step[OF h]] by (simp add: Cons)
 qed
qed

theorem enc_scanner_alphabet:
 assumes h: "valid_ref_word t xs"
 shows "set (enc_scanner xs (scanned t ks xs n)) \<subseteq> scanner_cells t"
proof -
 have p: "prior (scanned t ks xs n) \<in> ref_chars t"
   by (rule prior_all) (simp add: h, simp add: ref_chars_def)
 have a: "set (enc_stack (pieces (scanned t ks xs n))) \<subseteq> span_alphabet (ref_chars t)"
   by (rule enc_stack_alphabet[OF scan_letters[OF h]])
 show ?thesis using p a by (auto simp: enc_scanner_def scanner_cells_def)
qed

theorem length_enc_scanner:
 assumes n: "n \<le> length xs"
 shows "length (enc_scanner xs (scanned t ks xs n)) \<le> (4 + 6 * inlineK t) * length xs + 3"
proof -
 let ?s = "scanned t ks xs n"
 have st: "?s = scanState n t ks (Scan xs lf [] 0 [] 0)" by simp
 have b: "length (bracket_code xs ?s) \<le> 4 * length xs + 1"
    by (rule scanner_bracket_bound(2)[OF nextInline_suffix n st])
 have m: "stack_mass (pieces ?s) \<le> inlineK t * length xs"
    using scan_mass[of n t ks "Scan xs lf [] 0 [] 0"] by (simp; arith)
 show ?thesis using m b length_enc_stack[of "pieces ?s"]
    by (simp add: enc_scanner_def distrib_right mult.assoc; arith)
qed

end
