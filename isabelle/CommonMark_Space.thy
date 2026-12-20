theory CommonMark_Space
imports Word_Space Definition_Budget
begin

section \<open>A common budget for the document and its subcomputations\<close>

text \<open>The extra tracks describe the states of calls made inside a production.
A scanner can reduce any prefix of its piece stack. A block invocation can
start a paragraph at the current line and collect references at any stage
of that paragraph. Both relations overapproximate the calls, so they cover
earlier failed attempts as well as successful ones.\<close>

datatype scratchCM =
    FreeCM
  | RedCM "span_cell option list"
  | DefCM "nat option list" "nat option list" "nat option list"

fun work_cells where
 "work_cells FreeCM = (0::nat)"
| "work_cells (RedCM z) = length z"
| "work_cells (DefCM d a y) = length d + length a + length y"

fun work_valid where
 "work_valid t FreeCM = True"
| "work_valid t (RedCM z) = (set z \<subseteq> reduction_alphabet t)"
| "work_valid t (DefCM d a y) =
    (set d \<subseteq> ref_alphabet t \<and> set a \<subseteq> ref_alphabet t \<and> set y \<subseteq> ref_alphabet t)"

inductive scratch_at for t where
 free: "scratch_at t u FreeCM"
| reducing:
   "ps = take m (fst (snd (unpack_scan z))) \<Longrightarrow>
    red_reaches (RScan [] (rev (map compact_piece ps))) r \<Longrightarrow>
    scratch_at t (ScannerStore d a x js z) (RedCM (enc_reduction r))"
| collecting:
   "unpack_machine b = InvokeB n fl e (Cursor s ds (x#rs)) ks \<Longrightarrow>
    (case fl of None \<Rightarrow> view (stack_path ks) (Line 0 x) | Some q \<Rightarrow> (q,True)) = (l,pres) \<Longrightarrow>
    paragraph_at t (stack_path ks) rs ds [dropWhile white (content l)] ys env acc \<Longrightarrow>
    def_reaches t (DefScan (length acc) env (joinLines (rev acc))) r \<Longrightarrow>
    scratch_at t (BlockStore b)
      (DefCM (pack_defs r) (accumulator_word acc) (accumulator_word ys))"

lemma extracting_step:
 "stepCM t p = Some (w,Extracting z) \<Longrightarrow> \<exists>u. p=Extracting u \<and> block_step t u = Some z"
proof (induction t p rule: stepCM.induct)
 case (1 t u)
 then show ?case by (cases u rule: handover.cases) (auto split: option.splits)
qed auto

lemma extracting_prefix:
 "prefixCM t p w q \<Longrightarrow> q=Extracting z \<Longrightarrow> \<exists>u. p=Extracting u \<and> block_run t u z"
proof (induction rule: prefixCM.induct)
 case initial
 then show ?case by (auto intro: block_run.idle)
next
 case (advance s out q ys r)
 then obtain v where q: "q=Extracting v" "block_run t v z" by blast
 then show ?case using extracting_step[OF advance.hyps(1)[unfolded q(1)]]
    by (auto intro: block_run.take_step)
qed

definition scratchK where
 "scratchK t = max (72 * inlineK t * parseK t + 10) (defK t)"

theorem scratch_bound:
 assumes pos: "word_at t (word_start xs) w u" and aux: "scratch_at t u a"
 shows "work_valid t a \<and> work_cells a \<le> scratchK t * Suc (length xs)"
proof -
 obtain q where q: "prefixCM t (startCM xs) w q" "u=saveCM q"
   using word_simulates_prefix[OF pos document_linear_run[of t xs] word_start_def] by blast
 show ?thesis using aux q(2)
 proof (cases rule: scratch_at.cases)
  case free
  then show ?thesis by simp
 next
  case (reducing ps m z r d a x js)
  obtain ds es j s where st: "q=Scanning ds es x j s" "z=enc_scanner x s"
    using reducing q(2) by (cases q) auto
  note p = q(1)[unfolded st(1)]
  obtain i where i: "i \<le> length x" "s=scanned t (map fst ds) x i"
    using document_prefix(1)[OF p] unfolding canonicalCM.simps by (metis add_leD2 order_refl)
  have stack: "ps = take m (pieces s)"
    using reducing st(2) unpack_scan_inverse[OF scanner_bracket_bound(4)[OF nextInline_suffix i]]
    by (simp add: squash_def)
  note red = delimiter_budget[OF p stack reducing(4)]
  have b: "length (enc_reduction r) \<le> scratchK t * Suc (length xs)"
    by (rule order_trans[OF red(3)], rule mult_right_mono) (simp_all add: scratchK_def)
  show ?thesis using red(2) b reducing by simp
 next
  case (collecting b n fl e s ds x rs ks l pres ys env acc r)
  let ?v = "InvokeB n fl e (Cursor s ds (x#rs)) ks"
  have st: "q=Extracting ?v" using collecting q(2) by (cases q) auto
  have h: "block_run t (startBlock (normalize xs)) ?v"
    using extracting_prefix[OF q(1) st] unfolding startCM_def by simp
  note def = definition_budget[OF h collecting(4,5,6)]
  have bnd: "length (pack_defs r) + length (accumulator_word acc) + length (accumulator_word ys)
                \<le> scratchK t * Suc (length xs)"
    by (rule order_trans[OF def(1)], rule mult_right_mono) (simp_all add: scratchK_def)
  show ?thesis using def bnd collecting by simp
 qed
qed


section \<open>The document theorem\<close>

definition spaceK where "spaceK t = parseK t + parseK t + scratchK t"

theorem commonmark_space:
 assumes p: "word_at t (word_start xs) w u" and a: "scratch_at t u tmp"
 shows "validCM t u \<and> set w \<subseteq> output_cells t \<and> work_valid t tmp \<and>
   cellsCM u + length w + work_cells tmp \<le> spaceK t * Suc (length xs)"
proof -
 have b: "cellsCM u + length w + work_cells tmp \<le> spaceK t * Suc (length xs)"
   unfolding spaceK_def distrib_right
   by (rule add_le_mono[OF add_le_mono[OF word_live(3)[OF p] word_live(4)[OF p]]
          conjunct2[OF scratch_bound[OF p a]]])
 show ?thesis using b word_live(1,2)[OF p] scratch_bound[OF p a] by blast
qed

theorem commonmark_transduction:
 "(\<exists>w u. word_at t (word_start xs) w u \<and> word_step t u = None \<and>
         evaluate t grammar (SourceD xs) = Some (DocumentD (decodeDoc w))) \<and>
  (\<forall>w u. word_at t (word_start xs) w u \<longrightarrow> word_step t u = None \<longrightarrow>
     w = encodeDoc (parse t xs))"
proof -
 have a: "\<exists>u. word_at t (word_start xs) (encodeDoc (parse t xs)) u \<and> word_step t u = None"
   by (rule word_halts[OF word_machine_correct])
 have b: "w = encodeDoc (parse t xs)" if p: "word_at t (word_start xs) w u" and h: "word_step t u = None"
   for w u
 proof -
  obtain r where eq: "encodeDoc (parse t xs) = w@r" and
    run: "word_run t (parseK t * Suc (length xs)) u r"
    using word_suffix[OF p word_machine_correct] by blast
  show ?thesis using h eq by (cases rule: word_run.cases[OF run]) auto
 qed
 show ?thesis
 proof (intro conjI)
  show "\<exists>w u. word_at t (word_start xs) w u \<and> word_step t u = None \<and>
         evaluate t grammar (SourceD xs) = Some (DocumentD (decodeDoc w))"
    by (rule exI[of _ "encodeDoc (parse t xs)"]) (simp add: parse_total a)
  show "\<forall>w u. word_at t (word_start xs) w u \<longrightarrow> word_step t u = None \<longrightarrow> w = encodeDoc (parse t xs)"
    using b by blast
 qed
qed

text \<open>The alphabet and coefficients depend only on the four fixed
dictionaries. The cost model measures the store at grammar transitions,
the output so far and the indicated nested work tracks. It makes no
unit-cost assumption about a natural number or a tree fitting in one cell.
A compilation of each HOL operation into local tape instructions would
require a further refinement theorem.\<close>

export_code word_start word_step cellsCM encodeDoc decodeDoc parse html resolveRefs render
 in Scala module_name BoundedDoc file_prefix "BoundedDoc"

end
