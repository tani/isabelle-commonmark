theory Reference_Growth
  imports Paragraph_Rendering
begin

section \<open>Quadratic output from shortcut references\<close>

abbreviation lb where "lb \<equiv> scalar_of 91"
abbreviation rb where "rb \<equiv> scalar_of 93"
abbreviation gt where "gt \<equiv> scalar_of 62"
abbreviation repeated where "repeated n \<equiv> replicate n a"
definition refsN where "refsN n = [(label_key [a], Target (repeated n) None)]"
definition ident where "ident n = [lb,a,rb,scalar_of 58,scalar_of 60] @ repeated n @ [gt]"
fun usesN where
 "usesN 0 = []"
| "usesN (Suc k) = [lb,a,rb,a] @ usesN k"
text \<open>One definition with a unary destination on the first line, immediately
followed by a paragraph with k shortcut references separated by the letter a.\<close>
definition documentN where "documentN n k = ident n @ lf # a # usesN k"
abbreviation links where "links n \<equiv> documentN n n"

lemma rep_angle: "rd_angle acc (repeated n @ gt#r) = Some (rev acc @ repeated n, r)"
 by (induction n arbitrary: acc) (simp_all add: nums)
lemma rep_decode: "dc_go acc (repeated n) = rev acc @ repeated n"
 by (induction n arbitrary: acc) (simp_all add: dc_amp_def dc_bslash_def)
lemma read_ident: "read_defs (ident n @ lf#a#r) = (refsN n, a#r)"
proof -
 have first: "rd_def (ident n @ lf#a#r) = Some ([a], repeated n, None, a#r)"
   by (simp add: ident_def rd_def_def rd_label_scan_def rd_label_ok_def nums
       rd_def_dest_def rep_angle rd_def_rest_def rd_sep_def rd_title_def)
 have second: "rd_def (a#r) = None" by (simp add: rd_def_def rd_label_scan_def nums)
 show ?thesis
  apply (unfold read_defs_def)
  apply (subst rd_defs.simps)
  apply (simp only: first option.case prod.case)
  apply (subst rd_defs.simps)
  by (simp add: second refsN_def rd_entry_def decode_markup_def rep_decode del: rd_defs.simps)
qed

lemma letters_uses: "set (usesN n) \<subseteq> {lb,rb,a}" by (induction n) auto
lemma link_blocks: "bc_result (normalize (documentN n k)) [Paragraph (a#usesN k)] (refsN n)"
proof -
 have c1: "\<forall>x\<in>set (ident n). point x \<notin> {0,10,13}" by (auto simp: ident_def nums)
 have c2: "\<forall>x\<in>set (a#usesN k). point x \<notin> {0,10,13}" using letters_uses[of k] by (auto simp: nums)
 have sc: "scan_lines (a#usesN k) [] [ident n] = [ident n,a#usesN k]"
   using scan_clean[OF c2, of "[]" "[]" "[ident n]"] by (simp del: scan_lines_simps(2))
 have nm: "normalize (documentN n k) = [ident n,a#usesN k]"
   unfolding normalize_def documentN_def by (subst scan_clean[OF c1], subst scan_lines_simps(2), simp add: sc nums del: scan_lines_simps(2))
 have dh: "dropWhile horizontal (rev (usesN k) @ a#lf#rev (ident n)) = rev (usesN k) @ a#lf#rev (ident n)"
   using letters_uses[of k] by (cases "usesN k" rule: rev_cases) (auto simp: nums)
 have first: "bc_step bc_init (ident n) (BCfg [BFDoc []] (BLPara [ident n]) [])"
   by (simp add: bc_init_def ident_def start_step(2))
 have second: "bc_step (BCfg [BFDoc []] (BLPara [ident n]) []) (a#usesN k)
   (BCfg [BFDoc []] (BLPara [a#usesN k, ident n]) [])" by (rule next_step)
 have run: "bc_run bc_init [ident n, a#usesN k] (BCfg [BFDoc []] (BLPara [a#usesN k, ident n]) [])"
   by (rule bc_run_line[OF first bc_run_line[OF second bc_run_nil]])
 have close: "bc_close_to 1 (BCfg [BFDoc []] (BLPara [a#usesN k, ident n]) []) =
   BCfg [BFDoc [Paragraph (a#usesN k)]] BLNone (rev (refsN n))"
   by (simp add: bc_close_leaf_def bc_ptext_def dh read_ident bc_lf_def)
 show ?thesis using bc_result_intro[OF run close] by (simp add: nm)
qed

lemma short_ref: "read_tail (refsN n) [a] (a#r) = Some (Target (repeated n) None,a#r)"
 by (cases r) (simp_all add: read_tail_def rd_inline_tail_def rd_reference_def rd_lookup_def
    rd_label_scan_def rd_raw_ok_def rd_label_ok_def refsN_def nums)

abbreviation link_node where "link_node n \<equiv> Link (Target (repeated n) None) [Text [a]]"
lemma use_once:
 "cvi_runs (refsN n) q (lb#a#rb#a#r) acc [] out \<longleftrightarrow>
  cvi_runs (refsN n) (Some rb) (a#r) (Node (link_node n)#acc) [] out"
 by (simp add: cvi_runs_cons cvi_move_Cons cvi_lex_def cvi_close_def cvi_text_def cvi_defs nums short_ref
     Let_def resolve_runs_def ec_inline_def)

definition tag where "tag n = tag_bytes LinkOpen @ repeated n @ tag_bytes AttrClose @ tag_bytes TagEnd @
 a # tag_bytes AnchorClose"
lemma url_rep: "ebytes (replicate n (UrlChar a)) = repeated n"
 by (induction n) (simp_all add: event_url_def event_safe_def ascii_alnum_def ascii_alpha_def nums Let_def)
lemma emit_link:
 "emits (refsN n) (a#r) y \<Longrightarrow> emits (refsN n) (lb#a#rb#a#r) (tag n @ y)"
 unfolding emits_def
 apply (intro allI)
 subgoal for q acc
 apply (drule spec[where x="Some rb"], drule spec[where x="Node (link_node n)#acc"])
 apply (elim exE conjE)
 subgoal for xs
 apply (rule exI[where x="link_node n#xs"])
 by (simp add: use_once tag_def url_rep title_events_def event_text_def nums)
 done
 done

lemma many_links:
 "\<exists>y. emits (refsN n) (usesN k) y \<and> k*n \<le> length y"
proof (induction k)
 case 0 then show ?case by (auto intro: emit_empty)
next
 case (Suc k)
 then obtain y where ey: "emits (refsN n) (usesN k) y" "k*n \<le> length y" by blast
 have t: "n \<le> length (tag n)" by (simp add: tag_def)
 show ?case using emit_link[OF emit_a[OF ey(1)]] t ey(2)
   by (rule_tac x="tag n @ a#y" in exI) (simp; linarith)
qed

text \<open>The HTML of the family, written out: each use prints an anchor
carrying the whole destination.\<close>
fun uses_html where
 "uses_html n 0 = []"
| "uses_html n (Suc k) = tag n @ a # uses_html n k"
definition reference_html where "reference_html n k = para (a # uses_html n k)"

lemma uses_emit: "emits (refsN n) (usesN k) (uses_html n k)"
 by (induction k) (simp_all add: emit_empty emit_a emit_link)

lemma uses_length: "length (uses_html n k) = k * (length (tag n) + 1)"
 by (induction k) (simp_all add: algebra_simps)

theorem reference_derivation: "commonmark (documentN n k) (reference_html n k)"
 unfolding reference_html_def
 by (rule commonmark_emit[OF link_blocks emit_a[OF uses_emit]])

theorem reference_unique: "commonmark (documentN n k) y \<Longrightarrow> y = reference_html n k"
 using reference_derivation by (simp add: commonmark_convert)

lemma reference_growth: "k*n \<le> length (reference_html n k)"
proof -
 have "n \<le> length (tag n)" by (simp add: tag_def)
 then have "k*n \<le> k * length (tag n)" by (rule mult_le_mono2)
 then have "k*n \<le> length (uses_html n k)" unfolding uses_length distrib_left mult_1_right by linarith
 then show ?thesis by (simp add: reference_html_def para_def ascii_def)
qed

theorem rectangular_output_spec:
  "commonmark (documentN n k) y \<Longrightarrow> k*n \<le> length y"
  by (drule reference_unique) (simp add: reference_growth)

lemma rectangular_output:
 "length (documentN n k) = n+4*k + 8"
 "k*n \<le> length (convert (documentN n k))"
proof -
 have "length (usesN k) = 4*k" by (induction k) simp_all
 then show "length (documentN n k) = n+4*k + 8" by (simp add: documentN_def ident_def)
 show "k*n \<le> length (convert (documentN n k))"
   by (rule rectangular_output_spec) (simp only: commonmark_convert)
qed

theorem quadratic_output:
 "length (links n) = 5*n + 8"
 "n*n \<le> length (convert (links n))"
proof -
 show "length (links n) = 5*n + 8" using rectangular_output(1)[of n n] by linarith
 show "n*n \<le> length (convert (links n))" by (rule rectangular_output(2))
qed

theorem quadratic_worst:
 assumes "26\<le>N"
 shows "\<exists>x. length x = N \<and> N^2 \<le> 100*length (convert x)"
proof -
 let ?n = "(N-8) div 5"
 have rem: "(N-8) mod 5 < 5" by simp
 have div: "?n*5 + ((N-8) mod 5) = N-8" by (rule div_mult_mod_eq)
 have bounds: "N \<le> 10*?n" "?n \<le> N-8-4*?n" "(N-8-4*?n)+4*?n+8=N"
   using div rem assms by linarith+
 have "N^2 \<le> (10*?n)^2" by (rule power_mono[OF bounds(1)]) simp
 also have "\<dots> = 100*(?n*?n)" by (simp add: power_mult_distrib power2_eq_square ac_simps)
 also have "\<dots> \<le> 100*(?n*(N-8-4*?n))"
   by (rule mult_left_mono, rule mult_left_mono[OF bounds(2)]) simp_all
 also have "\<dots> \<le> 100*length (convert (documentN (N-8-4*?n) ?n))"
   by (rule mult_left_mono[OF rectangular_output(2)]) simp
 finally show ?thesis
   by (rule_tac x="documentN (N-8-4*?n) ?n" in exI) (simp only: rectangular_output(1) bounds(3) simp_thms)
qed

theorem quadratic_output_spec:
  "commonmark (links n) y \<Longrightarrow> n*n \<le> length y"
  by (rule rectangular_output_spec)

theorem quadratic_worst_spec:
  assumes "26\<le>N"
  shows "\<exists>x. length x = N \<and> (\<forall>y. commonmark x y \<longrightarrow> N^2 \<le> 100*length y)"
  using quadratic_worst[OF assms] by (simp add: commonmark_convert)

end
