theory Word_Machine
imports Linear_Document Scanner_Word Block_Decode Syntax_Decode
begin

section \<open>Executing the grammar on its finite-alphabet stores\<close>

text \<open>The block and event cases use the structural readers. The scanner
retains its encoded bracket stack throughout. For a closing bracket, at
most two openers are reconstructed, independently of nesting depth.\<close>

abbreviation saved_step where
 "saved_step t s \<equiv> map_option (map_prod id saveCM) (stepCM t s)"

fun word_step :: "tables \<Rightarrow> storeCM \<Rightarrow> (syntax_cell list \<times> storeCM) option" where
 "word_step t (BlockStore w) = saved_step t (Extracting (unpack_machine w))"
| "word_step t (EventStore d e) = saved_step t (Traversing (unpack_refs d) (unpack_events e))"
| "word_step t (ScannerStore d e xs [] w) =
     Some (writeSpans (resolveRuns (fst (snd (unpack_scan w)))), EventStore d e)"
| "word_step t (ScannerStore d e xs (u#js) w) =
     Some ([], ScannerStore d e xs js
       (scan_word (compact_next t (map fst (unpack_refs d)) xs (unpack_scan w))))"

definition word_start where "word_start xs = saveCM (startCM xs)"

theorem word_step_simulation:
 assumes c: "canonicalCM t s"
 shows "word_step t (saveCM s) = saved_step t s"
proof (cases s)
 case (Extracting v)
 then show ?thesis by simp
next
 case (Traversing ds es)
 then show ?thesis by simp
next
 case (Scanning ds es xs j a)
 obtain i where i: "i \<le> length xs" "a=scanned t (map fst ds) xs i"
   using c unfolding Scanning canonicalCM.simps by (metis add_leD2 order_refl)
 note inv = unpack_scan_inverse[OF scanner_bracket_bound(4)[OF nextInline_suffix i]]
 note step = compact_next_correct[OF i]
 show ?thesis unfolding Scanning
   by (cases j) (simp_all add: inv step, simp add: squash_def)
qed

section \<open>Bounded runs on the words themselves\<close>

inductive word_run for t k where
 halt: "validCM t u \<Longrightarrow> cellsCM u \<le> k \<Longrightarrow> word_step t u = None \<Longrightarrow> word_run t k u []"
| more: "validCM t u \<Longrightarrow> cellsCM u \<le> k \<Longrightarrow> word_step t u = Some (part,v) \<Longrightarrow>
     word_run t k v rest \<Longrightarrow> word_run t k u (part @ rest)"

lemma word_execution:
 "runsCM t k s y \<Longrightarrow> word_run t k (saveCM s) y"
proof (induction rule: runsCM.induct)
 case (finished s)
 then show ?case
   by (intro word_run.halt) (auto simp: fitsCM_def word_step_simulation)
next
 case (move s out q rest)
 have v: "canonicalCM t s" "validCM t (saveCM s)" "cellsCM (saveCM s) \<le> k"
   using move.hyps(1) by (simp_all add: fitsCM_def)
 have step: "word_step t (saveCM s) = Some (out,saveCM q)"
   using word_step_simulation[OF v(1)] move.hyps(2) by simp
 show ?case by (rule word_run.more[OF v(2) v(3) step move.IH])
qed

lemma word_unique:
 "word_run t k s y \<Longrightarrow> word_run t j s z \<Longrightarrow> y=z"
proof (induction arbitrary: z rule: word_run.induct)
 case (halt s)
 then show ?case by (cases rule: word_run.cases[OF halt.prems]) auto
next
 case (more s out q rest)
 then show ?case by (cases rule: word_run.cases[OF more.prems]) auto
qed

theorem word_machine_correct:
 "word_run t (parseK t * Suc (length xs)) (word_start xs) (encodeDoc (parse t xs))"
 unfolding word_start_def by (rule word_execution[OF document_linear_run])

theorem bounded_grammar:
 "evaluate t grammar (SourceD xs) = Some (DocumentD d) \<longleftrightarrow>
    word_run t (parseK t * Suc (length xs)) (word_start xs) (encodeDoc d)"
proof
 assume h: "evaluate t grammar (SourceD xs) = Some (DocumentD d)"
 show "word_run t (parseK t * Suc (length xs)) (word_start xs) (encodeDoc d)"
   unfolding word_start_def by (rule word_execution[OF grammar_machine[THEN iffD1, OF h]])
next
 assume w: "word_run t (parseK t * Suc (length xs)) (word_start xs) (encodeDoc d)"
 have "d = parse t xs" by (rule syntax_recovery[OF word_unique[OF w word_machine_correct]])
 then show "evaluate t grammar (SourceD xs) = Some (DocumentD d)" by (simp add: parse_total)
qed

end
