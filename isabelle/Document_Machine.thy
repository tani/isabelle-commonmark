theory Document_Machine
imports Syntax_Word Block_Input Block_Code Scanner_Code Reference_Work Leaf_Work
begin

section \<open>A deterministic document transducer at production boundaries\<close>

text \<open>After normalization the machine reads physical lines. When the block
stack becomes empty it emits the definition tape and keeps one copy for
label membership. The second pass runs one scanner at a time. Its pending
input consists of the rest of the block stream. Output is append-only.\<close>

datatype taskCM =
   Extracting block_machine
 | Traversing tape "glyphs event list"
 | Scanning tape "glyphs event list" glyphs nat scanner

definition advanceI where
 "advanceI t ks s = (case suffixI s of [] \<Rightarrow> s | c#cs \<Rightarrow> nextInline t ks s c cs)"

lemma scan_last:
 "advanceI t ks (scanState i t ks s) = scanState (Suc i) t ks s"
proof (induction i arbitrary: s)
 case 0
 then show ?case by (simp add: advanceI_def split: list.splits)
next
 case (Suc i)
 show ?case
 proof (cases "suffixI s")
  case Nil
  then show ?thesis by (simp add: advanceI_def)
 next
  case (Cons c cs)
  then show ?thesis by (simp add: Suc.IH)
 qed
qed

fun handover :: "block_machine \<Rightarrow> syntax_cell list \<times> taskCM" where
 "handover (YieldB n (Cursor s ds xs) ks) =
    (writeRefs (rev ds), Traversing (rev ds) (streamB (rev (flushB s))))"
| "handover (InvokeB n fl e c ks) = ([],Traversing [] [])"

fun stepCM :: "tables \<Rightarrow> taskCM \<Rightarrow> (syntax_cell list \<times> taskCM) option" where
 "stepCM t (Extracting u) =
   (case block_step t u of Some v \<Rightarrow> Some ([], Extracting v) | None \<Rightarrow> Some (handover u))"
| "stepCM t (Traversing ds []) = None"
| "stepCM t (Traversing ds (Inl d#es)) = Some ([outTag d], Traversing ds es)"
| "stepCM t (Traversing ds (Inr x#es)) =
   Some ([], Scanning ds es x (length x) (Scan x lf [] 0 [] 0))"
| "stepCM t (Scanning ds es x (Suc j) s) =
   Some ([], Scanning ds es x j (advanceI t (map fst ds) s))"
| "stepCM t (Scanning ds es x 0 s) =
   Some (writeSpans (resolveRuns (pieces s)), Traversing ds es)"

definition startCM where "startCM xs = Extracting (startBlock (normalize xs))"

section \<open>Representation by a fixed number of finite-alphabet words\<close>

datatype storeCM =
    BlockStore "bcell option list"
  | EventStore "nat option list" "(tagB + nat option) list"
  | ScannerStore "nat option list" "(tagB + nat option) list" glyphs "unit list" "scanner_cell list"

fun saveCM where
 "saveCM (Extracting v) = BlockStore (machine_code v)"
| "saveCM (Traversing ds es) = EventStore (encode_refs ds) (pack_events es)"
| "saveCM (Scanning ds es x n s) =
   ScannerStore (encode_refs ds) (pack_events es) x (replicate n ()) (enc_scanner x s)"

fun cellsCM where
 "cellsCM (BlockStore b) = length b"
| "cellsCM (EventStore d e) = length d + length e"
| "cellsCM (ScannerStore d e xs js z) = length d + length e + length xs + length js + length z"

fun validCM where
 "validCM t (BlockStore b) = (set b \<subseteq> machine_alphabet t)"
| "validCM t (EventStore d e) = (set d \<subseteq> ref_alphabet t \<and> set e \<subseteq> block_cells t)"
| "validCM t (ScannerStore d e xs js z) =
   (set d \<subseteq> ref_alphabet t \<and> set e \<subseteq> block_cells t \<and> valid_ref_word t xs \<and> set z \<subseteq> scanner_cells t)"

fun canonicalCM where
 "canonicalCM t (Extracting u) = True"
| "canonicalCM t (Traversing ds es) = True"
| "canonicalCM t (Scanning ds es xs n s) =
    (\<exists>i. n+i=length xs \<and> s=scanned t (map fst ds) xs i)"

theorem finite_tracks:
 "finite (machine_alphabet t) \<and> finite (ref_alphabet t) \<and> finite (block_cells t) \<and>
  finite (ref_chars t) \<and> finite (UNIV::unit set) \<and> finite (scanner_cells t) \<and> finite (output_cells t)"
 by (simp add: machine_alphabet_finite pack_finite scanner_cells_finite output_finite)

theorem restoreCM:
 assumes "canonicalCM t p" "canonicalCM t q" "saveCM p=saveCM q"
 shows "p=q"
 using assms
 apply (cases p; cases q)
 apply (auto dest: machine_code_injective ref_code_inject pack_events_injective)
 by (rule enc_scanner_inj) (arith, arith, assumption)

definition fitsCM where
 "fitsCM t k s = (canonicalCM t s \<and> validCM t (saveCM s) \<and> cellsCM (saveCM s) \<le> k)"

text \<open>The index is a bound on every state of the execution, including the
initial and halting states. This semantics charges the finite tracks at
each transition. The local cost of evaluating an individual production
is a separate refinement obligation.\<close>

inductive runsCM for t k where
 finished: "fitsCM t k s \<Longrightarrow> stepCM t s = None \<Longrightarrow> runsCM t k s []"
| move: "fitsCM t k s \<Longrightarrow> stepCM t s = Some (out,q) \<Longrightarrow> runsCM t k q rest \<Longrightarrow>
          runsCM t k s (out @ rest)"

lemma runs_deterministic:
 "runsCM t k s y \<Longrightarrow> runsCM t j s z \<Longrightarrow> y=z"
proof (induction arbitrary: z rule: runsCM.induct)
 case (finished s)
 then show ?case by (cases rule: runsCM.cases[OF finished.prems]) auto
next
 case (move s out q rest)
 then show ?case by (cases rule: runsCM.cases[OF move.prems]) auto
qed

end
