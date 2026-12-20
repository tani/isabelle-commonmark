theory Tree_Events
imports Tree_Step Tree_Mealy
begin

section \<open>Traversing a packed block stream\<close>

text \<open>A tag occupies one cell. A text field occupies a sequence of
scalar cells followed by an end marker, including for the empty field.
Two Boolean-state scans copy the initial field and the remaining stream
respectively. Neither scan reconstructs a list of decoded events.\<close>

type_synonym eventCellL = "tagB + nat option"

fun fieldStepL :: "bool \<Rightarrow> eventCellL \<Rightarrow> bool \<times> glyphs" where
 "fieldStepL False c = (False,[])"
| "fieldStepL True (Inr (Some x)) = (True,[x])"
| "fieldStepL True _ = (False,[])"

fun restStepL :: "bool \<Rightarrow> eventCellL \<Rightarrow> bool \<times> eventCellL list" where
 "restStepL False c = (False,[c])"
| "restStepL True (Inr None) = (False,[])"
| "restStepL True _ = (True,[])"

abbreviation eventFieldL where "eventFieldL \<equiv> mealyL fieldStepL (\<lambda>_. []) True"
abbreviation afterFieldL where "afterFieldL \<equiv> mealyL restStepL (\<lambda>_. []) True"

lemma fieldStepL_end [simp]: "mealyL fieldStepL (\<lambda>_. []) False w = []"
 by (induction w) simp_all
lemma restStepL_end [simp]: "mealyL restStepL (\<lambda>_. []) False w = w"
 by (induction w) simp_all

lemma eventFieldL_correct: "eventFieldL (pack_events (Inr x#es)) = x"
 unfolding pack_events.simps by (induction x) simp_all
lemma afterFieldL_correct: "afterFieldL (pack_events (Inr x#es)) = pack_events es"
 unfolding pack_events.simps by (induction x) simp_all

lemma events_empty_iff [simp]: "pack_events es = [] \<longleftrightarrow> es = []"
 by (cases es rule: pack_events.cases) auto

lemma events_tag:
 assumes "pack_events es \<noteq> []" "hd (pack_events es) = Inl tag"
 shows "\<exists>rs. es = Inl tag#rs"
 using assms by (cases es rule: pack_events.cases) (auto simp: hd_append hd_map split: if_splits)

lemma events_field:
 assumes "pack_events es \<noteq> []" "hd (pack_events es) = Inr c"
 shows "\<exists>x rs. es = Inr x#rs"
 using assms by (cases es rule: pack_events.cases) auto

section \<open>Initial scanner and countdown\<close>

text \<open>The bracket tape includes an implicit cursor entry. Initially
its three unary fields all have the same length as the scalar word.
A constant map constructs each such field and the countdown.\<close>

lemma builds_repeated:
 assumes xs: "builds P A (\<lambda>s. listL e (x s))"
 shows "builds P A (\<lambda>s. listL g (replicate (length (x s)) b))"
proof -
 have rep: "map (\<lambda>_. b) ys = replicate (length ys) b" for ys by (induction ys) simp_all
 have "builds P A (\<lambda>s. listL g (map (\<lambda>_. b) (x s)))"
    by (rule builds_map[OF xs, where Q="\<lambda>_. True"]) (auto intro: builds_const)
 then show ?thesis by (simp only: rep)
qed

lemma initial_scanner_word:
 "enc_scanner x (Scan x lf [] 0 [] 0) =
    [Inl lf] @ replicate (length x) (Inr (Inl AdvanceRaw)) @
    replicate (length x) (Inr (Inl LowerHeight)) @
    replicate (length x) (Inr (Inl LowerEpoch)) @
    [Inr (Inl (BracketFlag False)), Inr (Inr BeginStack)]"
 by (simp add: enc_scanner_def bracket_code_def)

lemma builds_initial_scanner:
 assumes xs: "builds P A (\<lambda>s. listL e (x s))"
 shows "builds P A (\<lambda>s. listL g (enc_scanner (x s) (Scan (x s) lf [] 0 [] 0)))"
 unfolding initial_scanner_word
 by (rule builds_append, rule builds_const,
     rule builds_append, rule builds_repeated[OF xs],
     rule builds_append, rule builds_repeated[OF xs],
     rule builds_append, rule builds_repeated[OF xs], rule builds_const)

section \<open>Projections of the stored event stream\<close>

type_synonym eventPairL = "tape \<times> glyphs event list"

abbreviation eventBankL :: "eventPairL \<Rightarrow> storeCM" where
 "eventBankL s \<equiv> EventStore (encode_refs (fst s)) (pack_events (snd s))"

abbreviation eventCodeL where "eventCodeL t s \<equiv> storeL t (eventBankL s)"
abbreviation eventNextL where "eventNextL t s \<equiv> decisionL t (eventBankL s)"

lemma eventPartsL:
 "builds P (eventCodeL t) (\<lambda>s. listL (symbolL (ref_alphabet t)) (encode_refs (fst s)))"
 "builds P (eventCodeL t) (\<lambda>s. listL (symbolL (block_cells t)) (pack_events (snd s)))"
 unfolding storeL.simps
 by (rule builds_left[OF builds_right[OF builds_id]],
     rule builds_right[OF builds_right[OF builds_id]])

lemma eventConsL:
 assumes nz: "\<And>s. P s \<Longrightarrow> pack_events (snd s) \<noteq> []"
 shows "builds P (eventCodeL t) (\<lambda>s.
    PairL (symbolL (block_cells t) (hd (pack_events (snd s))))
      (listL (symbolL (block_cells t)) (tl (pack_events (snd s)))))"
proof (rule builds_cong[OF eventPartsL(2), where f=id and P=P])
 fix s assume "P s"
 then show "P (id s)" by simp
next
 fix s assume "P s"
 show "eventCodeL t s = eventCodeL t (id s)" by simp
next
 fix s assume p: "P s"
 show "PairL (symbolL (block_cells t) (hd (pack_events (snd s))))
      (listL (symbolL (block_cells t)) (tl (pack_events (snd s)))) =
    listL (symbolL (block_cells t)) (pack_events (snd (id s)))"
   using nz[OF p] by (cases "pack_events (snd s)") auto
qed

section \<open>Three event decisions\<close>

lemma eventPassL:
 fixes d :: "bool \<Rightarrow> eventCellL \<Rightarrow> bool \<times> 'b list"
 assumes valid: "\<And>s. P s \<Longrightarrow> set (pack_events (snd s)) \<subseteq> block_cells t"
 shows "builds P (eventCodeL t)
    (\<lambda>s. listL g (mealyL d (\<lambda>_. []) True (pack_events (snd s))))"
proof -
 have scan: "builds (\<lambda>w. set w \<subseteq> block_cells t) (listL (symbolL (block_cells t)))
                  (\<lambda>w. listL g (mealyL d (\<lambda>_. []) True w))"
   by (rule builds_mealy[OF pack_finite inj_symbolL[OF pack_finite]]) simp
 show ?thesis
   by (rule builds_seq[where f="\<lambda>s. pack_events (snd s)", OF eventPartsL(2) scan valid])
qed

lemma builds_event_tag:
 assumes nz: "\<And>s. P s \<Longrightarrow> pack_events (snd s) \<noteq> []"
     and tag: "\<And>s. P s \<Longrightarrow> hd (pack_events (snd s)) = Inl a"
 shows "builds P (eventCodeL t) (eventNextL t)"
proof -
 have raw: "builds P (eventCodeL t) (\<lambda>s. PairL (outL t [outTag a])
      (storeL t (EventStore (encode_refs (fst s)) (tl (pack_events (snd s))))))"
   unfolding storeL.simps
   by (rule builds_fork, rule builds_const, rule builds_fork, rule builds_const,
       rule builds_fork, rule eventPartsL(1)[unfolded storeL.simps],
       rule builds_right[OF eventConsL[OF nz, unfolded storeL.simps]])
 have eq: "eventNextL t s = PairL (outL t [outTag a])
      (storeL t (EventStore (encode_refs (fst s)) (tl (pack_events (snd s)))))"
   if p: "P s" for s
 proof -
  obtain es where es: "snd s = Inl a#es" using events_tag[OF nz[OF p] tag[OF p]] by blast
  have tail: "tl (pack_events (snd s)) = pack_events es" by (simp add: es)
  show ?thesis by (simp only: tail) (simp add: decisionL_def es del: pack_events.simps)
 qed
 show ?thesis by (rule builds_cong[OF raw, where f=id]) (simp_all add: eq)
qed

lemma builds_event_field:
 assumes valid: "\<And>s. P s \<Longrightarrow> set (pack_events (snd s)) \<subseteq> block_cells t"
     and nz: "\<And>s. P s \<Longrightarrow> pack_events (snd s) \<noteq> []"
     and code: "\<And>s. P s \<Longrightarrow> hd (pack_events (snd s)) = Inr c"
 shows "builds P (eventCodeL t) (eventNextL t)"
proof -
 let ?x = "\<lambda>s. eventFieldL (pack_events (snd s))"
 let ?rs = "\<lambda>s. afterFieldL (pack_events (snd s))"
 let ?start = "\<lambda>s. ScannerStore (encode_refs (fst s)) (?rs s) (?x s)
        (replicate (length (?x s)) ()) (enc_scanner (?x s) (Scan (?x s) lf [] 0 [] 0))"
 have field: "builds P (eventCodeL t) (\<lambda>s. listL (symbolL (ref_chars t)) (?x s))"
   by (rule eventPassL[OF valid])
 have rest: "builds P (eventCodeL t) (\<lambda>s. listL (symbolL (block_cells t)) (?rs s))"
   by (rule eventPassL[OF valid])
 have raw: "builds P (eventCodeL t) (\<lambda>s. PairL (outL t []) (storeL t (?start s)))"
   unfolding storeL.simps(3)
   by (rule builds_fork, rule builds_const, rule builds_fork, rule builds_const,
       rule builds_fork, rule eventPartsL(1), rule builds_fork, rule rest,
       rule builds_fork, rule field, rule builds_fork,
       rule builds_repeated[OF field], rule builds_initial_scanner[OF field])
 have eq: "eventNextL t s = PairL (outL t []) (storeL t (?start s))" if p: "P s" for s
 proof -
  obtain x es where es: "snd s = Inr x#es" using events_field[OF nz[OF p] code[OF p]] by blast
  show ?thesis by (simp add: decisionL_def es eventFieldL_correct afterFieldL_correct
    del: pack_events.simps)
 qed
 show ?thesis by (rule builds_cong[OF raw, where f=id]) (simp_all add: eq)
qed

lemma builds_event_word:
 "builds (\<lambda>s. set (pack_events (snd s)) \<subseteq> block_cells t) (eventCodeL t) (eventNextL t)"
proof (rule builds_test[OF eventPartsL(2)])
 let ?w = "\<lambda>s::eventPairL. pack_events (snd s)"
 let ?e = "symbolL (block_cells t)"
 let ?C = "\<lambda>s. set (?w s) \<subseteq> block_cells t \<and> listL ?e (?w s) \<noteq> NilL"
 have nz: "\<And>s. ?C s \<Longrightarrow> ?w s \<noteq> []" by auto
 show "builds ?C (eventCodeL t) (eventNextL t)"
 proof (rule builds_cases[OF builds_left[OF eventConsL[OF nz, where t=t]]
             pack_finite inj_symbolL[OF pack_finite]])
  fix s assume p: "?C s"
  show "hd (?w s) \<in> block_cells t" using hd_in_set[OF nz[OF p]] p by blast
 next
  fix i assume "i \<in> block_cells t"
  show "builds (\<lambda>s. ?C s \<and> hd (?w s) = i) (eventCodeL t) (eventNextL t)"
  proof (cases i)
   case (Inl a)
   show ?thesis by (rule builds_event_tag[where a=a]) (auto intro: nz simp: Inl)
  next
   case (Inr c)
   show ?thesis by (rule builds_event_field[where c=c]) (auto intro: nz simp: Inr)
  qed
 qed
next
 let ?w = "\<lambda>s::eventPairL. pack_events (snd s)"
 let ?E = "\<lambda>s. set (?w s) \<subseteq> block_cells t \<and> listL (symbolL (block_cells t)) (?w s) = NilL"
 have empty: "snd s = []" if "?E s" for s
 proof -
  have "?w s = []" using that by (cases "?w s") auto
  then show ?thesis by simp
 qed
 have eq: "eventNextL t s = NilL" if p: "?E s" for s
   by (simp add: decisionL_def empty[OF p] del: pack_events.simps)
 show "builds ?E (eventCodeL t) (eventNextL t)"
   by (rule builds_cong[OF builds_nil[where P="?E" and A="eventCodeL t"], where f=id])
      (simp_all only: id_apply eq)
qed

text \<open>The inverse below only reindexes the correctness statement.
The program obtained above operates directly on the packed words.\<close>

fun eventDecodeL :: "storeCM \<Rightarrow> eventPairL" where
 "eventDecodeL (EventStore d w) = (unpack_refs d, unpack_events w)"
| "eventDecodeL _ = ([],[])"

theorem builds_events: "builds (eventDomain t) (storeL t) (decisionL t)"
 by (rule builds_cong[OF builds_event_word[where t=t], where f=eventDecodeL])
    (auto simp: eventDomain_def)

end
