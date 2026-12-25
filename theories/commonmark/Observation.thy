theory Observation
  imports Agreement RTG_Trace.Grammar_Trace
begin

section \<open>Observing the stages of the CommonMark grammar\<close>

text \<open>The CommonMark relation is the meaning of the start symbol of the
  grammar. Its start phrase enters a fixed sequence of nonterminals:
  the line normalization, the block pass, the plan of the page, one round
  for each planned item and the rendering of the packets. Running these
  stages one after the other, with the repetition unrolled, is the same run
  as the evaluation of the start phrase. No rule is added and no value of a
  stage is consulted by a later stage; the stores between the stages are
  only recorded.\<close>

subsection \<open>The stages\<close>

definition page_rank :: "cm_lane loop_rank" where
  "page_rank = Consume (Inl PgPlan)"

definition page_guard :: "(cm_lane,cm_cell) tops \<Rightarrow> bool" where
  "page_guard v = (subheads Inl get_page_cell v PgPlan \<noteq> None)"

definition page_body :: "(cm_lane,cm_cell,scalar) phrase" where
  "page_body = relocate Inl Inl get_page_cell page_step"

definition markdown_stages :: "(md,cm_lane,cm_cell,scalar) stage list" where
  "markdown_stages =
    [Whole NormalizeInput lexical,
     Whole Blocks (relocate block_lane block_cell get_block_cell (bk_stream ;; bk_eof)),
     Whole PagePlan (relocate Inl Inl get_page_cell page_plan),
     Unrolled PageItem page_rank page_guard page_body,
     Whole RenderHTML (relocate Inl Inl get_page_cell page_walk)]"

lemma page_loop:
  "relocate Inl Inl get_page_cell page_pass = Repeat page_rank page_guard page_body"
  by (simp add: page_pass_def page_rank_def page_guard_def page_body_def fun_eq_iff)

lemma derive_follow_cong:
  assumes "\<And>s y t b. derive q s y t b \<longleftrightarrow> derive q' s y t b"
  shows "derive (p ;; q) s y t b \<longleftrightarrow> derive (p ;; q') s y t b"
  by (simp add: assms)

lemma derive_silent_right: "derive (p ;; Silent) s y t b \<longleftrightarrow> derive p s y t b"
  by simp

text \<open>The stages compose to the start phrase, up to the empty phrase at
  the end of the pipeline.\<close>

theorem markdown_staged: "staged markdown markdown_stages"
proof -
  let ?W = "relocate Inl Inl get_page_cell page_walk"
  let ?L = "Repeat page_rank page_guard page_body :: (cm_lane,cm_cell,scalar) phrase"
  have last: "\<And>s y t b. derive (?W ;; Silent) s y t b \<longleftrightarrow> derive ?W s y t b" by simp
  have l2: "\<And>s y t b. derive (?L ;; (?W ;; Silent)) s y t b \<longleftrightarrow> derive (?L ;; ?W) s y t b"
    by (rule derive_follow_cong[OF last])
  have l3: "\<And>s y t b. derive (relocate Inl Inl get_page_cell page_plan ;; (?L ;; (?W ;; Silent))) s y t b \<longleftrightarrow>
      derive (relocate Inl Inl get_page_cell page_plan ;; (?L ;; ?W)) s y t b"
    by (rule derive_follow_cong[OF l2])
  have l4: "\<And>s y t b. derive (relocate block_lane block_cell get_block_cell (bk_stream ;; bk_eof) ;;
        (relocate Inl Inl get_page_cell page_plan ;; (?L ;; (?W ;; Silent)))) s y t b \<longleftrightarrow>
      derive (relocate block_lane block_cell get_block_cell (bk_stream ;; bk_eof) ;;
        (relocate Inl Inl get_page_cell page_plan ;; (?L ;; ?W))) s y t b"
    by (rule derive_follow_cong[OF l3])
  have l5: "\<And>s y t b. derive (lexical ;; (relocate block_lane block_cell get_block_cell (bk_stream ;; bk_eof) ;;
        (relocate Inl Inl get_page_cell page_plan ;; (?L ;; (?W ;; Silent))))) s y t b \<longleftrightarrow>
      derive (lexical ;; (relocate block_lane block_cell get_block_cell (bk_stream ;; bk_eof) ;;
        (relocate Inl Inl get_page_cell page_plan ;; (?L ;; ?W)))) s y t b"
    by (rule derive_follow_cong[OF l4])
  show ?thesis
    unfolding staged_def markdown_expansion markdown_stages_def
    by (simp add: write_document_def page_loop l5)
qed

subsection \<open>The observed lanes\<close>

text \<open>A view keeps the lanes that the later reading needs: the outline and
  the definitions after the block pass, the next planned item and the
  packets of the output, with the height of the latter, and the lanes of the
  inline scanner and of the block scanner whose contents the logs rebuild.\<close>

abbreviation cm_tree :: cm_lane where "cm_tree \<equiv> Inl PgTree"
abbreviation cm_refs :: cm_lane where "cm_refs \<equiv> Inl PgRefs"
abbreviation cm_plan :: cm_lane where "cm_plan \<equiv> Inl PgPlan"
abbreviation cm_out :: cm_lane where "cm_out \<equiv> Inl PgOut"
abbreviation cm_now :: cm_lane where "cm_now \<equiv> Inl pg_done"
abbreviation cm_tmp :: cm_lane where "cm_tmp \<equiv> Inl (PgField i_tmp)"
abbreviation cm_info :: cm_lane where "cm_info \<equiv> Inr BkInfo"

definition cm_sel :: "cm_lane \<Rightarrow> bool" where
  "cm_sel l \<longleftrightarrow> l = cm_tree \<or> l = cm_now \<or> l = cm_tmp \<or> l = cm_info"

datatype cm_view = CmView
  (vw_tree: "cm_cell list") (vw_refs: "cm_cell list") (vw_next: "cm_cell option")
  (vw_out: "cm_cell list") (vw_out_len: nat)
  (vw_now: "cm_cell list") (vw_tmp: "cm_cell list") (vw_info: "cm_cell list")

definition cm_wa :: "(cm_lane,cm_cell) store \<Rightarrow> cm_view" where
  "cm_wa s = CmView (s cm_tree) (s cm_refs) (peek s cm_plan) (s cm_out) (length (s cm_out))
     (s cm_now) (s cm_tmp) (s cm_info)"

definition cm_w :: "(cm_lane,cm_cell) opt_store \<Rightarrow> cm_view" where
  "cm_w S = CmView (opt_abs S cm_tree) (opt_abs S cm_refs) (peek (opt_abs S) cm_plan)
     (opt_abs S cm_out) (opt_len S cm_out)
     (opt_abs S cm_now) (opt_abs S cm_tmp) (opt_abs S cm_info)"

interpretation cm_observer: observer cm_wa cm_w
  by standard (simp add: cm_w_def cm_wa_def opt_len_eq)

subsection \<open>The traced run\<close>

type_synonym cm_log = "(cm_lane,cm_cell) lane_event"
type_synonym cm_visit = "(md,cm_view,scalar + cm_log) visit"

definition run_observed :: "source \<Rightarrow> (html \<times> cm_visit list) option" where
  "run_observed xs = trace_logged cm_w cm_sel markdown_stages markdown xs"

text \<open>The executable equation does not mention the grammar: the run needs
  only its multiplier, its input lane and the code of its input symbols.\<close>

lemma run_observed_code [code]:
  "run_observed xs =
    (case (case trace_pipeline (cm_factor * (length xs + 1) - 2) cm_w
        (map (instrument_stage cm_sel) markdown_stages) (opt_of_lanes [(Inr BkLine, map raw_char xs)]) of
       None \<Rightarrow> None | Some (y, _, _, vs) \<Rightarrow> Some (y, vs)) of
     None \<Rightarrow> None | Some (y, vs) \<Rightarrow> Some (output_part y, vs))"
  unfolding run_observed_def trace_logged_def trace_run_def trace_cap_def trace_start_def
  by (simp only: markdown_def grammar.sel)

text \<open>A valid run is a derivation of the logged stages, in which every
  stage and every round of the page loop shows the store before it, the
  store after it and what it wrote. Its output, with the log removed, is
  the HTML.\<close>

definition valid_run :: "source \<Rightarrow> html \<Rightarrow> cm_visit list \<Rightarrow> bool" where
  "valid_run xs ys vs \<longleftrightarrow> (\<exists>y' t b.
     pipeline_rel cm_wa (map (instrument_stage cm_sel) markdown_stages) (input_attributes markdown xs)
       y' t b vs \<and> output_part y' = ys)"

theorem run_observed_sound:
  assumes "run_observed xs = Some (ys, vs)"
  shows "valid_run xs ys vs" and "commonmark xs ys"
proof -
  from cm_observer.trace_logged_sound[OF markdown_well_formed markdown_staged assms[unfolded run_observed_def]]
  show "valid_run xs ys vs" and "commonmark xs ys"
    unfolding valid_run_def commonmark_def by blast+
qed

theorem run_observed_complete:
  assumes "commonmark xs ys"
  shows "\<exists>vs. run_observed xs = Some (ys, vs)"
  unfolding run_observed_def
  by (rule cm_observer.trace_logged_complete[OF markdown_certified markdown_staged])
    (use assms in \<open>simp add: commonmark_def\<close>)

theorem run_observed_iff:
  "run_observed xs = Some (ys, vs) \<longleftrightarrow> valid_run xs ys vs"
proof
  assume "run_observed xs = Some (ys, vs)"
  then show "valid_run xs ys vs" by (rule run_observed_sound)
next
  assume "valid_run xs ys vs"
  then obtain y' t b where rel: "pipeline_rel cm_wa (map (instrument_stage cm_sel) markdown_stages)
      (input_attributes markdown xs) y' t b vs" and ys: "output_part y' = ys"
    unfolding valid_run_def by blast
  from pipeline_rel_derive[OF rel] have "derive (instrument cm_sel (pipeline markdown_stages))
      (input_attributes markdown xs) y' t b" by (simp add: pipeline_instrument)
  from instrument_sound[OF this] markdown_staged
  have d: "derive (start_phrase markdown) (input_attributes markdown xs) ys t b"
    unfolding staged_def ys by simp
  from cm_observer.trace_run_complete[OF markdown_certified d rel]
  show "run_observed xs = Some (ys, vs)"
    unfolding run_observed_def trace_logged_def using ys by simp
qed

theorem valid_run_unique:
  assumes "valid_run xs ys vs" and "valid_run xs ys' vs'"
  shows "ys = ys'" and "vs = vs'"
proof -
  from assms have "run_observed xs = Some (ys, vs)" "run_observed xs = Some (ys', vs')"
    using run_observed_iff by blast+
  then show "ys = ys'" "vs = vs'" by simp_all
qed

theorem commonmark_valid_run: "commonmark xs ys \<longleftrightarrow> (\<exists>vs. valid_run xs ys vs)"
  using run_observed_sound run_observed_complete run_observed_iff by blast

theorem run_observed_convert: "\<exists>vs. run_observed xs = Some (convert xs, vs)"
  using run_observed_complete commonmark_convert by blast

text \<open>Every observed step carries the log of its own derivation. Replaying
  the pushes and removals of a selected lane on that lane before the step
  gives the lane after it.\<close>

theorem valid_run_replay:
  assumes "valid_run xs ys vs" and "v \<in> set vs"
  shows "replay_lane cm_now (log_part (visit_out v)) (vw_now (visit_from v)) = Some (vw_now (visit_to v))"
    and "replay_lane cm_tmp (log_part (visit_out v)) (vw_tmp (visit_from v)) = Some (vw_tmp (visit_to v))"
    and "replay_lane cm_info (log_part (visit_out v)) (vw_info (visit_from v)) = Some (vw_info (visit_to v))"
    and "replay_lane cm_tree (log_part (visit_out v)) (vw_tree (visit_from v)) = Some (vw_tree (visit_to v))"
proof -
  from assms(1) obtain y' t b where rel: "pipeline_rel cm_wa (map (instrument_stage cm_sel) markdown_stages)
      (input_attributes markdown xs) y' t b vs" unfolding valid_run_def by blast
  from logged_pipeline_replay[OF rel] assms(2) obtain s0 s1 where
      fr: "cm_wa s0 = visit_from v" and tt: "cm_wa s1 = visit_to v"
    and rep: "\<forall>i. cm_sel i \<longrightarrow> replay_lane i (log_part (visit_out v)) (s0 i) = Some (s1 i)" by blast
  have sels: "cm_sel cm_now" "cm_sel cm_tmp" "cm_sel cm_info" "cm_sel cm_tree"
    by (simp_all add: cm_sel_def)
  show "replay_lane cm_now (log_part (visit_out v)) (vw_now (visit_from v)) = Some (vw_now (visit_to v))"
    using rep sels by (simp add: fr[symmetric] tt[symmetric] cm_wa_def)
  show "replay_lane cm_tmp (log_part (visit_out v)) (vw_tmp (visit_from v)) = Some (vw_tmp (visit_to v))"
    using rep sels by (simp add: fr[symmetric] tt[symmetric] cm_wa_def)
  show "replay_lane cm_info (log_part (visit_out v)) (vw_info (visit_from v)) = Some (vw_info (visit_to v))"
    using rep sels by (simp add: fr[symmetric] tt[symmetric] cm_wa_def)
  show "replay_lane cm_tree (log_part (visit_out v)) (vw_tree (visit_from v)) = Some (vw_tree (visit_to v))"
    using rep sels by (simp add: fr[symmetric] tt[symmetric] cm_wa_def)
qed

section \<open>The document read from the observations\<close>

text \<open>A document is not a second parse of the source. It is read from
  what the grammar left behind: the beams of the outline, the definition
  tape, and for each planned field the packets that the page pass pushed
  for it, with the images' descriptions taken from the finished pieces just
  before the scanner replaces them by their plain text, and the info
  strings taken from the block scanner just before it keeps their first
  word. These last readings are replays of the logs.\<close>

subsection \<open>Cells and symbols\<close>

fun cell_beam :: "cm_cell \<Rightarrow> beam" where "cell_beam c = pg_beam (get_page_cell c)"
fun cell_symbol :: "cm_cell \<Rightarrow> unit symbol" where "cell_symbol c = pg_get (get_page_cell c)"
fun cell_ref :: "cm_cell \<Rightarrow> ref_symbol" where "cell_ref c = unref (cell_symbol c)"

fun cell_tokens :: "cm_cell \<Rightarrow> unit symbol list" where
  "cell_tokens (Inl (PgInner (IStack (BP (DoneCell a))))) = normal_part a"
| "cell_tokens _ = []"

fun is_image_close :: "cm_cell \<Rightarrow> bool" where
  "is_image_close (Inl (PgInner (IStack (BP (DoneCell (Normal (Mark ImageClose))))))) = True"
| "is_image_close _ = False"

fun is_class_open :: "cm_cell \<Rightarrow> bool" where
  "is_class_open (Inl (PgBeam (BPrint (Mark ClassOpen)))) = True"
| "is_class_open _ = False"

fun starts_field :: "cm_cell option \<Rightarrow> bool" where
  "starts_field (Some (Inl (PgWord PBegin))) = True"
| "starts_field _ = False"

subsection \<open>Replaying the logs\<close>

text \<open>The finished pieces of the inline scanner are rebuilt from the log of
  a round. Whenever the closing mark of an image is written to the output
  lane of the scanner, the pieces at that moment are the description of the
  image, before the scanner keeps only its plain text. The normal events
  of these pieces are collected, oldest image first.\<close>

text \<open>The scanner writes one raw HTML lexeme at a time to @{term cm_tmp}
  before draining it. The first write of an image batch is its closing mark;
  a mark copied into a link later is not another image. Only an entire batch of dual verbatim/glyph cells is
  such a lexeme; re-wrapping a link starts with a mark. Record the widths
  before the normal projection erases the boundaries between adjacent tags
  and line breaks. An image takes the most recent widths for its own raw
  cells; inner images have already projected those cells to glyphs.\<close>

type_synonym observed_word = "unit symbol list \<times> nat list"
type_synonym field_trace = "observed_word \<times> observed_word list"
type_synonym snapshot_state = "cm_cell list \<times> nat option \<times> nat list \<times> observed_word list"

fun raw_piece :: "cm_cell \<Rightarrow> bool" where
  "raw_piece (Inl (PgInner (IStack (BP (DoneCell (Dual (Verbatim _) (Glyph _))))))) = True"
| "raw_piece _ = False"

fun image_widths :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<times> nat list" where
  "image_widths n [] acc = (acc, [])"
| "image_widths n (w # ws) acc =
     (if n = 0 then (acc, w # ws) else image_widths (n - w) ws (w # acc))"

fun scan_snapshots :: "cm_log \<Rightarrow> snapshot_state \<Rightarrow> snapshot_state" where
  "scan_snapshots (Wrote l c) (now, count, ws, ss) =
    (if l = cm_now then (c # now, count, ws, ss)
     else if l \<noteq> cm_tmp then (now, count, ws, ss)
     else if count = Some 0 \<and> is_image_close c then
       (case image_widths (length (filter raw_piece now)) ws [] of
          (inside, rest) \<Rightarrow> (now, None, rest, (concat (map cell_tokens now), inside) # ss))
     else (now, if raw_piece c then map_option Suc count else None, ws, ss))"
| "scan_snapshots (Dropped l c) (now, count, ws, ss) =
    (if l = cm_now then (tl now, count, ws, ss)
     else if l = cm_tmp then (now, Some 0, (case count of Some n \<Rightarrow> if n = 0 then ws else n # ws | None \<Rightarrow> ws), ss)
     else (now, count, ws, ss))"

text \<open>The packets of a round are the cells that it pushed on the output
  lane, oldest first.\<close>

definition round_packets :: "cm_visit \<Rightarrow> unit symbol list" where
  "round_packets v = rev (map cell_symbol
     (take (vw_out_len (visit_to v) - vw_out_len (visit_from v)) (vw_out (visit_to v))))"

definition round_field :: "cm_visit \<Rightarrow> field_trace" where
  "round_field v = (case fold scan_snapshots (log_part (visit_out v))
      (vw_now (visit_from v), Some 0, [], []) of
    (_, _, ws, ss) \<Rightarrow> ((round_packets v, rev ws), rev ss))"

text \<open>The block scanner pushes the beams on the outline lane. When it writes
  the opening of a class, the decoded info string is complete on its info
  lane. The info string is attached to that beam.\<close>

fun scan_outline :: "cm_log \<Rightarrow> cm_cell list \<times> (cm_cell \<times> source option) list \<Rightarrow>
    cm_cell list \<times> (cm_cell \<times> source option) list" where
  "scan_outline (Wrote l c) (info, tree) =
    (if l = cm_info then (c # info, tree)
     else if l = cm_tree then (info, (c, if is_class_open c then Some (map raw_value info) else None) # tree)
     else (info, tree))"
| "scan_outline (Dropped l c) (info, tree) =
    (if l = cm_info then (tl info, tree) else if l = cm_tree then (info, tl tree) else (info, tree))"

definition visit_outline :: "cm_visit \<Rightarrow> (beam \<times> source option) list" where
  "visit_outline v = rev (map (\<lambda>(c, i). (cell_beam c, i))
     (snd (fold scan_outline (log_part (visit_out v)) (vw_info (visit_from v),
        map (\<lambda>c. (c, None)) (vw_tree (visit_from v))))))"

definition visit_tape :: "cm_visit \<Rightarrow> ref_symbol list" where
  "visit_tape v = rev (map cell_ref (vw_refs (visit_to v)))"

datatype observation = Observation
  (ob_outline: "(beam \<times> source option) list") (ob_tape: "ref_symbol list")
  (ob_fields: "field_trace list")

fun obs_step :: "cm_visit \<Rightarrow> cm_visit option \<times> field_trace list \<Rightarrow>
    cm_visit option \<times> field_trace list" where
  "obs_step v (b, fs) =
    (if visit_rule v = Blocks then (case b of None \<Rightarrow> (Some v, fs) | Some _ \<Rightarrow> (b, fs))
     else if visit_rule v = PageItem \<and> starts_field (vw_next (visit_from v))
     then (b, round_field v # fs)
     else (b, fs))"

text \<open>The observation uses the block pass once and every round of the page
  loop that starts a field.\<close>

definition observation_of :: "cm_visit list \<Rightarrow> observation" where
  "observation_of vs =
    (case fold obs_step vs (None, []) of
       (Some b, fs) \<Rightarrow> Observation (visit_outline b) (visit_tape b) (rev fs)
     | (None, fs) \<Rightarrow> Observation [] [] (rev fs))"

subsection \<open>The definition tape\<close>

fun tape_step :: "ref_symbol \<Rightarrow> source \<times> source \<times> source \<times> references \<Rightarrow>
    source \<times> source \<times> source \<times> references" where
  "tape_step (KeyChar c) (k, d, t, acc) = (c # k, d, t, acc)"
| "tape_step KeyEnd (k, d, t, acc) = (k, d, t, acc)"
| "tape_step (DestChar c) (k, d, t, acc) = (k, c # d, t, acc)"
| "tape_step (TitleChar c) (k, d, t, acc) = (k, d, c # t, acc)"
| "tape_step RefEnd (k, d, t, acc) =
    ([], [], [], (rev k, Target (rev d) (if t = [] then None else Some (rev t))) # acc)"

definition tape_refs :: "ref_symbol list \<Rightarrow> references" where
  "tape_refs tape = rev (snd (snd (snd (fold tape_step tape ([], [], [], [])))))"

fun ref_first :: "source \<Rightarrow> references \<Rightarrow> target" where
  "ref_first key [] = Target [] None"
| "ref_first key ((k, t) # rs) = (if k = key then t else ref_first key rs)"

subsection \<open>Inlines from the packets of a field\<close>

text \<open>The packets are events of the formal serialization and the three
  symbols of a definition reference. They are read left to right with a
  stack of the constructs that are open. Text, raw text and line breaks
  are collected before they are attached. A link or an image first
  collects the destination, or the label of its definition, and its title.\<close>

datatype head = Head (h_url: source) (h_key: source) (h_cited: bool) (h_alt: source)
  (h_title: "source option")

definition empty_head :: head where "empty_head = Head [] [] False [] None"
definition set_url :: "source \<Rightarrow> head \<Rightarrow> head" where
  "set_url u h = Head u (h_key h) (h_cited h) (h_alt h) (h_title h)"
definition set_key :: "source \<Rightarrow> head \<Rightarrow> head" where
  "set_key k h = Head (h_url h) k (h_cited h) (h_alt h) (h_title h)"
definition set_cited :: "bool \<Rightarrow> head \<Rightarrow> head" where
  "set_cited c h = Head (h_url h) (h_key h) c (h_alt h) (h_title h)"
definition set_alt :: "source \<Rightarrow> head \<Rightarrow> head" where
  "set_alt a h = Head (h_url h) (h_key h) (h_cited h) a (h_title h)"
definition set_title :: "source option \<Rightarrow> head \<Rightarrow> head" where
  "set_title t h = Head (h_url h) (h_key h) (h_cited h) (h_alt h) t"

definition title_push :: "scalar \<Rightarrow> head \<Rightarrow> head" where
  "title_push c h = (case h_title h of None \<Rightarrow> h | Some t \<Rightarrow> set_title (Some (c # t)) h)"

definition head_target :: "references \<Rightarrow> head \<Rightarrow> target" where
  "head_target rs h = (if h_cited h then ref_first (h_key h) rs
     else Target (rev (h_url h)) (map_option rev (h_title h)))"

definition alt_children :: "head \<Rightarrow> inline list" where
  "alt_children h = (if h_alt h = [] then [] else [Text (rev (h_alt h))])"

datatype ifr = FRoot "inline list" | FEm "inline list" | FStrong "inline list" | FCode source
  | FLinkHead head | FLink target "inline list" | FImgHead head | FAlt head | FImgTail head

datatype pend = PNone | PText source | PRaw source

datatype dstate = DState "ifr list" pend bool

fun add_inline :: "inline \<Rightarrow> ifr list \<Rightarrow> ifr list" where
  "add_inline x (FRoot cs # r) = FRoot (x # cs) # r"
| "add_inline x (FEm cs # r) = FEm (x # cs) # r"
| "add_inline x (FStrong cs # r) = FStrong (x # cs) # r"
| "add_inline x (FLink t cs # r) = FLink t (x # cs) # r"
| "add_inline x r = r"

lemma length_add_inline [simp]: "length (add_inline x stk) = length stk"
  by (cases x; cases stk; simp; case_tac a; simp)

fun flush_pend :: "dstate \<Rightarrow> dstate" where
  "flush_pend (DState stk PNone b) = DState stk PNone b"
| "flush_pend (DState stk (PText cs) b) = DState (add_inline (Text (rev cs)) stk) PNone b"
| "flush_pend (DState stk (PRaw cs) b) =
    DState (add_inline (if cs = [scalar_of 10] then SoftBreak else RawInline (rev cs)) stk) PNone b"

fun glyph :: "scalar \<Rightarrow> dstate \<Rightarrow> dstate" where
  "glyph c (DState (FCode s # r) p b) = DState (FCode (c # s) # r) p False"
| "glyph c (DState (FAlt h # r) p b) = DState (FAlt (set_alt (c # h_alt h) h) # r) p False"
| "glyph c (DState (FLinkHead h # r) p b) = DState (FLinkHead (title_push c h) # r) p False"
| "glyph c (DState (FImgTail h # r) p b) = DState (FImgTail (title_push c h) # r) p False"
| "glyph c (DState stk (PText cs) b) = DState stk (PText (c # cs)) False"
| "glyph c st = (case flush_pend st of DState stk _ _ \<Rightarrow> DState stk (PText [c]) False)"

fun verb :: "scalar \<Rightarrow> dstate \<Rightarrow> dstate" where
  "verb c (DState (FCode s # r) p b) = DState (FCode s # r) p False"
| "verb c (DState (FAlt h # r) p b) = DState (FAlt (set_alt (c # h_alt h) h) # r) p False"
| "verb c (DState (FLinkHead h # r) p b) = DState (FLinkHead h # r) p False"
| "verb c (DState (FImgHead h # r) p b) = DState (FImgHead h # r) p False"
| "verb c (DState (FImgTail h # r) p b) = DState (FImgTail h # r) p False"
| "verb c (DState stk p brk) =
    (if brk \<and> point c = 10 then DState stk p False
     else (case p of PRaw cs \<Rightarrow> DState stk (PRaw (c # cs)) False
       | _ \<Rightarrow> (case flush_pend (DState stk p brk) of DState stk' _ _ \<Rightarrow> DState stk' (PRaw [c]) False)))"

fun urlchar :: "scalar \<Rightarrow> dstate \<Rightarrow> dstate" where
  "urlchar c (DState (FLinkHead h # r) p b) = DState (FLinkHead (set_url (c # h_url h) h) # r) p False"
| "urlchar c (DState (FImgHead h # r) p b) = DState (FImgHead (set_url (c # h_url h) h) # r) p False"
| "urlchar c (DState stk p b) = DState stk p False"

fun refsym :: "ref_symbol \<Rightarrow> dstate \<Rightarrow> dstate" where
  "refsym (KeyChar c) (DState (FLinkHead h # r) p b) =
    DState (FLinkHead (set_key (c # h_key h) h) # r) p False"
| "refsym (KeyChar c) (DState (FImgHead h # r) p b) =
    DState (FImgHead (set_key (c # h_key h) h) # r) p False"
| "refsym KeyEnd (DState (FLinkHead h # r) p b) = DState (FLinkHead (set_cited True h) # r) p False"
| "refsym KeyEnd (DState (FImgHead h # r) p b) = DState (FImgHead (set_cited True h) # r) p False"
| "refsym x (DState stk p b) = DState stk p False"

fun read_mark :: "references \<Rightarrow> tag \<Rightarrow> dstate \<Rightarrow> dstate" where
  "read_mark rs EmOpen st = (case flush_pend st of DState stk _ _ \<Rightarrow> DState (FEm [] # stk) PNone False)"
| "read_mark rs EmClose st = (case flush_pend st of
     DState (FEm cs # r) _ _ \<Rightarrow> DState (add_inline (Emphasis (rev cs)) r) PNone False
   | DState stk _ _ \<Rightarrow> DState stk PNone False)"
| "read_mark rs StrongOpen st = (case flush_pend st of DState stk _ _ \<Rightarrow> DState (FStrong [] # stk) PNone False)"
| "read_mark rs StrongClose st = (case flush_pend st of
     DState (FStrong cs # r) _ _ \<Rightarrow> DState (add_inline (Strong (rev cs)) r) PNone False
   | DState stk _ _ \<Rightarrow> DState stk PNone False)"
| "read_mark rs CodeOpen st = (case flush_pend st of DState stk _ _ \<Rightarrow> DState (FCode [] # stk) PNone False)"
| "read_mark rs CodeClose st = (case st of
     DState (FCode s # r) p _ \<Rightarrow> DState (add_inline (CodeSpan (rev s)) r) p False
   | DState stk p _ \<Rightarrow> DState stk p False)"
| "read_mark rs LinkOpen st = (case flush_pend st of DState stk _ _ \<Rightarrow> DState (FLinkHead empty_head # stk) PNone False)"
| "read_mark rs ImageOpen st = (case flush_pend st of DState stk _ _ \<Rightarrow> DState (FImgHead empty_head # stk) PNone False)"
| "read_mark rs AltOpen st = (case st of
     DState (FImgHead h # r) p _ \<Rightarrow> DState (FAlt h # r) p False
   | DState stk p _ \<Rightarrow> DState stk p False)"
| "read_mark rs TitleOpen st = (case st of
     DState (FLinkHead h # r) p _ \<Rightarrow> DState (FLinkHead (set_title (Some []) h) # r) p False
   | DState (FImgTail h # r) p _ \<Rightarrow> DState (FImgTail (set_title (Some []) h) # r) p False
   | DState stk p _ \<Rightarrow> DState stk p False)"
| "read_mark rs AttrClose st = (case st of
     DState (FAlt h # r) p _ \<Rightarrow> DState (FImgTail h # r) p False
   | DState stk p _ \<Rightarrow> DState stk p False)"
| "read_mark rs TagEnd st = (case st of
     DState (FLinkHead h # r) p _ \<Rightarrow> DState (FLink (head_target rs h) [] # r) p False
   | DState stk p _ \<Rightarrow> DState stk p False)"
| "read_mark rs AnchorClose st = (case flush_pend st of
     DState (FLink t cs # r) _ _ \<Rightarrow> DState (add_inline (Link t (rev cs)) r) PNone False
   | DState stk _ _ \<Rightarrow> DState stk PNone False)"
| "read_mark rs ImageClose st = (case st of
     DState (FImgTail h # r) p _ \<Rightarrow> DState (add_inline (Image (head_target rs h) (alt_children h)) r) p False
   | DState (FAlt h # r) p _ \<Rightarrow> DState (add_inline (Image (head_target rs h) (alt_children h)) r) p False
   | DState stk p _ \<Rightarrow> DState stk p False)"
| "read_mark rs BreakTag st = (case flush_pend st of DState stk _ _ \<Rightarrow> DState (add_inline HardBreak stk) PNone True)"
| "read_mark rs t (DState stk p b) = DState stk p False"

fun dstep :: "references \<Rightarrow> unit symbol \<Rightarrow> dstate \<Rightarrow> dstate" where
  "dstep rs (Inl (Glyph c)) st = glyph c st"
| "dstep rs (Inl (Verbatim c)) st = verb c st"
| "dstep rs (Inl (UrlChar c)) st = urlchar c st"
| "dstep rs (Inl FreshLine) st = st"
| "dstep rs (Inl (Mark t)) st = read_mark rs t st"
| "dstep rs (Inr (Inl r)) st = refsym r st"
| "dstep rs (Inr (Inr u)) st = st"

definition frame_inline :: "ifr \<Rightarrow> inline option" where
  "frame_inline f = (case f of
      FEm cs \<Rightarrow> Some (Emphasis (rev cs)) | FStrong cs \<Rightarrow> Some (Strong (rev cs))
    | FCode s \<Rightarrow> Some (CodeSpan (rev s)) | FLink t cs \<Rightarrow> Some (Link t (rev cs))
    | _ \<Rightarrow> None)"

function (sequential) close_frames :: "ifr list \<Rightarrow> inline list" where
  "close_frames [] = []"
| "close_frames [FRoot cs] = rev cs"
| "close_frames [f] = []"
| "close_frames (f # g # r) = close_frames (case frame_inline f of None \<Rightarrow> g # r | Some x \<Rightarrow> add_inline x (g # r))"
  by pat_completeness auto
termination
  by (relation "measure length") (auto split: option.splits)

text \<open>Only pending verbatim text consumes a width. A newline outside a
  lexeme is a soft break; a newline inside a raw tag remains part of it.\<close>

fun observed_step :: "references \<Rightarrow> unit symbol \<Rightarrow> dstate \<times> nat list \<Rightarrow> dstate \<times> nat list" where
  "observed_step rs t (s, ws) = (let u = dstep rs t s in
    case (t, u) of (Inl (Verbatim c), DState _ (PRaw cs) _) \<Rightarrow>
      (if cs = [scalar_of 10] then (flush_pend u, ws)
       else case ws of n # more \<Rightarrow> (if 1 < n then (u, (n - 1) # more) else (flush_pend u, more))
          | [] \<Rightarrow> (flush_pend u, []))
    | _ \<Rightarrow> (u, ws))"

definition decode_stream :: "references \<Rightarrow> observed_word \<Rightarrow> inline list" where
  "decode_stream rs word = (case flush_pend (fst (fold (observed_step rs) (fst word)
      (DState [FRoot []] PNone False, snd word))) of DState stk _ _ \<Rightarrow> close_frames stk)"

subsection \<open>The descriptions of images\<close>

text \<open>In the packets of a field an image carries only the plain text of its
  description. The pieces that the scanner had when it closed the image
  describe it fully. The images are closed in the order of their closing
  brackets, so that the description of an image follows those of the images
  inside it. Reading the descriptions in that order, each one takes as the
  contents of its own images the latest ones that are still unclaimed.\<close>

primrec images_in :: "inline \<Rightarrow> nat" and images_in_list :: "inline list \<Rightarrow> nat" where
  "images_in (Text s) = 0"
| "images_in SoftBreak = 0"
| "images_in HardBreak = 0"
| "images_in (CodeSpan s) = 0"
| "images_in (RawInline s) = 0"
| "images_in (Emphasis xs) = images_in_list xs"
| "images_in (Strong xs) = images_in_list xs"
| "images_in (Link t xs) = images_in_list xs"
| "images_in (Image t xs) = 1"
| "images_in_list [] = 0"
| "images_in_list (x # xs) = images_in x + images_in_list xs"

primrec fill_images :: "inline \<Rightarrow> inline list list \<Rightarrow> inline \<times> inline list list"
  and fill_images_list :: "inline list \<Rightarrow> inline list list \<Rightarrow> inline list \<times> inline list list" where
  "fill_images (Text s) cs = (Text s, cs)"
| "fill_images SoftBreak cs = (SoftBreak, cs)"
| "fill_images HardBreak cs = (HardBreak, cs)"
| "fill_images (CodeSpan s) cs = (CodeSpan s, cs)"
| "fill_images (RawInline s) cs = (RawInline s, cs)"
| "fill_images (Emphasis xs) cs = (case fill_images_list xs cs of (ys, cs') \<Rightarrow> (Emphasis ys, cs'))"
| "fill_images (Strong xs) cs = (case fill_images_list xs cs of (ys, cs') \<Rightarrow> (Strong ys, cs'))"
| "fill_images (Link t xs) cs = (case fill_images_list xs cs of (ys, cs') \<Rightarrow> (Link t ys, cs'))"
| "fill_images (Image t xs) cs = (case cs of [] \<Rightarrow> (Image t xs, []) | c # cs' \<Rightarrow> (Image t c, cs'))"
| "fill_images_list [] cs = ([], cs)"
| "fill_images_list (x # xs) cs =
    (case fill_images x cs of (y, cs1) \<Rightarrow> (case fill_images_list xs cs1 of (ys, cs2) \<Rightarrow> (y # ys, cs2)))"

definition resolve_snapshot :: "references \<Rightarrow> observed_word \<Rightarrow> inline list list \<Rightarrow> inline list list" where
  "resolve_snapshot rs snap st =
    (let body = decode_stream rs snap; c = images_in_list body
     in fst (fill_images_list body (rev (take c st))) # drop c st)"

definition resolve_images :: "references \<Rightarrow> observed_word list \<Rightarrow> observed_word \<Rightarrow> inline list" where
  "resolve_images rs snaps toks =
    fst (fill_images_list (decode_stream rs toks) (rev (fold (resolve_snapshot rs) snaps [])))"

subsection \<open>Blocks from the beams\<close>

text \<open>The beams are read left to right with a stack of the containers that
  are open. A paragraph or a heading takes the next field. The events that
  the scanner prints for a break, a code block or a raw block are read by
  a small machine that is reset by any other beam.\<close>

datatype bkind = KRoot | KQuote | KItem | KList "nat option"
datatype bframe = BFrame bkind "inline list block list" "inline list block list list"

datatype leaf_st = LIdle | LFresh | LHr | LCodeHead | LClass "source option" source
  | LClassEnd "source option" source | LBody source source | LCodeEnd source source | LRaw source

datatype bstate = BState "bframe list" leaf_st "field_trace list"

fun add_block :: "inline list block \<Rightarrow> bframe list \<Rightarrow> bframe list" where
  "add_block b [] = []"
| "add_block b (BFrame (KList st) bs its # r) = BFrame (KList st) bs its # r"
| "add_block b (BFrame k bs its # r) = BFrame k (b # bs) its # r"

fun add_item :: "inline list block list \<Rightarrow> bframe list \<Rightarrow> bframe list" where
  "add_item its' (BFrame (KList st) bs its # r) = BFrame (KList st) bs (its' # its) # r"
| "add_item its' r = r"

fun emit_block :: "inline list block \<Rightarrow> bstate \<Rightarrow> bstate" where
  "emit_block b (BState stk ls fs) = BState (add_block b stk) LIdle fs"

fun leaf_event :: "event \<times> source option \<Rightarrow> bstate \<Rightarrow> bstate" where
  "leaf_event (e, i) (BState stk LIdle fs) =
    BState stk (case e of FreshLine \<Rightarrow> LFresh | _ \<Rightarrow> LIdle) fs"
| "leaf_event (e, i) (BState stk LFresh fs) =
    (case e of
       Mark Hr \<Rightarrow> BState stk LHr fs
     | Mark CodeBlockOpen \<Rightarrow> BState stk LCodeHead fs
     | Verbatim c \<Rightarrow> BState stk (LRaw [c]) fs
     | FreshLine \<Rightarrow> emit_block (RawBlock []) (BState stk LFresh fs)
     | _ \<Rightarrow> BState stk LIdle fs)"
| "leaf_event (e, i) (BState stk LHr fs) =
    (case e of Verbatim c \<Rightarrow> emit_block ThematicBreak (BState stk LHr fs) | _ \<Rightarrow> BState stk LIdle fs)"
| "leaf_event (e, i) (BState stk LCodeHead fs) =
    (case e of
       Mark ClassOpen \<Rightarrow> BState stk (LClass i []) fs
     | Mark TagEnd \<Rightarrow> BState stk (LBody [] []) fs
     | _ \<Rightarrow> BState stk LIdle fs)"
| "leaf_event (e, i) (BState stk (LClass io w) fs) =
    (case e of
       Glyph c \<Rightarrow> BState stk (LClass io (c # w)) fs
     | Mark AttrClose \<Rightarrow> BState stk (LClassEnd io w) fs
     | _ \<Rightarrow> BState stk LIdle fs)"
| "leaf_event (e, i) (BState stk (LClassEnd io w) fs) =
    (case e of
       Mark TagEnd \<Rightarrow> BState stk (LBody (case io of Some info \<Rightarrow> info | None \<Rightarrow> rev w) []) fs
     | _ \<Rightarrow> BState stk LIdle fs)"
| "leaf_event (e, i) (BState stk (LBody info b) fs) =
    (case e of
       Glyph c \<Rightarrow> BState stk (LBody info (c # b)) fs
     | Mark CodeBlockClose \<Rightarrow> BState stk (LCodeEnd info b) fs
     | _ \<Rightarrow> BState stk LIdle fs)"
| "leaf_event (e, i) (BState stk (LCodeEnd info b) fs) =
    (case e of Verbatim c \<Rightarrow> emit_block (CodeBlock info (rev b)) (BState stk LIdle fs) | _ \<Rightarrow> BState stk LIdle fs)"
| "leaf_event (e, i) (BState stk (LRaw w) fs) =
    (case e of
       Verbatim c \<Rightarrow> BState stk (LRaw (c # w)) fs
     | FreshLine \<Rightarrow> emit_block (RawBlock (rev w)) (BState stk (LRaw w) fs)
     | _ \<Rightarrow> BState stk LIdle fs)"

fun with_field :: "references \<Rightarrow> (inline list \<Rightarrow> inline list block) \<Rightarrow> bstate \<Rightarrow> bstate" where
  "with_field rs mk (BState stk ls (f # fs)) =
    BState (add_block (mk (resolve_images rs (snd f) (fst f))) stk) LIdle fs"
| "with_field rs mk (BState stk ls []) = BState (add_block (mk []) stk) LIdle []"

fun push_frame :: "bkind \<Rightarrow> bstate \<Rightarrow> bstate" where
  "push_frame k (BState stk ls fs) = BState (BFrame k [] [] # stk) LIdle fs"

fun pop_quote :: "bstate \<Rightarrow> bstate" where
  "pop_quote (BState (BFrame KQuote bs its # r) ls fs) = BState (add_block (BlockQuote (rev bs)) r) LIdle fs"
| "pop_quote (BState stk ls fs) = BState stk LIdle fs"

fun pop_item :: "bstate \<Rightarrow> bstate" where
  "pop_item (BState (BFrame KItem bs its # r) ls fs) = BState (add_item (rev bs) r) LIdle fs"
| "pop_item (BState stk ls fs) = BState stk LIdle fs"

fun pop_list :: "bool \<Rightarrow> bstate \<Rightarrow> bstate" where
  "pop_list tight (BState (BFrame (KList st) bs its # r) ls fs) =
    BState (add_block (ListBlock st tight (rev its)) r) LIdle fs"
| "pop_list tight (BState stk ls fs) = BState stk LIdle fs"

fun reset_leaf :: "bstate \<Rightarrow> bstate" where
  "reset_leaf (BState stk ls fs) = BState stk LIdle fs"

fun bstep :: "references \<Rightarrow> beam \<times> source option \<Rightarrow> bstate \<Rightarrow> bstate" where
  "bstep rs (BPrint e, i) st = leaf_event (e, i) st"
| "bstep rs (BSource c, i) st = reset_leaf st"
| "bstep rs (BParaStart, i) st = reset_leaf st"
| "bstep rs (BParaEnd, i) st = with_field rs Paragraph st"
| "bstep rs (BHeadStart h, i) st = reset_leaf st"
| "bstep rs (BHeadEnd h, i) st = with_field rs (Heading (point h)) st"
| "bstep rs (BQuoteStart, i) st = push_frame KQuote st"
| "bstep rs (BQuoteEnd, i) st = pop_quote st"
| "bstep rs (BItemStart, i) st = push_frame KItem st"
| "bstep rs (BItemEnd, i) st = pop_item st"
| "bstep rs (BListStart st0, i) st = push_frame (KList (map_option dec_num st0)) st"
| "bstep rs (BListEnd ord tight, i) st = pop_list tight st"

definition close_bframe :: "bframe \<Rightarrow> bframe list \<Rightarrow> bframe list" where
  "close_bframe f r = (case f of
      BFrame KQuote bs its \<Rightarrow> add_block (BlockQuote (rev bs)) r
    | BFrame KItem bs its \<Rightarrow> add_item (rev bs) r
    | BFrame (KList st) bs its \<Rightarrow> add_block (ListBlock st True (rev its)) r
    | BFrame KRoot bs its \<Rightarrow> r)"

lemma length_add_block [simp]: "length (add_block b stk) = length stk"
  by (induction b stk rule: add_block.induct) simp_all

lemma length_add_item [simp]: "length (add_item its stk) = length stk"
  by (induction its stk rule: add_item.induct) simp_all

lemma length_close_bframe [simp]: "length (close_bframe f r) = length r"
  by (cases f) (auto simp: close_bframe_def split: bkind.splits)

function (sequential) close_bframes :: "bframe list \<Rightarrow> inline list block list" where
  "close_bframes [] = []"
| "close_bframes [BFrame k bs its] = rev bs"
| "close_bframes (f # g # r) = close_bframes (close_bframe f (g # r))"
  by pat_completeness auto
termination
  by (relation "measure length") auto

definition read_document :: "observation \<Rightarrow> document" where
  "read_document ob =
    (let rs = tape_refs (ob_tape ob) in
     case fold (bstep rs) (ob_outline ob) (BState [BFrame KRoot [] []] LIdle (ob_fields ob)) of
       BState stk _ _ \<Rightarrow> close_bframes stk)"

definition tree_of_trace :: "html \<times> cm_visit list \<Rightarrow> document" where
  "tree_of_trace r = read_document (observation_of (snd r))"

definition parse_tree :: "source \<Rightarrow> document option" where
  "parse_tree xs = map_option tree_of_trace (run_observed xs)"

end
