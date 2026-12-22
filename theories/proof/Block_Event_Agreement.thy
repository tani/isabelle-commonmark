theory Block_Event_Agreement
  imports CommonMark_Tape.Tape_Block_Events Event_Agreement
begin

lemma event_digits_correct: "cvr_digits n ds = event_digits n @ ds"
  by (induction n ds rule: cvr_digits.induct) simp

declare event_digits.simps [simp del] cvr_digits.simps [simp del]

definition event_run :: "event list \<Rightarrow> html \<Rightarrow> html" where
  "event_run es acc = cvr_put (walk (cvr_fresh acc) es) acc"

lemma event_run_append [simp]: "event_run (a @ b) acc = event_run b (event_run a acc)"
  by (simp add: event_run_def walk_context)

lemma event_run_basic [simp]:
  "event_run [] acc = acc"
  "event_run [FreshLine] acc = cvr_line acc"
  "event_run [Mark t] acc = cvr_put (tag_bytes t) acc"
  "event_run [Verbatim c] acc = c # acc"
  "event_run (map Verbatim s) acc = cvr_put s acc"
  "event_run (map Glyph s) acc = cvr_text s acc"
  unfolding event_run_def
  apply (simp_all only: walk_fresh_line walk_verbatim walk_glyph)
  by (simp_all add: cvr_put_def cvr_line_def cvr_nl_def)

lemma event_run_tag [simp]: "event_run [Mark t] acc = cvr_lit (case t of
  POpen \<Rightarrow> ''<p>'' | PClose \<Rightarrow> ''</p>'' | HeadingOpen \<Rightarrow> ''<h'' | HeadingClose \<Rightarrow> ''</h''
  | TagEnd \<Rightarrow> ''>'' | Hr \<Rightarrow> ''<hr />'' | CodeBlockOpen \<Rightarrow> ''<pre><code''
  | CodeBlockClose \<Rightarrow> ''</code></pre>'' | ClassOpen \<Rightarrow> '' class=\"language-''
  | QuoteOpen \<Rightarrow> ''<blockquote>'' | QuoteClose \<Rightarrow> ''</blockquote>''
  | UlOpen \<Rightarrow> ''<ul>'' | UlClose \<Rightarrow> ''</ul>'' | OlOpen \<Rightarrow> ''<ol>''
  | OlStart \<Rightarrow> ''<ol start=\"'' | OlClose \<Rightarrow> ''</ol>'' | ItemOpen \<Rightarrow> ''<li>''
  | ItemClose \<Rightarrow> ''</li>'' | EmOpen \<Rightarrow> ''<em>'' | EmClose \<Rightarrow> ''</em>''
  | StrongOpen \<Rightarrow> ''<strong>'' | StrongClose \<Rightarrow> ''</strong>'' | CodeOpen \<Rightarrow> ''<code>''
  | CodeClose \<Rightarrow> ''</code>'' | LinkOpen \<Rightarrow> ''<a href=\"'' | ImageOpen \<Rightarrow> ''<img src=\"''
  | AltOpen \<Rightarrow> ''\" alt=\"'' | TitleOpen \<Rightarrow> '' title=\"'' | AttrClose \<Rightarrow> ''\"''
  | ImageClose \<Rightarrow> '' />'' | AnchorClose \<Rightarrow> ''</a>'' | BreakTag \<Rightarrow> ''<br />'') acc"
  by (cases t) (simp_all add: cvr_lit_def)

lemma event_run_prefix [simp]:
  "event_run (Mark t # xs) acc = event_run xs (cvr_put (tag_bytes t) acc)"
  "event_run (FreshLine # xs) acc = event_run xs (cvr_line acc)"
  "event_run (Verbatim c # xs) acc = event_run xs (c # acc)"
  using event_run_append[of "[Mark t]" xs acc]
        event_run_append[of "[FreshLine]" xs acc]
        event_run_append[of "[Verbatim c]" xs acc]
  by simp_all

lemma event_run_class_word:
  "event_run ([Mark ClassOpen] @ map Glyph w @ [Mark AttrClose]) acc =
    cvr_lit ''\"'' (cvr_text w (cvr_lit '' class=\"language-'' acc))"
  by (simp only: event_run_append event_run_basic tag_bytes.simps cvr_lit_def)

lemma event_run_class [simp]: "event_run (class_events info) acc = cvr_class info acc"
  unfolding class_events_def cvr_class_def event_blank_def cvr_blank_def
  by (cases "takeWhile (\<lambda>c. \<not> (let n = point c in n = 32 \<or> 9 \<le> n \<and> n \<le> 13)) info")
     (simp_all only: list.case event_run_basic event_run_class_word)

lemma event_run_open [simp]: "event_run (list_open_events st) acc = cvr_list_open st acc"
  by (cases st) (auto simp: list_open_events_def cvr_list_open_def cvr_eol_def cvr_nl_def cvr_dec_def event_digits_correct cvr_lit_def ascii_def cvr_put_def)

lemma event_run_close [simp]: "event_run (list_close_events st) acc = cvr_list_close st acc"
  by (cases st) (simp_all add: list_close_events_def cvr_list_close_def cvr_eol_def cvr_nl_def cvr_lit_def)

lemma block_event_runs:
  assumes payload: "\<And>xs acc. event_run (f xs) acc = cvr_inlines False xs acc"
  shows "\<And>tight acc. event_run (block_events f tight b) acc = cvr_block tight b acc"
    and "\<And>tight acc. event_run (block_stream f tight bs) acc = cvr_blocks tight bs acc"
    and "\<And>tight acc. event_run (item_stream f tight its) acc = cvr_items tight its acc"
proof -
  have "(\<forall>tight acc. event_run (block_events f tight b) acc = cvr_block tight b acc) \<and>
    (\<forall>tight acc. event_run (block_stream f tight bs) acc = cvr_blocks tight bs acc) \<and>
    (\<forall>tight acc. event_run (item_stream f tight its) acc = cvr_items tight its acc)"
    by (rule block_events_block_stream_item_stream.induct)
       (simp_all add: payload cvr_eol_def cvr_nl_def cvr_dec_def event_digits_correct cvr_lit_def)
  then show "\<And>tight acc. event_run (block_events f tight b) acc = cvr_block tight b acc"
    and "\<And>tight acc. event_run (block_stream f tight bs) acc = cvr_blocks tight bs acc"
    and "\<And>tight acc. event_run (item_stream f tight its) acc = cvr_items tight its acc" by blast+
qed

lemma block_event_correct:
  assumes "\<And>xs acc. cvr_put (walk (cvr_fresh acc) (f xs)) acc = cvr_inlines False xs acc"
  shows "cvr_put (walk (cvr_fresh acc) (block_events f tight b)) acc = cvr_block tight b acc"
  unfolding event_run_def[symmetric]
  by (rule block_event_runs(1)) (simp add: event_run_def assms)

lemma item_stream_correct:
  assumes "\<And>xs acc. cvr_put (walk (cvr_fresh acc) (f xs)) acc = cvr_inlines False xs acc"
  shows "cvr_put (walk (cvr_fresh acc) (item_stream f tight its)) acc = cvr_items tight its acc"
  unfolding event_run_def[symmetric]
  by (rule block_event_runs(3)) (simp add: event_run_def assms)

lemma block_stream_correct:
  assumes "\<And>xs acc. cvr_put (walk (cvr_fresh acc) (f xs)) acc = cvr_inlines False xs acc"
  shows "cvr_put (walk (cvr_fresh acc) (block_stream f tight bs)) acc = cvr_blocks tight bs acc"
  unfolding event_run_def[symmetric]
  by (rule block_event_runs(2)) (simp add: event_run_def assms)

end
