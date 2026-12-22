theory Inline_Event_Agreement
  imports CommonMark_Tape.Tape_Inline_Events Event_Agreement
begin

definition inline_run :: "event list \<Rightarrow> html \<Rightarrow> html" where
  "inline_run es acc = cvr_put (walk (cvr_fresh acc) es) acc"

lemma inline_run_append [simp]:
  "inline_run (xs @ ys) acc = inline_run ys (inline_run xs acc)"
  by (simp add: inline_run_def walk_context)

lemma inline_run_nil [simp]: "inline_run [] acc = acc"
  by (simp add: inline_run_def cvr_put_def)

lemma inline_run_cons [simp]:
  "inline_run (e # es) acc = inline_run es (cvr_put (event_bytes (cvr_fresh acc) e) acc)"
  by (simp add: inline_run_def event_fresh_put)

lemma inline_run_glyph [simp]: "inline_run (map Glyph s) acc = cvr_text s acc"
  by (simp add: inline_run_def walk_glyph)
lemma inline_run_url [simp]: "inline_run (map UrlChar s) acc = cvr_url s acc"
  by (simp add: inline_run_def walk_url)
lemma inline_run_verbatim [simp]: "inline_run (map Verbatim s) acc = cvr_put s acc"
  by (simp add: inline_run_def walk_verbatim)
lemma inline_run_title [simp]: "inline_run (title_events t) acc = cvr_title t acc"
  by (cases t; auto simp: title_events_def cvr_title_def cvr_lit_def split: list.splits)

lemma inline_stream_from_nodes:
  assumes "\<And>x plain acc. x \<in> set xs \<Longrightarrow> inline_run (inline_events plain x) acc = cvr_inline plain x acc"
  shows "inline_run (inline_stream plain xs) acc = cvr_inlines plain xs acc"
  using assms by (induction xs arbitrary: acc) auto

lemma inline_node_correct_aux:
  "inline_run (inline_events plain x) acc = cvr_inline plain x acc"
proof (induction x arbitrary: plain acc rule: inline.induct)
  case (Emphasis xs)
  then show ?case
    by (auto simp: inline_stream_from_nodes cvr_lit_def cvr_put_def)
next
  case (Strong xs)
  then show ?case
    by (auto simp: inline_stream_from_nodes cvr_lit_def cvr_put_def)
next
  case (Link t xs)
  then show ?case
    by (auto simp: inline_stream_from_nodes cvr_lit_def cvr_put_def)
next
  case (Image t xs)
  then show ?case
    by (auto simp: inline_stream_from_nodes cvr_lit_def cvr_put_def)
qed (auto simp: cvr_lit_def cvr_eol_def cvr_nl_def cvr_put_def)

lemma inline_node_correct:
  "cvr_put (walk (cvr_fresh acc) (inline_events plain x)) acc = cvr_inline plain x acc"
  using inline_node_correct_aux by (simp add: inline_run_def)

lemma inline_stream_correct:
  "cvr_put (walk (cvr_fresh acc) (inline_stream plain xs)) acc = cvr_inlines plain xs acc"
  using inline_stream_from_nodes[of xs] inline_node_correct_aux by (simp add: inline_run_def)

end
