theory Event_Agreement
  imports CommonMark_Tape.Tape_Events CommonMark_Convert.Convert_Render
begin

lemma cvr_put_append [simp]:
  "cvr_put (a @ b) acc = cvr_put b (cvr_put a acc)"
  by (simp add: cvr_put_def)

lemma cvr_fresh_put:
  "cvr_fresh (cvr_put s acc) = (if s = [] then cvr_fresh acc else last s = scalar_of 10)"
  by (cases s rule: rev_cases) (auto simp: cvr_fresh_def cvr_put_def cvr_nl_def)

lemma event_fresh_put:
  "event_fresh (cvr_fresh acc) e = cvr_fresh (cvr_put (event_bytes (cvr_fresh acc) e) acc)"
  by (simp add: event_fresh_def cvr_fresh_put Let_def)

lemma walk_cons_put:
  "cvr_put (walk (cvr_fresh acc) (e # es)) acc =
    cvr_put (walk (cvr_fresh (cvr_put (event_bytes (cvr_fresh acc) e) acc)) es)
      (cvr_put (event_bytes (cvr_fresh acc) e) acc)"
  by (simp add: event_fresh_put)

lemma cvr_text_char_event:
  "cvr_text_char c acc = cvr_put (event_text c) acc"
  by (simp add: cvr_text_char_def event_text_def cvr_lit_def cvr_put_def Let_def)

lemma cvr_percent_events:
  "foldl cvr_percent acc ns = rev (concat (map event_percent ns)) @ acc"
  by (induction ns arbitrary: acc)
    (simp_all add: cvr_percent_def event_percent_def cvr_hex_def event_hex_def)

lemma cvr_url_char_event:
  "cvr_url_char c acc = cvr_put (event_url c) acc"
  by (simp add: cvr_url_char_def event_url_def cvr_url_safe_def event_safe_def
      cvr_octets_def event_utf8_def cvr_lit_def cvr_put_def cvr_percent_events Let_def)

lemma walk_verbatim_raw:
  "walk f (map Verbatim s) = s"
  by (induction s arbitrary: f) simp_all

lemma walk_verbatim:
  "cvr_put (walk (cvr_fresh acc) (map Verbatim s)) acc = cvr_put s acc"
  by (simp add: walk_verbatim_raw)

lemma walk_glyph:
  "cvr_put (walk (cvr_fresh acc) (map Glyph s)) acc = cvr_text s acc"
  unfolding cvr_text_def
  by (induction s arbitrary: acc) (simp_all add: event_fresh_put cvr_text_char_event cvr_put_def)

lemma walk_url:
  "cvr_put (walk (cvr_fresh acc) (map UrlChar s)) acc = cvr_url s acc"
  unfolding cvr_url_def
  by (induction s arbitrary: acc) (simp_all add: event_fresh_put cvr_url_char_event cvr_put_def)

lemma walk_fresh_line:
  "cvr_put (walk (cvr_fresh acc) [FreshLine]) acc = cvr_line acc"
  by (simp add: cvr_line_def cvr_put_def cvr_nl_def)

lemma walk_mark:
  "cvr_put (walk (cvr_fresh acc) [Mark t]) acc = cvr_put (tag_bytes t) acc"
  by simp

lemma walk_end_put:
  "walk_end (cvr_fresh acc) es = cvr_fresh (cvr_put (walk (cvr_fresh acc) es) acc)"
  by (induction es arbitrary: acc) (simp_all add: event_fresh_put cvr_put_def)

lemma walk_context:
  "cvr_put (walk (cvr_fresh acc) (es @ rest)) acc =
    cvr_put (walk (cvr_fresh (cvr_put (walk (cvr_fresh acc) es) acc)) rest)
      (cvr_put (walk (cvr_fresh acc) es) acc)"
  by (simp add: walk_append walk_end_put)

lemma walk_tags:
  "cvr_put (walk (cvr_fresh acc) [Mark POpen]) acc = cvr_lit ''<p>'' acc"
  and "cvr_put (walk (cvr_fresh acc) [Mark PClose]) acc = cvr_lit ''</p>'' acc"
  and "cvr_put (walk (cvr_fresh acc) [Mark HeadingOpen]) acc = cvr_lit ''<h'' acc"
  and "cvr_put (walk (cvr_fresh acc) [Mark HeadingClose]) acc = cvr_lit ''</h'' acc"
  and "cvr_put (walk (cvr_fresh acc) [Mark TagEnd]) acc = cvr_lit ''>'' acc"
  and "cvr_put (walk (cvr_fresh acc) [Mark Hr]) acc = cvr_lit ''<hr />'' acc"
  and "cvr_put (walk (cvr_fresh acc) [Mark CodeBlockOpen]) acc = cvr_lit ''<pre><code'' acc"
  and "cvr_put (walk (cvr_fresh acc) [Mark CodeBlockClose]) acc = cvr_lit ''</code></pre>'' acc"
  and "cvr_put (walk (cvr_fresh acc) [Mark ClassOpen]) acc = cvr_lit '' class=\"language-'' acc"
  and "cvr_put (walk (cvr_fresh acc) [Mark QuoteOpen]) acc = cvr_lit ''<blockquote>'' acc"
  and "cvr_put (walk (cvr_fresh acc) [Mark QuoteClose]) acc = cvr_lit ''</blockquote>'' acc"
  and "cvr_put (walk (cvr_fresh acc) [Mark UlOpen]) acc = cvr_lit ''<ul>'' acc"
  and "cvr_put (walk (cvr_fresh acc) [Mark UlClose]) acc = cvr_lit ''</ul>'' acc"
  and "cvr_put (walk (cvr_fresh acc) [Mark OlOpen]) acc = cvr_lit ''<ol>'' acc"
  and "cvr_put (walk (cvr_fresh acc) [Mark OlStart]) acc = cvr_lit ''<ol start=\"'' acc"
  and "cvr_put (walk (cvr_fresh acc) [Mark OlClose]) acc = cvr_lit ''</ol>'' acc"
  and "cvr_put (walk (cvr_fresh acc) [Mark ItemOpen]) acc = cvr_lit ''<li>'' acc"
  and "cvr_put (walk (cvr_fresh acc) [Mark ItemClose]) acc = cvr_lit ''</li>'' acc"
  and "cvr_put (walk (cvr_fresh acc) [Mark EmOpen]) acc = cvr_lit ''<em>'' acc"
  and "cvr_put (walk (cvr_fresh acc) [Mark EmClose]) acc = cvr_lit ''</em>'' acc"
  and "cvr_put (walk (cvr_fresh acc) [Mark StrongOpen]) acc = cvr_lit ''<strong>'' acc"
  and "cvr_put (walk (cvr_fresh acc) [Mark StrongClose]) acc = cvr_lit ''</strong>'' acc"
  and "cvr_put (walk (cvr_fresh acc) [Mark CodeOpen]) acc = cvr_lit ''<code>'' acc"
  and "cvr_put (walk (cvr_fresh acc) [Mark CodeClose]) acc = cvr_lit ''</code>'' acc"
  and "cvr_put (walk (cvr_fresh acc) [Mark LinkOpen]) acc = cvr_lit ''<a href=\"'' acc"
  and "cvr_put (walk (cvr_fresh acc) [Mark ImageOpen]) acc = cvr_lit ''<img src=\"'' acc"
  and "cvr_put (walk (cvr_fresh acc) [Mark AltOpen]) acc = cvr_lit ''\" alt=\"'' acc"
  and "cvr_put (walk (cvr_fresh acc) [Mark TitleOpen]) acc = cvr_lit '' title=\"'' acc"
  and "cvr_put (walk (cvr_fresh acc) [Mark AttrClose]) acc = cvr_lit ''\"'' acc"
  and "cvr_put (walk (cvr_fresh acc) [Mark ImageClose]) acc = cvr_lit '' />'' acc"
  and "cvr_put (walk (cvr_fresh acc) [Mark AnchorClose]) acc = cvr_lit ''</a>'' acc"
  and "cvr_put (walk (cvr_fresh acc) [Mark BreakTag]) acc = cvr_lit ''<br />'' acc"
  by (simp_all add: cvr_lit_def)

end
