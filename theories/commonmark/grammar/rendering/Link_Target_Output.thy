theory Link_Target_Output
  imports Reference_Slice_Stream Reference_Tape_Search
begin

instance ref_symbol :: finite
proof
  have "UNIV = {KeyEnd, RefEnd} \<union> range KeyChar \<union> range DestChar \<union> range TitleChar"
    by (auto; case_tac x; auto)
  then show "finite (UNIV :: ref_symbol set)" by (metis finite_Un finite_imageI finite_UNIV finite.emptyI finite.insertI)
qed

fun url_part :: "ref_symbol \<Rightarrow> bool" where
  "url_part (DestChar _) = True"
| "url_part _ = False"

fun title_part :: "ref_symbol \<Rightarrow> bool" where
  "title_part (TitleChar _) = True"
| "title_part _ = False"

fun payload_event :: "ref_symbol \<Rightarrow> event" where
  "payload_event (DestChar c) = UrlChar c"
| "payload_event (TitleChar c) = Glyph c"
| "payload_event _ = FreshLine"

definition title_text :: "source option \<Rightarrow> source" where
  "title_text t = (case t of None \<Rightarrow> [] | Some x \<Rightarrow> x)"

definition stream_url :: "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> 'a \<Rightarrow> ('a \<Rightarrow> ref_symbol) \<Rightarrow> ('i,'a,scalar) phrase" where
  "stream_url i j h b dec = stream_slice i j h b (url_part \<circ> dec) (payload_event \<circ> dec)"

rtg_fragment stream_title :: "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> 'a \<Rightarrow> ('a \<Rightarrow> ref_symbol) \<Rightarrow> ('i,'a,scalar) phrase" where
  "stream_title i j h b dec" ::=
    inspect "v" (
      case_top "v i"
        on "None" (empty)
        on "Some x" (
          when_top "title_part (dec x)" (
            \<open>emit_one h b (Mark TitleOpen)\<close>
            \<open>stream_slice i j h b (title_part \<circ> dec) (payload_event \<circ> dec)\<close>
            \<open>emit_one h b (Mark AttrClose)\<close>)
          otherwise_top (empty)))
rtg_end

lemma stream_url_derives:
  assumes inv: "\<And>x. dec (enc x) = x" and sep: "distinct [i,j,h]" and pos: "0 < n"
    and head: "s i = map enc (ref_payload (Target d t)) @ rest" and flag: "s h = fresh_flag b f"
    and room: "length (s i) + length (s j) \<le> n"
  shows "derives n (stream_url i j h b dec) s (walk f (map UrlChar d))
    (s(i := map (enc \<circ> TitleChar) (title_text t) @ enc RefEnd # rest,
       j := rev (map (enc \<circ> DestChar) d) @ s j, h := fresh_flag b (walk_end f (map UrlChar d))))"
proof -
  let ?xs = "map (enc \<circ> DestChar) d"
  let ?r = "map (enc \<circ> TitleChar) (title_text t) @ enc RefEnd # rest"
  have raw: "s i = ?xs @ ?r" using head by (simp add: ref_payload_def title_text_def)
  have cap: "length ?xs + length (s j) \<le> n" using room raw by simp
  have pass: "\<forall>x\<in>set ?xs. (url_part \<circ> dec) x" by (simp add: inv)
  have stop: "?r = [] \<or> \<not> (url_part \<circ> dec) (hd ?r)" by (cases "title_text t") (simp_all add: inv)
  have bytes: "map (payload_event \<circ> dec) ?xs = map UrlChar d" by (simp add: comp_def inv)
  show ?thesis unfolding stream_url_def
    using stream_slice_derives[where src=i and s=s and cv="payload_event \<circ> dec",
      OF sep pos raw flag cap pass stop] by (simp only: bytes)
qed

text \<open>For images the cursor waits here while the event track supplies
  the text-only description. Nested images in that mode never issue a
  second lookup. The closing quote belongs to the attribute, so no title
  tokens, including the quotes, are emitted for an absent or empty title.\<close>

lemma stream_title_derives:
  assumes inv: "\<And>x. dec (enc x) = x" and sep: "distinct [i,j,h]" and pos: "0 < n"
    and head: "s i = map (enc \<circ> TitleChar) (title_text t) @ enc RefEnd # rest"
    and flag: "s h = fresh_flag b f" and room: "length (s i) + length (s j) \<le> n"
  shows "derives n (stream_title i j h b dec) s (walk f (title_events t))
    (s(i := enc RefEnd # rest, j := rev (map (enc \<circ> TitleChar) (title_text t)) @ s j,
       h := fresh_flag b (walk_end f (title_events t))))"
proof (cases "title_text t")
  case Nil
  then have events: "title_events t = []" by (cases t) (auto simp: title_text_def title_events_def)
  have eq: "s(i := enc RefEnd # rest, j := rev (map (enc \<circ> TitleChar) (title_text t)) @ s j,
       h := fresh_flag b (walk_end f (title_events t))) = s"
    using head flag sep by (auto simp: fun_eq_iff events Nil)
  show ?thesis unfolding eq stream_title_def
    by (rule derives.inspect) (simp add: peek_def head Nil events inv derives.skip)
next
  case (Cons c cs)
  let ?xs = "map (enc \<circ> TitleChar) (title_text t)"
  let ?f1 = "event_fresh f (Mark TitleOpen)"
  let ?f2 = "walk_end ?f1 (map Glyph (title_text t))"
  let ?pre = "s(h := fresh_flag b ?f1)"
  let ?mid = "?pre(i := enc RefEnd # rest, j := rev ?xs @ ?pre j, h := fresh_flag b ?f2)"
  have events: "title_events t = Mark TitleOpen # map Glyph (title_text t) @ [Mark AttrClose]"
    using Cons by (cases t) (auto simp: title_text_def title_events_def)
  have top: "peek s i = Some (enc (TitleChar c))" by (simp add: peek_def head Cons)
  have start: "derives n (emit_one h b (Mark TitleOpen)) s (event_bytes f (Mark TitleOpen)) ?pre"
    by (rule emit_one_derives[where s=s and i=h, OF pos flag])
  have cv: "map (payload_event \<circ> dec) ?xs = map Glyph (title_text t)" by (simp add: comp_def inv)
  have mid: "derives n (stream_slice i j h b (title_part \<circ> dec) (payload_event \<circ> dec))
      ?pre (walk ?f1 (map Glyph (title_text t))) ?mid"
    apply (subst cv[symmetric])
    apply (subst cv[symmetric])
    apply (rule stream_slice_derives[where xs="?xs" and rest="enc RefEnd # rest", OF sep pos])
    using sep head room by (auto simp: inv)
  have finish: "derives n (emit_one h b (Mark AttrClose)) ?mid (event_bytes ?f2 (Mark AttrClose))
      (?mid(h := fresh_flag b (event_fresh ?f2 (Mark AttrClose))))"
    by (rule emit_one_derives[OF pos]) simp
  have eq: "?mid(h := fresh_flag b (event_fresh ?f2 (Mark AttrClose))) =
    s(i := enc RefEnd # rest, j := rev ?xs @ s j, h := fresh_flag b (walk_end f (title_events t)))"
    using sep by (auto simp: fun_eq_iff events walk_end_append)
  show ?thesis unfolding stream_title_def
    apply (rule derives.inspect)
    using derives.seq[OF start derives.seq[OF mid finish], unfolded eq]
    by (simp only: top option.simps inv title_part.simps if_True events walk.simps walk_append append_Nil2 append_Cons append_Nil)
qed

end
