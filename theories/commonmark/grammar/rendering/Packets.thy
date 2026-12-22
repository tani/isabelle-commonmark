theory Packets
  imports Target
begin

section \<open>Packed reference events\<close>

text \<open>A citation occupies one key, two boundary tokens and the events
  between the URL and title. In an anchor these events close the href;
  in an image they also supply the text-only description. The definition
  track remains at the winning entry until that interval has been read.
  The mathematical expansion relation below is not an intermediate tape.\<close>

datatype packet = Direct event | Cite source "event list"

datatype lane = Events | Key | KeyBack | Defs | DefBack | Found | Last

instance lane :: finite
proof
  have "UNIV = set [Events, Key, KeyBack, Defs, DefBack, Found, Last]"
    by (auto; case_tac x; auto)
  then show "finite (UNIV :: lane set)" by (metis finite_set)
qed

type_synonym 'i channel = "lane + 'i"
type_synonym 'a symbol = "event + ref_symbol + 'a"

abbreviation ev :: "event \<Rightarrow> 'a symbol" where "ev \<equiv> Inl"
abbreviation sym :: "ref_symbol \<Rightarrow> 'a symbol" where "sym x \<equiv> Inr (Inl x)"
abbreviation marker :: "'a symbol" where "marker \<equiv> sym RefEnd"

fun unref :: "'a symbol \<Rightarrow> ref_symbol" where
  "unref (Inr (Inl x)) = x"
| "unref _ = RefEnd"

fun on_key :: "'a symbol \<Rightarrow> bool" where
  "on_key (Inr (Inl (KeyChar c))) = True"
| "on_key _ = False"

fun packet_word :: "packet \<Rightarrow> 'a symbol list" where
  "packet_word (Direct e) = [ev e]"
| "packet_word (Cite key gap) = rev (map (sym \<circ> KeyChar) key) @ sym KeyEnd # map ev gap @ [sym RefEnd]"

definition pack :: "packet list \<Rightarrow> 'a symbol list" where
  "pack ps = concat (map packet_word ps)"

lemma pack_simps [simp]:
  "pack [] = []" "pack (p # ps) = packet_word p @ pack ps" "pack (ps @ qs) = pack ps @ pack qs"
  by (simp_all add: pack_def)

inductive expands :: "references \<Rightarrow> packet list \<Rightarrow> event list \<Rightarrow> bool" for rs where
  nil: "expands rs [] []"
| direct: "expands rs ps es \<Longrightarrow> expands rs (Direct e # ps) (e # es)"
| cite: "ref_seek k rs = Some (ref_payload (Target d t) @ tail) \<Longrightarrow> expands rs ps es \<Longrightarrow>
     expands rs (Cite k gap # ps) (map UrlChar d @ gap @ title_events t @ es)"

lemma expands_append:
  "expands rs ps es \<Longrightarrow> expands rs qs fs \<Longrightarrow> expands rs (ps @ qs) (es @ fs)"
  by (induction rule: expands.induct) (auto intro: expands.direct expands.cite)

lemma expands_direct: "expands rs (map Direct es) es"
  by (induction es) (simp_all add: expands.nil expands.direct)

definition packet_store ::
  "('i channel,'a symbol) store \<Rightarrow> references \<Rightarrow> 'a symbol list \<Rightarrow> bool \<Rightarrow> ('i channel,'a symbol) store" where
  "packet_store s rs xs f = s(Inl Events := xs, Inl Key := [], Inl KeyBack := [],
    Inl Defs := map sym (ref_tape rs), Inl DefBack := [], Inl Found := [], Inl Last := fresh_flag marker f)"

definition erase :: "'i \<Rightarrow> ('i,'a,scalar) phrase" where
  "erase i = Repeat (Consume i) (\<lambda>v. v i \<noteq> None) (Discard i)"

definition fetch :: "('i channel,'a symbol,scalar) phrase" where
  "fetch = scan_while (Inl Events) (Inl Key) on_key ;;
    Discard (Inl Events) ;;
    ref_search (Inl Key) (Inl KeyBack) (Inl Defs) (Inl DefBack) (Inl Found) marker unref ;;
    Discard (Inl Found) ;; erase (Inl Key)"

definition gap_output :: "('i channel,'a symbol,scalar) phrase" where
  "gap_output = Repeat (Consume (Inl Events)) (\<lambda>v. case v (Inl Events) of Some (Inl _) \<Rightarrow> True | _ \<Rightarrow> False)
    (Predict (\<lambda>v. case v (Inl Events) of Some (Inl e) \<Rightarrow> Discard (Inl Events) ;; emit_one (Inl Last) marker e
      | _ \<Rightarrow> Silent)) ;; Discard (Inl Events)"

definition render_cite :: "('i channel,'a symbol,scalar) phrase" where
  "render_cite = fetch ;;
      stream_url (Inl Defs) (Inl DefBack) (Inl Last) marker unref ;;
      gap_output ;;
      stream_title (Inl Defs) (Inl DefBack) (Inl Last) marker unref ;;
      drain (Inl DefBack) (Inl Defs)"

fun direct_packet :: "'a symbol option \<Rightarrow> bool" where
  "direct_packet (Some (Inl _)) = True"
| "direct_packet _ = False"

definition render_direct :: "('i channel,'a symbol,scalar) phrase" where
  "render_direct = Predict (\<lambda>v. case v (Inl Events) of
       Some (Inl e) \<Rightarrow> Discard (Inl Events) ;; emit_one (Inl Last) marker e
     | _ \<Rightarrow> Silent)"

definition render_packets :: "('i channel,'a symbol,scalar) phrase" where
  "render_packets = Repeat (Consume (Inl Events)) (\<lambda>v. v (Inl Events) \<noteq> None)
    (Predict (\<lambda>v. if direct_packet (v (Inl Events)) then render_direct else render_cite))"

text \<open>Inline closed polymorphic control fragments at their use sites to
  avoid the ML value restriction when executing the local table.\<close>

declare fetch_def[code_unfold] render_cite_def[code_unfold] gap_output_def[code_unfold]
  render_direct_def[code_unfold] render_packets_def[code_unfold]
lemma pack_length_type:
  "length (pack ps :: 'a symbol list) = length (pack ps :: unit symbol list)"
proof (induction ps)
  case Nil then show ?case by simp
next
  case (Cons p ps) then show ?case by (cases p) simp_all
qed

end
