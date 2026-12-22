theory HTML_Special
  imports Automaton RTG.RTG_Syntax
begin

section \<open>CommonMark 6.6: comments, instructions, CDATA and declarations\<close>

text \<open>A deterministic automaton finds the end of the four raw HTML lexemes that
  need no tag syntax. A window of the first nine scalars fixes the entry state:
  the opening literal was already verified, so the entry skips it with a bounded
  countdown and then searches for the closing marker with at most three
  suffix-matching states. Open and close tags are rejected here.\<close>

datatype special_entry = EnComment | EnPI | EnCdata | EnDecl
datatype special_cnt = N1 | N2 | N3 | N4 | N5 | N6 | N7 | N8 | N9
datatype special_mark = MDash | MBracket

instantiation special_entry :: finite
begin
instance
proof
  have "(UNIV :: special_entry set) = {EnComment, EnPI, EnCdata, EnDecl}"
    by (rule set_eqI) (case_tac x; simp)
  then show "finite (UNIV :: special_entry set)" by (metis finite.emptyI finite.insertI)
qed
end

instantiation special_cnt :: finite
begin
instance
proof
  have "(UNIV :: special_cnt set) = {N1, N2, N3, N4, N5, N6, N7, N8, N9}"
    by (rule set_eqI) (case_tac x; simp)
  then show "finite (UNIV :: special_cnt set)" by (metis finite.emptyI finite.insertI)
qed
end

instantiation special_mark :: finite
begin
instance
proof
  have "(UNIV :: special_mark set) = {MDash, MBracket}"
    by (rule set_eqI) (case_tac x; simp)
  then show "finite (UNIV :: special_mark set)" by (metis finite.emptyI finite.insertI)
qed
end

datatype special_state = SDead | SLit special_entry special_cnt
  | SStart | SStart2 | SRun0 special_mark | SRun1 special_mark | SRun2 special_mark
  | SPI0 | SPI1 | SDecl

lemma slit_range: "SLit e c \<in> range (case_prod SLit)"
  by (rule range_eqI[of _ _ "(e,c)"]) simp

instantiation special_state :: finite
begin
instance
proof
  have eq: "(UNIV :: special_state set) = {SDead, SStart, SStart2, SPI0, SPI1, SDecl} \<union>
      range (case_prod SLit) \<union> range SRun0 \<union> range SRun1 \<union> range SRun2"
    by (rule set_eqI) (case_tac x; simp add: slit_range)
  have lit: "finite (range (case_prod SLit :: special_entry \<times> special_cnt \<Rightarrow> special_state))"
    by (rule finite_imageI) simp
  have "finite ({SDead, SStart, SStart2, SPI0, SPI1, SDecl} \<union>
      range (case_prod SLit :: special_entry \<times> special_cnt \<Rightarrow> special_state) \<union>
      range SRun0 \<union> range SRun1 \<union> range SRun2)"
    using lit by simp
  then show "finite (UNIV :: special_state set)" by (rule rev_finite_subset) (rule equalityD1[OF eq])
qed
end

rtg_token special_mark :: "special_mark \<Rightarrow> nat" where
  "special_mark m" ::=
    "(case m of MDash \<Rightarrow> 45 | MBracket \<Rightarrow> 93)"
rtg_end

fun special_pred :: "special_cnt \<Rightarrow> special_cnt option" where
  "special_pred N1 = None"
| "special_pred N2 = Some N1"
| "special_pred N3 = Some N2"
| "special_pred N4 = Some N3"
| "special_pred N5 = Some N4"
| "special_pred N6 = Some N5"
| "special_pred N7 = Some N6"
| "special_pred N8 = Some N7"
| "special_pred N9 = Some N8"

fun special_entry_state :: "special_entry \<Rightarrow> special_state" where
  "special_entry_state EnComment = SStart"
| "special_entry_state EnPI = SPI0"
| "special_entry_state EnCdata = SRun0 MBracket"
| "special_entry_state EnDecl = SDecl"

text \<open>The closing marker of a comment is searched only after the opening
  literal. The two states after it also accept the degenerate comments
  @{text "<!-->"} and @{text "<!--->"}; the dashes of the opening literal
  never take part in the marker. In the run states, index 0, 1 and 2 count the
  dashes (or brackets) just read, with two standing for any longer run.\<close>

fun special_step :: "special_state \<Rightarrow> scalar \<Rightarrow> special_state edge" where
  "special_step SDead c = FailEdge"
| "special_step (SLit e n) c =
    NextEdge (case special_pred n of None \<Rightarrow> special_entry_state e | Some m \<Rightarrow> SLit e m)"
| "special_step SStart c =
    (if point c = 62 then LastEdge
     else if point c = 45 then NextEdge SStart2 else NextEdge (SRun0 MDash))"
| "special_step SStart2 c =
    (if point c = 62 then LastEdge
     else if point c = 45 then NextEdge (SRun2 MDash) else NextEdge (SRun0 MDash))"
| "special_step (SRun0 m) c =
    NextEdge (if point c = special_mark m then SRun1 m else SRun0 m)"
| "special_step (SRun1 m) c =
    NextEdge (if point c = special_mark m then SRun2 m else SRun0 m)"
| "special_step (SRun2 m) c =
    (if point c = 62 then LastEdge
     else if point c = special_mark m then NextEdge (SRun2 m) else NextEdge (SRun0 m))"
| "special_step SPI0 c = NextEdge (if point c = 63 then SPI1 else SPI0)"
| "special_step SPI1 c =
    (if point c = 62 then LastEdge
     else if point c = 63 then NextEdge SPI1 else NextEdge SPI0)"
| "special_step SDecl c = (if point c = 62 then LastEdge else NextEdge SDecl)"

rtg_predicate special_pre :: "string \<Rightarrow> source \<Rightarrow> bool" where
  "special_pre pat w" ::=
    "(take (length pat) w = ascii pat)"
rtg_end

text \<open>The entry state depends on at most the first nine scalars. A scalar
  list that is not one of the four openings, or that opens a tag, gets the
  dead state, which rejects at once.\<close>

rtg_render special_initial :: "source \<Rightarrow> special_state" where
  "special_initial w" ::=
    "(case w of
      c # d # r \<Rightarrow>
      if point c \<noteq> (ASCII ''<'') then SDead
      else if point d = (ASCII ''?'') then SLit EnPI N2
      else if point d = (ASCII ''!'') then
      (if special_pre ''<![CDATA['' w then SLit EnCdata N9
      else if special_pre ''<!--'' w then SLit EnComment N4
      else (case r of e # _ \<Rightarrow> if ascii_alpha e then SLit EnDecl N3 else SDead
      | [] \<Rightarrow> SDead))
      else SDead
      | _ \<Rightarrow> SDead)"
rtg_end

rtg_fragment special_phrase :: "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> (special_state \<Rightarrow> 'a) \<Rightarrow>
    ('a \<Rightarrow> special_state) \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow> ('i,'a,scalar) phrase" where
  "special_phrase i j u put get dec" ::=
    bind_top "window i 9" "w" (
      \<open>automaton i j u put get (\<lambda>q a. special_step q (dec a)) (special_initial (map dec w))\<close>)
rtg_end

text \<open>On success the source track keeps the unread remainder and the work
  track holds the lexeme in reverse. On failure both tracks are unchanged.\<close>

theorem special_phrase_runs:
  assumes dis: "distinct [i,j,u]" and inv: "\<And>q. get (put q) = q" and pos: "0 < n"
    and reg: "s u = []" "s j = []" and cap: "length xs \<le> n"
    and raw: "s i = map enc xs" and dec: "\<And>c. dec (enc c) = c"
  shows "derives n (special_phrase i j u put get dec) s []
    (case leftover special_step (special_initial (take 9 xs)) xs of None \<Rightarrow> s
     | Some z \<Rightarrow> s(i := map enc z, j := rev (map enc (take (length xs - length z) xs))))"
proof -
  have win: "map dec (take 9 (s i)) = take 9 xs"
    by (simp add: raw take_map dec map_idI)
  have room: "length (s i) \<le> n" using raw cap by simp
  have run: "derives n (automaton i j u put get (\<lambda>q a. special_step q (dec a))
      (special_initial (map dec (take 9 (s i))))) s []
    (case recognize special_step (special_initial (take 9 xs)) xs of None \<Rightarrow> s
     | Some (p,z) \<Rightarrow> s(i := map enc z, j := rev (map enc p)))"
    unfolding win by (rule automaton_encoded[OF dis inv pos reg cap raw dec])
  have shape: "(case recognize special_step q xs of None \<Rightarrow> s
      | Some (p,z) \<Rightarrow> s(i := map enc z, j := rev (map enc p))) =
    (case leftover special_step q xs of None \<Rightarrow> s
     | Some z \<Rightarrow> s(i := map enc z, j := rev (map enc (take (length xs - length z) xs))))" for q
    by (simp only: recognized_slice[of special_step q xs]; cases "leftover special_step q xs"; simp)
  have run': "derives n (automaton i j u put get (\<lambda>q a. special_step q (dec a))
      (special_initial (map dec (take 9 (s i))))) s []
    (case leftover special_step (special_initial (take 9 xs)) xs of None \<Rightarrow> s
     | Some z \<Rightarrow> s(i := map enc z, j := rev (map enc (take (length xs - length z) xs))))"
    using run shape[of "special_initial (take 9 xs)"] by simp
  show ?thesis unfolding special_phrase_def
    by (rule window_derives[where s=s and n=n and i=i and m=9 and k="\<lambda>w. automaton i j u put get
      (\<lambda>q a. special_step q (dec a)) (special_initial (map dec w))", OF room]) (simp only: run')
qed

end