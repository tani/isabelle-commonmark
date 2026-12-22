theory Input
  imports Composition Functionality
begin

section \<open>Line tokens as a derived attribute\<close>

definition inherited :: "('v,'i,'a) grammar \<Rightarrow> source \<Rightarrow> ('i,'a) store" where
  "inherited G xs = (\<lambda>i. if i = token_lane G then rev (map (token_code G) (line_tokens xs)) else [])"

definition reading :: "('v,'i,'a) grammar \<Rightarrow> source \<Rightarrow> line_token list \<Rightarrow> ('i,'a) store" where
  "reading G xs ts = (\<lambda>i. if i = raw_lane G then map (raw_code G) xs
    else if i = token_lane G then map (token_code G) ts else [])"

definition pending_line :: "line_token list \<Rightarrow> scan_mode" where
  "pending_line ts = (if ts = [] \<or> hd ts = LineEnd then AtStart else InLine)"

fun after_token :: "scalar \<Rightarrow> source \<Rightarrow> source" where
  "after_token c [] = []"
| "after_token c (x # xs) = (if point c = 13 \<and> point x = 10 then xs else x # xs)"

lemma after_token_short: "length (after_token c xs) \<le> length xs"
  by (cases xs) simp_all

lemma token_cons:
  "line_scan (pending_line ts) (c # cs) = input_token c #
   line_scan (pending_line (input_token c # ts)) (after_token c cs)"
proof (cases "point c = 13")
  case True
  then show ?thesis by (cases cs)
    (auto simp: pending_line_def input_token_def scan_next_def scan_out_def scan_end_def split: if_splits)
next
  case False
  then show ?thesis by (cases cs)
    (auto simp: pending_line_def input_token_def scan_next_def scan_out_def scan_end_def split: if_splits)
qed

lemma prepend_repetition:
  assumes first: "derives n p s [] t" and rest: "derives n (Repeat R g p ;; q) t y w"
    and guard: "g (peek s)" and progress: "decreases R s t"
  shows "derives n (Repeat R g p ;; q) s y w"
  using rest by (cases rule: derives.cases) (auto intro: derives.seq derives_more0[where g=g and R=R, OF guard first _] progress)

lemma reading_raw [simp]: "reading G xs ts (raw_lane G) = map (raw_code G) xs"
  by (simp add: reading_def)

lemma reading_tokens:
  "well_formed G \<Longrightarrow> reading G xs ts (token_lane G) = map (token_code G) ts"
  by (auto simp: reading_def well_formed_def)

lemma reading_pop:
  "derives n (Discard (raw_lane G)) (reading G (c # cs) ts) [] (reading G cs ts)"
proof -
  have eq: "(reading G (c # cs) ts)(raw_lane G := map (raw_code G) cs) = reading G cs ts"
    by (auto simp: fun_eq_iff reading_def)
  show ?thesis using derives.toss[where s="reading G (c # cs) ts" and i="raw_lane G"
    and a="raw_code G c" and xs="map (raw_code G) cs" and n=n] by (simp add: eq)
qed

lemma reading_push:
  assumes ok: "well_formed G" and room: "length ts < n"
  shows "derives n (Store (token_lane G) (token_code G a)) (reading G cs ts) [] (reading G cs (a # ts))"
proof -
  have cap: "length (reading G cs ts (token_lane G)) < n" by (simp add: reading_tokens[OF ok] room)
  have eq: "(reading G cs ts)(token_lane G := token_code G a # reading G cs ts (token_lane G)) =
      reading G cs (a # ts)" using ok by (auto simp: fun_eq_iff reading_def well_formed_def)
  show ?thesis by (rule derives.put[where i="token_lane G" and s="reading G cs ts" and a="token_code G a", OF cap, unfolded eq])
qed

lemma lexical_step_derives:
  assumes ok: "well_formed G" and room: "length ts < n"
  shows "derives n (lexical_step G) (reading G (c # cs) ts) []
      (reading G (after_token c cs) (input_token c # ts))"
proof -
  have dec: "raw_decode G (raw_code G a) = a" for a using ok by (simp add: well_formed_def)
  show ?thesis
    unfolding lexical_step_def
    apply (rule derives.inspect, simp only: peek_def reading_raw list.map list.case option.case dec Let_def)
    apply (rule derives_seq0[OF reading_pop])
    apply (rule derives_seq_end[OF _ reading_push[OF ok room]])
    apply (rule derives.inspect)
    by (cases cs) (auto simp: peek_def dec derives.skip reading_pop)
qed

lemma lexical_derives_aux:
  assumes ok: "well_formed G" and bound: "length ts + length xs + 1 \<le> n"
  shows "derives n (lexical G) (reading G xs ts) []
    (reading G [] (rev (line_scan (pending_line ts) xs) @ ts))"
  using bound
proof (induction xs arbitrary: ts rule: length_induct)
  case (1 xs)
  have room: "length ts < n" using "1.prems" by simp
  show ?case
  proof (cases xs)
    case Nil
    have inj: "inj (token_code G)" using ok unfolding well_formed_def by blast
    show ?thesis unfolding Nil lexical_def lexical_end_def
      apply (rule derives_seq0[OF derives.stop], simp add: peek_def)
      apply (rule derives.inspect)
      using room by (cases ts) (auto simp: peek_def reading_tokens[OF ok] pending_line_def scan_end_def
        inj_eq[OF inj] derives.skip intro: reading_push[OF ok])
  next
    case (Cons c cs)
    have shorter: "length (after_token c cs) < length xs" using after_token_short[of c cs] Cons by simp
    have cap: "length (input_token c # ts) + length (after_token c cs) + 1 \<le> n"
      using "1.prems" after_token_short[of c cs] Cons by simp
    note tail = "1.IH"[rule_format, OF shorter cap]
    show ?thesis unfolding Cons token_cons rev.simps append_assoc append_Cons append_Nil lexical_def
      by (rule prepend_repetition[OF lexical_step_derives[OF ok room] tail[unfolded lexical_def]])
        (use shorter in \<open>simp_all add: peek_def Cons\<close>)
  qed
qed

theorem lexical_derives:
  assumes ok: "well_formed G" and room: "length xs + 1 \<le> n"
  shows "derives n (lexical G) (input_attributes G xs) [] (inherited G xs)"
proof -
  have raw: "reading G xs [] = input_attributes G xs" by (auto simp: fun_eq_iff reading_def input_attributes_def)
  have tokens: "reading G [] (rev (line_tokens xs)) = inherited G xs"
    using ok by (auto simp: reading_def inherited_def well_formed_def fun_eq_iff rev_map)
  show ?thesis using lexical_derives_aux[OF ok, of "[]" xs n] room
    by (simp add: pending_line_def raw tokens line_tokens_def[symmetric])
qed

lemma entry_derives_iff:
  assumes ok: "well_formed G" and room: "length xs + 1 \<le> n"
  shows "derives n (entry G) (input_attributes G xs) ys t \<longleftrightarrow> derives n (start_phrase G) (inherited G xs) ys t"
proof -
  note scan = lexical_derives[OF ok room]
  show ?thesis
  proof
    assume whole: "derives n (entry G) (input_attributes G xs) ys t"
    obtain u r v where split: "ys = u @ v" "derives n (lexical G) (input_attributes G xs) u r"
        "derives n (start_phrase G) r v t"
      using whole unfolding entry_def by (cases rule: derives.cases) auto
    have "u = [] \<and> r = inherited G xs"
      using scan split(2) derive_deterministic[of "lexical G"] unfolding derives_iff deterministic_def by blast
    then show "derives n (start_phrase G) (inherited G xs) ys t" using split by simp
  next
    show "derives n (start_phrase G) (inherited G xs) ys t \<Longrightarrow> derives n (entry G) (input_attributes G xs) ys t"
      unfolding entry_def by (rule derives_seq0[OF scan])
  qed
qed

lemma translates_within:
  assumes room: "length xs \<le> n"
  shows "(\<exists>b. translates G xs ys b \<and> b \<le> n) \<longleftrightarrow> (\<exists>t. derives n (entry G) (input_attributes G xs) ys t)"
  unfolding translates_def meaning_def derives_iff using room by (metis max.bounded_iff)

theorem source_budget_iff:
  assumes ok: "well_formed G" and room: "length xs + 1 \<le> n"
  shows "(\<exists>b. translates G xs ys b \<and> b \<le> n) \<longleftrightarrow> (\<exists>t. derives n (start_phrase G) (inherited G xs) ys t)"
proof -
  have "length xs \<le> n" using room by simp
  show ?thesis by (simp only: translates_within[OF \<open>length xs \<le> n\<close>] entry_derives_iff[OF ok room])
qed

end
