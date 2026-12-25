theory Lexical_Pass
  imports RTG.Denotational_Grammar Block_Bank Page_Bank RTG.RTG_Syntax
begin

section \<open>The CommonMark input alphabet\<close>

text \<open>Line boundaries and NUL replacement are specific to this grammar.
  A CR consumes a following LF in the same iteration. Only a nonempty
  unterminated line gets an extra boundary at end of input.\<close>

type_synonym cm_lane = "page_lane + bk_lane"
type_synonym cm_cell = "page_cell + bk_cell"
type_synonym cm_store = "(cm_lane,cm_cell) store"

abbreviation raw_char :: "scalar \<Rightarrow> cm_cell" where "raw_char c \<equiv> Inr (BkChar c)"
abbreviation line_cell :: "line_token \<Rightarrow> cm_cell" where "line_cell t \<equiv> Inr (BkToken t)"

fun raw_value :: "cm_cell \<Rightarrow> scalar" where
  "raw_value (Inr (BkChar c)) = c" | "raw_value _ = scalar_of 0"

rtg_token input_token :: "scalar \<Rightarrow> line_token" where
  "input_token c" ::=
    "(if point c = 13 \<or> point c = 10 then LineEnd else UnitChar (scan_char c))"
rtg_end

rtg_fragment lexical_step :: "(cm_lane,cm_cell,scalar) phrase" where
  "lexical_step" ::=
    inspect "v" (
      case_top "v (Inr BkLine)"
        on "None" (empty)
        on "Some a" (
          let_top "c" "raw_value a" (
            pop "Inr BkLine"
            if_top "\<lambda>w. point c = 13 \<and> map_option (point \<circ> raw_value) (w (Inr BkLine)) = Some 10" (
              pop "Inr BkLine"
            ) else_top (
              empty)
            push "Inr BkStream" "line_cell (input_token c)")))
rtg_end

rtg_fragment lexical_end :: "(cm_lane,cm_cell,scalar) phrase" where
  "lexical_end" ::=
    inspect "v" (
      case_top "v (Inr BkStream)"
        on "None" (empty)
        on "Some a" (
          when_top "a = line_cell LineEnd" (empty)
          otherwise_top (push "Inr BkStream" "line_cell LineEnd")))
rtg_end

rtg_fragment lexical :: "(cm_lane,cm_cell,scalar) phrase" where
  "lexical" ::=
    while "\<lambda>v. v (Inr BkLine) \<noteq> None" decreases "Inr BkLine" (lexical_step)
    lexical_end
rtg_end

section \<open>Line tokens as a derived attribute\<close>

definition inherited :: "source \<Rightarrow> cm_store" where
  "inherited xs = (\<lambda>i. if i = Inr BkStream then rev (map line_cell (line_tokens xs)) else [])"

definition reading :: "source \<Rightarrow> line_token list \<Rightarrow> cm_store" where
  "reading xs ts = (\<lambda>i. if i = Inr BkLine then map raw_char xs
    else if i = Inr BkStream then map line_cell ts else [])"

rtg_token pending_line :: "line_token list \<Rightarrow> scan_mode" where
  "pending_line ts" ::=
    "(if ts = [] \<or> hd ts = LineEnd then AtStart else InLine)"
rtg_end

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

lemma reading_raw [simp]: "reading xs ts (Inr BkLine) = map raw_char xs"
  by (simp add: reading_def)

lemma reading_tokens:
  "reading xs ts (Inr BkStream) = map line_cell ts"
  by (auto simp: reading_def)

lemma reading_pop:
  "derives n (Discard (Inr BkLine)) (reading (c # cs) ts) [] (reading cs ts)"
proof -
  have eq: "(reading (c # cs) ts)(Inr BkLine := map raw_char cs) = reading cs ts"
    by (auto simp: fun_eq_iff reading_def)
  show ?thesis using scalar_toss[where s="reading (c # cs) ts" and i="Inr BkLine"
    and a="raw_char c" and xs="map raw_char cs" and n=n] by (simp add: eq)
qed

lemma reading_push:
  assumes room: "length ts < n"
  shows "derives n (Store (Inr BkStream) (line_cell a)) (reading cs ts) [] (reading cs (a # ts))"
proof -
  have cap: "length (reading cs ts (Inr BkStream)) < n" by (simp add: reading_tokens room)
  have eq: "(reading cs ts)(Inr BkStream := line_cell a # reading cs ts (Inr BkStream)) =
      reading cs (a # ts)" by (auto simp: fun_eq_iff reading_def)
  show ?thesis by (rule scalar_put[where i="Inr BkStream" and s="reading cs ts" and a="line_cell a", OF cap, unfolded eq])
qed

lemma lexical_step_derives:
  assumes room: "length ts < n"
  shows "derives n lexical_step (reading (c # cs) ts) []
      (reading (after_token c cs) (input_token c # ts))"
proof -
  show ?thesis
    unfolding lexical_step_def
    apply (rule derives.inspect, simp only: peek_def reading_raw list.map list.case option.case raw_value.simps Let_def)
    apply (rule derives_seq0[OF reading_pop])
    apply (rule derives_seq_end[OF _ reading_push[OF room]])
    apply (rule derives.inspect)
    by (cases cs) (auto simp: peek_def derives.skip reading_pop)
qed

lemma lexical_derives_aux:
  assumes bound: "length ts + length xs + 1 \<le> n"
  shows "derives n lexical (reading xs ts) []
    (reading [] (rev (line_scan (pending_line ts) xs) @ ts))"
  using bound
proof (induction xs arbitrary: ts rule: length_induct)
  case (1 xs)
  have room: "length ts < n" using "1.prems" by simp
  show ?case
  proof (cases xs)
    case Nil
    have inj: "inj line_cell" by (simp add: inj_def)
    show ?thesis unfolding Nil lexical_def lexical_end_def
      apply (rule derives_seq0[OF derives.stop], simp add: peek_def)
      apply (rule derives.inspect)
      using room by (cases ts) (auto simp: peek_def reading_tokens pending_line_def scan_end_def
        inj_eq[OF inj] derives.skip intro: reading_push)
  next
    case (Cons c cs)
    have shorter: "length (after_token c cs) < length xs" using after_token_short[of c cs] Cons by simp
    have cap: "length (input_token c # ts) + length (after_token c cs) + 1 \<le> n"
      using "1.prems" after_token_short[of c cs] Cons by simp
    note tail = "1.IH"[rule_format, OF shorter cap]
    show ?thesis unfolding Cons token_cons rev.simps append_assoc append_Cons append_Nil lexical_def
      by (rule prepend_repetition[OF lexical_step_derives[OF room] tail[unfolded lexical_def]])
        (use shorter in \<open>simp_all add: peek_def Cons\<close>)
  qed
qed

theorem lexical_derives:
  assumes room: "length xs + 1 \<le> n"
  shows "derives n lexical (reading xs []) [] (inherited xs)"
proof -
  have tokens: "reading [] (rev (line_tokens xs)) = inherited xs"
    by (auto simp: reading_def inherited_def fun_eq_iff rev_map)
  show ?thesis using lexical_derives_aux[of "[]" xs n] room
    by (simp add: pending_line_def tokens line_tokens_def[symmetric])
qed

end
