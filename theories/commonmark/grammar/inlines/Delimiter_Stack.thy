theory Delimiter_Stack
  imports Inline_Pieces Lookahead_Window
begin

section \<open>Physical delimiter stacks\<close>

datatype e_lane = EInput | EStack | EPending | EReg | EBack
instance e_lane :: finite
proof
  have e: "UNIV = {EInput,EStack,EPending,EReg,EBack}" by (rule UNIV_eq_I; case_tac x; simp)
  show "finite (UNIV :: e_lane set)" by (subst e) simp
qed

type_synonym e_phrase = "(e_lane,piece_cell,scalar) phrase"
type_synonym e_store = "(e_lane,piece_cell) store"

definition e_at :: "piece_cell list \<Rightarrow> piece_cell list \<Rightarrow> piece_cell list \<Rightarrow> piece_cell list \<Rightarrow> piece_cell list \<Rightarrow> e_store" where
  "e_at xs s p r b = (\<lambda>i. case i of EInput \<Rightarrow> xs | EStack \<Rightarrow> s | EPending \<Rightarrow> p | EReg \<Rightarrow> r | EBack \<Rightarrow> b)"

abbreviation e_idle where "e_idle xs s \<equiv> e_at xs s [] [] []"
abbreviation e_pending where
  "e_pending xs s d r m co \<equiv> e_at xs s (replicate m RunUnit) [RunHead (Desc d r co True)] []"

lemma e_rows [simp]:
  "e_at xs s p r b EInput = xs" "e_at xs s p r b EStack = s" "e_at xs s p r b EPending = p"
  "e_at xs s p r b EReg = r" "e_at xs s p r b EBack = b"
  by (simp_all add: e_at_def)

lemma e_updates [simp]:
  "(e_at xs s p r b)(EInput := t) = e_at t s p r b"
  "(e_at xs s p r b)(EStack := t) = e_at xs t p r b"
  "(e_at xs s p r b)(EPending := t) = e_at xs s t r b"
  "(e_at xs s p r b)(EReg := t) = e_at xs s p t b"
  "(e_at xs s p r b)(EBack := t) = e_at xs s p r t"
  by (rule ext; case_tac x; simp)+

abbreviation e_shelve where
  "e_shelve d r m co cc \<equiv> (if co then replicate m (OpenUnit d r cc) @ [Bottom] else replicate m (DoneCell (literal d)))"

abbreviation e_tag where "e_tag strong first \<equiv> DoneCell (Normal (Mark (if strong then
    (if first then StrongOpen else StrongClose) else if first then EmOpen else EmClose)))"

abbreviation settled where "settled xs \<equiv> concat (map settle xs)"

end
