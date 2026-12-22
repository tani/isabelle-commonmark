theory Lex_Literals_Agreement
  imports CommonMark_Tape.Tape_Lex_Literals Lex_Bank_Agreement Short_Lex_Agreement
begin

lemma lx_paints_break:
  "paints rs [Dual (Mark BreakTag) (Verbatim (scalar_of 32)), Normal (Verbatim (scalar_of 10))] [HardBreak]"
  unfolding paints_def
  by (intro conjI exI[of _ "[Direct (Mark BreakTag), Direct (Verbatim (scalar_of 10))]"])
     (simp_all add: expands.direct expands.nil)

lemma lx_pieces_text: "pieces_on rs [cvi_text s] (short_cells [cvi_text s])"
proof -
  have "pieces_on rs [Node (Text s)] (finished (map literal s) @ [])"
    by (rule pieces_on.node[OF paints_literal pieces_on.nil])
  then show ?thesis by (simp add: short_cells_def short_text_def cvi_text_def)
qed

lemma lx_pieces_break: "pieces_on rs [Node HardBreak] (short_cells [Node HardBreak])"
  by (simp only: short_cells_hard_break; rule pieces_on.node[OF lx_paints_break pieces_on.nil, simplified])


lemma lx_pieces_plain: "pieces_on rs [Node (Text s)] (finished (map literal s))"
  using lx_pieces_text[of rs s] by (simp add: cvi_text_def short_cells_def short_text_def)

lemma lx_pieces_one [simp]: "pieces_on rs [Node (Text [c])] [DoneCell (literal c)]"
  using lx_pieces_plain[of rs "[c]"] by simp

lemma lx_entity_shape:
  assumes "entity_at (cvi_amp # xs) = Some (d,rest)"
  shows "length d \<le> 2" "length rest < length (cvi_amp # xs)"
proof -
  obtain p where p: "cvi_amp # xs = p @ rest" "spec_entity p d"
    using entity_at_sound[OF assms] by blast
  show "length d \<le> 2" by (rule short_entity_bound[OF p(2)])
  have "p \<noteq> []" using p(2) by cases (simp_all add: ascii_def)
  with p show "length rest < length (cvi_amp # xs)" by simp
qed

lemma lx_short_shape:
  assumes supported: "short_supported c" and lex: "cvi_lex q (c # xs) = (ps,Some p,rest)"
  shows "pieces_on rs ps (short_cells ps) \<and> length (short_cells ps) \<le> 2 \<and> length rest < length (c # xs)"
proof (cases "c = cvi_bslash")
  case True
  have drop_bound: "length (dropWhile horizontal ys) < Suc (Suc (length ys))" for ys
    using length_dropWhile_le[of horizontal ys] by arith
  from True show ?thesis using lex lx_pieces_text lx_pieces_break drop_bound
    by (cases xs; auto simp: short_backslash_lex short_cells_def short_text_def cvi_text_def short_break_def split: if_splits)
next
  case bs: False
  show ?thesis
  proof (cases "c = cvi_amp")
    case True
    then show ?thesis using lex lx_pieces_text lx_entity_shape[of xs] 
      by (cases "entity_at (cvi_amp # xs)")
         (auto simp: short_amp_lex short_cells_def short_text_def cvi_text_def intro: lx_pieces_plain[simplified] split: prod.splits)
  next
    case am: False
    have ord: "c \<noteq> cvi_tick" "c \<noteq> cvi_bslash" "c \<noteq> cvi_amp" "c \<noteq> cvi_lt"
      "c \<noteq> cvi_star" "c \<noteq> cvi_under" "\<not> horizontal c" "c \<noteq> cvi_lf"
      using supported bs am by (auto simp: short_supported_def)
    show ?thesis using lex short_fallback_lex[OF ord, of q xs] lx_pieces_text[of rs "[c]"]
      by (auto simp: short_cells_def short_text_def cvi_text_def)
  qed
qed


theorem lx_literals_correct:
  assumes cap: "length (c # xs) \<le> n" and room: "32 \<le> n" and supported: "short_supported c"
  shows "lx_correct lx_literals n rs q (c # xs)"
proof -
  obtain ps p rest where lex: "cvi_lex q (c # xs) = (ps, Some p, rest)"
    by (rule short_lex_previous_exists[OF supported])
  have shape: "pieces_on rs ps (short_cells ps)" "length (short_cells ps) \<le> 2"
    "length rest < length (c # xs)"
    using lx_short_shape[OF supported lex, of rs] by blast+
  have bound: "length (short_cells ps) \<le> 32 * (length (c # xs) - length rest)"
    using shape(2,3) by arith
  have run0: "runs n (short_lex LSrc LOut LPrev lchar LChar LPiece) (lx_at (c # xs) None []) []
    ((lx_at (c # xs) None [])(LSrc := map LChar rest, LOut := rev (map LPiece (short_cells ps)) @ lx_at (c # xs) None [] LOut, LPrev := [LChar p]))"
    by (rule short_lex_agreement[where enc=LChar and q=q and xs=xs])
       (use cap room supported lex in simp_all)
  have run1: "runs n (short_lex LSrc LOut LPrev lchar LChar LPiece) (lx_at (c # xs) None []) []
    (lx_at rest (Some p) (short_cells ps))"
    using run0 by (simp add: lx_at_def fun_upd_twist)
  have run: "runs n lx_literals (lx_at (c # xs) q []) [] (lx_at rest (Some p) (short_cells ps))"
    unfolding lx_literals_def by (rule runs_seq0[OF lx_clear run1])
  show ?thesis unfolding lx_correct_def using lex shape(1) bound run by auto
qed

end
