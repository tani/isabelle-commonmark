theory Lexeme_Runs_Correct
  imports CommonMark_Grammar.Lexeme_Runs Lexer_Contract Delimiter_Run_Correct Lexeme_Space_Correct
begin

interpretation lx_agree: delim_codec LChar lchar LRes lres LDesc ldesc
  by standard simp_all

lemma pieces_single: "paints rs w [i] \<Longrightarrow> pieces_on rs [Node i] (finished w)"
  using pieces_on.node[of rs w i "[]" "[]"] pieces_on.nil[of rs] by simp

lemma lx_blank_pieces:
  "pieces_on rs (lex_space_pieces c r) (finished (lx_blank_ink c r))"
proof (cases r)
  case Space_End then show ?thesis by (simp add: lex_space_pieces_def pieces_on.nil)
next
  case Space_Literal
  have "paints rs [literal c] [Text [c]]" using paints_literal[of rs "[c]"] by simp
  then have "pieces_on rs [Node (Text [c])] (finished [literal c])" by (rule pieces_single)
  then show ?thesis using Space_Literal by (simp add: lex_space_pieces_def cvi_text_def)
next
  case Space_Soft
  have "paints rs [Dual (Verbatim (scalar_of 10)) (Verbatim (scalar_of 32))] [SoftBreak]"
    by (auto simp: paints_def intro!: exI[where x="[Direct (Verbatim (scalar_of 10))]"] expands.direct expands.nil)
  then have "pieces_on rs [Node SoftBreak] (finished [Dual (Verbatim (scalar_of 10)) (Verbatim (scalar_of 32))])" by (rule pieces_single)
  then show ?thesis using Space_Soft by (simp add: lex_space_pieces_def)
next
  case Space_Hard
  have "paints rs [Normal (Mark BreakTag), Dual (Verbatim (scalar_of 10)) (Verbatim (scalar_of 32))] [HardBreak]"
    by (auto simp: paints_def intro!: exI[where x="[Direct (Mark BreakTag), Direct (Verbatim (scalar_of 10))]"] expands.direct expands.nil)
  then have "pieces_on rs [Node HardBreak] (finished [Normal (Mark BreakTag), Dual (Verbatim (scalar_of 10)) (Verbatim (scalar_of 32))])" by (rule pieces_single)
  then show ?thesis using Space_Hard by (simp add: lex_space_pieces_def)
qed

lemma lx_blank_finish:
  fixes rest q r
  assumes "2 \<le> n"
  defines "s \<equiv> (lx_at rest q [])(LB := [LSpace r])"
  shows "derives n (Discard LB ;; clear_stack LPrev ;;
      Store LPrev (LChar (lex_space_prev c r)) ;;
      pushes LOut (map (LPiece \<circ> DoneCell) (lx_blank_ink c r))) s []
      (lx_at rest (Some (lex_space_prev c r)) (finished (lx_blank_ink c r)))"
proof -
  have eq: "(lx_at rest q [])(LB := []) = lx_at rest q []"
    by (rule ext; simp add: lx_at_def fun_upd_twist)
  have a: "derives n (Discard LB) s [] (lx_at rest q [])"
    using scalar_toss[where s=s and i=LB and a="LSpace r" and xs="[]" and n=n]
    by (simp only: s_def fun_upd_same fun_upd_upd eq)
  have b: "derives n (clear_stack LPrev) (lx_at rest q []) [] (lx_at rest None [])"
    by (rule lx_clear)
  have c: "derives n (Store LPrev (LChar (lex_space_prev c r))) (lx_at rest None []) []
    (lx_at rest (Some (lex_space_prev c r)) [])"
    using scalar_put[where s="lx_at rest None []" and i=LPrev and n=n and a="LChar (lex_space_prev c r)"] assms
    by (simp add: lx_at_def fun_upd_twist)
  have d: "derives n (pushes LOut (map (LPiece \<circ> DoneCell) (lx_blank_ink c r)))
    (lx_at rest (Some (lex_space_prev c r)) []) []
    (lx_at rest (Some (lex_space_prev c r)) (finished (lx_blank_ink c r)))"
    using pushes_derives[where s="lx_at rest (Some (lex_space_prev c r)) []" and dst=LOut
      and xs="map (LPiece \<circ> DoneCell) (lx_blank_ink c r)" and n=n] assms
    by (cases r; simp add: lx_at_def fun_upd_twist)
  show ?thesis by (rule derives_seq0[OF a derives_seq0[OF b derives_seq0[OF c d]]])
qed

theorem lx_blanks_correct:
  assumes cap: "length (c # xs) \<le> n" and size: "32 \<le> n"
    and lead: "horizontal c \<or> c = cvi_lf"
  shows "lx_correct lx_blanks n rs q (c # xs)"
proof -
  let ?r = "fst (lex_space_of (c # xs))"
  let ?rest = "snd (lex_space_of (c # xs))"
  let ?w = "finished (lx_blank_ink c ?r)"
  have short: "length ?rest < length (c # xs)" by (rule lex_space_of_shorter) simp
  have cap': "length (c # xs) \<le> n" using cap by arith
  have scan: "derives n (lex_space LSrc LA LB lchar LSpace) (lx_at (c # xs) q []) []
    ((lx_at ?rest q [])(LB := [LSpace ?r]))"
    using lex_space_derives[where i=LSrc and j=LA and u=LB and dec=lchar and enc=LChar
      and s="lx_at (c # xs) q []" and xs="c # xs" and code=LSpace and n=n] cap' size
    by (simp add: lx_at_def fun_upd_twist)
  have finish: "derives n (Discard LB ;; clear_stack LPrev ;;
      Store LPrev (LChar (lex_space_prev c ?r)) ;;
      pushes LOut (map (LPiece \<circ> DoneCell) (lx_blank_ink c ?r)))
    ((lx_at ?rest q [])(LB := [LSpace ?r])) []
    (lx_at ?rest (Some (lex_space_prev c ?r)) ?w)"
    by (rule lx_blank_finish) (use size in simp)
  have inp: "derives n lx_blanks (lx_at (c # xs) q []) []
    (lx_at ?rest (Some (lex_space_prev c ?r)) ?w)"
    unfolding lx_blanks_def
    by (rule derives.inspect) (simp add: peek_def; rule derives_seq0[OF scan]; rule derives.inspect;
        use finish in \<open>simp add: peek_def lx_at_def\<close>)
  have bound: "length ?w \<le> 32 * (length (c # xs) - length ?rest)"
    using short by (cases ?r; simp; arith)
  show ?thesis unfolding lx_correct_def
    using lex_space_cvi_lex[OF lead, where q=q and r=xs] lx_blank_pieces[of rs c ?r] inp bound
    by (auto intro!: exI[of _ ?w])
qed

lemma lx_run_finish_correct:
  fixes rest q m c d
  assumes cap: "Suc m \<le> n"
  defines "s \<equiv> (lx_at rest q [])(LA := replicate m (LChar c), LB := [LDesc d])"
  shows "derives n (lx_run_finish (LChar c)) s []
    (lx_at rest (Some c) (RunHead d # replicate m RunUnit))"
proof -
  define a where "a = (lx_at rest q [])(LA := replicate m (LChar c))"
  define b where "b = a(LOut := [LPiece (RunHead d)])"
  define t where "t = lx_at rest q (RunHead d # replicate m RunUnit)"
  have empty: "a(LB := []) = a"
    by (rule ext; simp add: a_def lx_at_def fun_upd_twist)
  have pop: "derives n (Discard LB) s [] a"
    using scalar_toss[where s=s and i=LB and a="LDesc d" and xs="[]" and n=n]
    by (simp add: s_def a_def[symmetric] empty)
  have put: "derives n (Store LOut (LPiece (RunHead d))) a [] b"
    using scalar_put[where s=a and i=LOut and a="LPiece (RunHead d)" and n=n] cap
    by (simp add: a_def b_def)
  have inspect: "derives n (Predict (\<lambda>v. case v LB of None \<Rightarrow> Silent | Some d \<Rightarrow>
      Discard LB ;; Store LOut (LPiece (RunHead (ldesc d))))) s [] b"
    by (rule derives.inspect) (use derives_seq0[OF pop put] in \<open>simp add: peek_def s_def\<close>)
  have route_eq: "b(LA := [], LOut := replicate m (LPiece RunUnit) @ [LPiece (RunHead d)]) = t"
    by (rule ext; simp add: a_def b_def t_def lx_at_def fun_upd_twist)
  have route: "derives n (route LA LOut (\<lambda>_. [LPiece RunUnit])) b [] t"
    using route_derives[where src=LA and dst=LOut and f="\<lambda>_. [LPiece RunUnit]" and s=b and n=n] cap
    by (simp add: b_def a_def flip: route_eq)
  have clear: "derives n (clear_stack LPrev) t [] (lx_at rest None (RunHead d # replicate m RunUnit))"
    unfolding t_def by (rule lx_clear)
  have final: "derives n (Store LPrev (LChar c)) (lx_at rest None (RunHead d # replicate m RunUnit)) []
      (lx_at rest (Some c) (RunHead d # replicate m RunUnit))"
    using scalar_put[where s="lx_at rest None (RunHead d # replicate m RunUnit)" and i=LPrev and a="LChar c" and n=n] cap
    by (simp add: lx_at_def fun_upd_twist)
  show ?thesis unfolding lx_run_finish_def by (rule derives_seq0[OF inspect derives_seq0[OF route derives_seq0[OF clear final]]])
qed

theorem lx_runs_correct:
  assumes cap: "32 * length (c # xs) \<le> n" and size: "32 \<le> n"
    and delim: "c = cvi_star \<or> c = cvi_under"
  shows "lx_correct lx_runs n rs q (c # xs)"
proof -
  let ?run = "takeWhile (\<lambda>x. x = c) (c # xs)"
  let ?rest = "dropWhile (\<lambda>x. x = c) (c # xs)"
  let ?m = "length ?run"
  let ?co = "run_can_open q c (cvi_head ?rest)"
  let ?cc = "run_can_close q c (cvi_head ?rest)"
  let ?d = "Desc c (residue_of ?m) ?co ?cc"
  let ?w = "run_cells c ?m ?co ?cc"
  have partition: "?m + length ?rest = length (c # xs)"
    by (induction xs) auto
  have pos: "0 < ?m" by simp
  have room: "Suc ?m \<le> n" using cap pos partition by arith
  have cap': "length (c # xs) \<le> n" using cap by arith
  have before: "map_option lchar (peek (lx_at (c # xs) q []) LPrev) = q"
    by (cases q; simp add: peek_def)
  have scan: "derives n (lx_delim.delim_run LSrc LA LB LPrev) (lx_at (c # xs) q []) []
    ((lx_at ?rest q [])(LA := replicate ?m (LChar c), LB := [LDesc ?d]))"
    using delim_codec.delimiter_agreement(1)[OF lx_delim.delim_codec_axioms, where src=LSrc and dst=LA and reg=LB and prev=LPrev
      and s="lx_at (c # xs) q []" and d=c and xs=xs and q=q and n=n, OF _ _ _ _ before _ delim] cap'
    by (simp add: lx_at_def fun_upd_twist)
  have finish: "derives n (lx_run_finish (LChar c))
    ((lx_at ?rest q [])(LA := replicate ?m (LChar c), LB := [LDesc ?d])) []
    (lx_at ?rest (Some c) ?w)"
    using lx_run_finish_correct[where rest="?rest" and q=q and c=c and d="?d", OF room]
    by (simp add: run_cells_def)
  have inp: "derives n lx_runs (lx_at (c # xs) q []) [] (lx_at ?rest (Some c) ?w)"
    unfolding lx_runs_def by (rule derives.inspect) (use derives_seq0[OF scan finish] in \<open>simp only: peek_def lx_rows list.simps option.simps\<close>)
  have pieces: "pieces_on rs [Delims c ?m ?co ?cc] ?w"
  proof -
    have "pieces_on rs (Delims c ?m ?co ?cc # []) (run_cells c ?m ?co ?cc @ [])"
      by (rule pieces_on.run[OF pieces_on.nil])
    then show ?thesis by simp
  qed
  have bound: "length ?w \<le> 32 * (length (c # xs) - length ?rest)"
    using partition pos by (simp add: run_cells_def; arith)
  show ?thesis unfolding lx_correct_def
    using cvi_lex_delimiter[OF delim, where before=q and xs=xs] pieces inp bound
    by (auto intro!: exI[of _ ?w])
qed

end
