theory Lexeme_Backticks_Correct
  imports Lexer_Contract Code_Span_Correct CommonMark_Grammar.Lexeme_Backticks
begin

lemma lx_span_pick_lane:
  "lx_span_pick j = Some i \<longleftrightarrow> j = lx_span_lane i"
  by (cases j; cases i; simp)

lemma lx_span_relocated:
  assumes head: "xs = cvi_tick # r" and cap: "length xs \<le> n"
    and lex: "cvi_lex q xs = (ps,p,rest)"
  shows "derives n (relocate lx_span_lane LChar lchar (code_span span_tick))
    (lx_at xs None []) []
    (place lx_span_pick LChar (lx_at xs None [])
      (span_final (span_start xs) rest (span_payload ps)
        (if span_ok ps then [span_tick] else [])))"
proof -
  have run: "derives n (code_span span_tick) (span_start xs) []
    (span_final (span_start xs) rest (span_payload ps)
      (if span_ok ps then [span_tick] else []))"
    by (rule code_span_start_derives[OF head cap lex])
  show ?thesis
  proof (rule relocate_at[OF lx_span_pick_lane _ _ run])
    fix x show "lchar (LChar x) = x" by simp
  next
    fix i show "lx_at xs None [] (lx_span_lane i) = map LChar (span_start xs i)"
      by (cases i; simp add: span_start_def)
  qed
qed


lemma lx_paints_code:
  "paints rs (Normal (Mark CodeOpen) # map literal s @ [Normal (Mark CodeClose)]) [CodeSpan s]"
proof -
  let ?es = "[Mark CodeOpen] @ map Glyph s @ [Mark CodeClose]"
  have pk: "(pack (map Direct ?es) :: unit symbol list) =
      normal_word (Normal (Mark CodeOpen) # map literal s @ [Normal (Mark CodeClose)])"
    by (induction s) simp_all
  have pl: "plain_word (Normal (Mark CodeOpen) # map literal s @ [Normal (Mark CodeClose)]) = map Glyph s"
    by (induction s) simp_all
  have e: "expands rs (map Direct ?es) ?es" by (rule expands_direct)
  show ?thesis using pk pl e
    by (auto simp: paints_def intro!: exI[where x="map Direct ?es"])
qed


lemma lx_tick_route:
  assumes a: "s LA = map LChar xs" and b: "s LOut = ys"
    and cap: "length ys + length xs \<le> n"
  shows "derives n (route LA LOut lx_tick_ink) s []
    (s(LA := [], LOut := rev (map (LPiece \<circ> DoneCell \<circ> literal) xs) @ ys))"
proof -
  have conv: "concat (map lx_tick_ink (map LChar xs)) = map (LPiece \<circ> DoneCell \<circ> literal) xs"
    by (induction xs) (simp_all add: lx_tick_ink_def)
  have bound: "length (s LOut) + length (concat (map lx_tick_ink (s LA))) \<le> n"
    using cap by (simp only: a b conv length_map)
  have run: "derives n (route LA LOut lx_tick_ink) s []
      (s(LA := [], LOut := rev (concat (map lx_tick_ink (s LA))) @ s LOut))"
    by (rule route_derives) (use bound in simp_all)
  show ?thesis using run by (simp only: a b conv)
qed


definition lx_tick_word :: "bool \<Rightarrow> source \<Rightarrow> piece_cell list" where
  "lx_tick_word ok s = (if ok then [DoneCell (Normal (Mark CodeOpen))] else []) @
    finished (map literal s) @ (if ok then [DoneCell (Normal (Mark CodeClose))] else [])"

lemma lx_tick_word_pieces:
  "pieces_on rs [Node (if ok then CodeSpan s else Text s)] (lx_tick_word ok s)"
proof (cases ok)
  case True
  have "pieces_on rs [Node (CodeSpan s)] (finished (Normal (Mark CodeOpen) # map literal s @ [Normal (Mark CodeClose)]))"
    using pieces_on.node[OF lx_paints_code[of rs s] pieces_on.nil] by simp
  then show ?thesis using True by (simp add: lx_tick_word_def)
next
  case False
  have "pieces_on rs [Node (Text s)] (finished (map literal s))"
    using pieces_on.node[OF paints_literal[of rs s] pieces_on.nil] by simp
  then show ?thesis using False by (simp add: lx_tick_word_def)
qed


lemma lx_tick_finish:
  assumes cap: "length body + 2 \<le> n"
    and s_def: "s = (lx_at rest None [])(LA := map LChar body,
      LF := (if ok then [LChar span_tick] else []))"
  shows "derives n (Predict (\<lambda>v. if v LF = None then Silent
      else Store LOut (LPiece (DoneCell (Normal (Mark CodeOpen))))) ;;
    route LA LOut lx_tick_ink ;;
    Predict (\<lambda>v. if v LF = None then Silent
      else Store LOut (LPiece (DoneCell (Normal (Mark CodeClose))))) ;;
    clear_stack LF ;; Store LPrev (LChar span_tick)) s []
      (lx_at rest (Some span_tick) (lx_tick_word ok body))"
proof -
  let ?op = "LPiece (DoneCell (Normal (Mark CodeOpen)))"
  let ?cl = "LPiece (DoneCell (Normal (Mark CodeClose)))"
  define t where "t = s(LOut := (if ok then [?op] else []))"
  define u where "u = t(LA := [], LOut := rev (map (LPiece \<circ> DoneCell \<circ> literal) body) @ t LOut)"
  define v where "v = u(LOut := (if ok then ?cl # u LOut else u LOut))"
  have init: "derives n (Predict (\<lambda>v. if v LF = None then Silent else Store LOut ?op)) s [] t"
  proof (cases ok)
    case True
    have put: "derives n (Store LOut ?op) s [] t"
      using scalar_put[where s=s and i=LOut and n=n and a="?op"] cap True
      by (simp add: t_def s_def)
    show ?thesis by (rule derives.inspect) (use put in \<open>simp add: s_def peek_def True\<close>)
  next
    case False
    have eq: "t = s" by (auto simp: t_def s_def False fun_eq_iff)
    show ?thesis by (rule derives.inspect) (simp add: s_def peek_def False eq derives.skip)
  qed
  have route: "derives n (route LA LOut lx_tick_ink) t [] u"
    unfolding u_def by (rule lx_tick_route) (use cap in \<open>simp_all add: t_def s_def\<close>)
  have close: "derives n (Predict (\<lambda>v. if v LF = None then Silent else Store LOut ?cl)) u [] v"
  proof (cases ok)
    case True
    have room: "length (u LOut) < n" using cap by (simp add: u_def t_def s_def True)
    have put: "derives n (Store LOut ?cl) u [] v"
      using scalar_put[where s=u and i=LOut and n=n and a="?cl", OF room] by (simp add: v_def True)
    show ?thesis by (rule derives.inspect) (use put in \<open>simp add: u_def t_def s_def peek_def True\<close>)
  next
    case False
    show ?thesis by (rule derives.inspect) (simp add: u_def t_def s_def v_def peek_def False derives.skip)
  qed
  have clear: "derives n (clear_stack LF) v [] (v(LF := []))" by (rule clear_stack_derives)
  have prev: "derives n (Store LPrev (LChar span_tick)) (v(LF := [])) [] ((v(LF := []))(LPrev := [LChar span_tick]))"
    using scalar_put[where s="v(LF := [])" and i=LPrev and n=n and a="LChar span_tick"] cap
    by (simp add: v_def u_def t_def s_def)
  have eq: "(v(LF := []))(LPrev := [LChar span_tick]) = lx_at rest (Some span_tick) (lx_tick_word ok body)"
    by (cases ok; auto simp: v_def u_def t_def s_def lx_at_def lx_tick_word_def fun_eq_iff rev_map)
  show ?thesis unfolding eq[symmetric]
    by (rule derives_seq0[OF init derives_seq0[OF route derives_seq0[OF close derives_seq0[OF clear prev]]]])
qed


lemma lx_code_text_size: "length (cvi_code_text s) \<le> length s"
  unfolding cvi_code_text_def Let_def by (cases s) (auto split: if_splits)

lemma lx_tick_lex_shape:
  assumes head: "xs = cvi_tick # r" and lex: "cvi_lex q xs = (ps,p,rest)"
  shows "p = Some cvi_tick"
    "ps = [Node (if span_ok ps then CodeSpan (span_payload ps) else Text (span_payload ps))]"
    "length (span_payload ps) + 2 \<le> 32 * (length xs - length rest)"
proof -
  let ?P = "\<lambda>x. x = cvi_tick"
  let ?a = "takeWhile ?P xs"
  let ?z = "dropWhile ?P xs"
  have pos: "0 < length ?a" using head by simp
  have part: "length ?a + length ?z = length xs"
    by (metis length_append takeWhile_dropWhile_id)
  have rep: "?a = replicate (length ?a) cvi_tick" by (rule tick_prefix_replicate)
  have eq: "cvi_lex q xs = (case cvi_close_run (length ?a) [] ?z of
      None \<Rightarrow> ([cvi_text ?a], Some cvi_tick, ?z)
    | Some (b,t) \<Rightarrow> ([Node (CodeSpan (cvi_code_text b))], Some cvi_tick, t))"
    using head rep by (simp add: cvi_lex_def Let_def split: option.splits prod.splits)
  show "p = Some cvi_tick"
    using eq lex by (cases "cvi_close_run (length ?a) [] ?z"; auto split: prod.splits)
  show "ps = [Node (if span_ok ps then CodeSpan (span_payload ps) else Text (span_payload ps))]"
    using eq lex by (cases "cvi_close_run (length ?a) [] ?z"; auto simp: cvi_text_def split: prod.splits)
  show "length (span_payload ps) + 2 \<le> 32 * (length xs - length rest)"
  proof (cases "cvi_close_run (length ?a) [] ?z")
    case None
    then have id: "ps = [cvi_text ?a]" "rest = ?z" using eq lex by auto
    show ?thesis using part pos unfolding id by (simp add: cvi_text_def; linarith)
  next
    case (Some pair)
    obtain b t where pair: "pair = (b,t)" by (cases pair) auto
    have cr: "cvi_close_run (length ?a) [] ?z = Some (b,t)" using Some pair by simp
    have bound: "length b + length t \<le> length ?z" using cvi_close_run_size[OF cr] by simp
    have sz: "length (cvi_code_text b) \<le> length b" by (rule lx_code_text_size)
    have id: "ps = [Node (CodeSpan (cvi_code_text b))]" "rest = t" using eq lex cr by auto
    show ?thesis using bound sz part pos unfolding id by (simp; linarith)
  qed
qed


theorem lx_ticks_correct:
  assumes cap: "32 * length (c # xs) \<le> n" and minimum: "32 \<le> n" and tick: "c = cvi_tick"
  shows "lx_correct lx_ticks n rs q (c # xs)"
proof (unfold lx_correct_def, intro allI impI)
  fix ps p rest
  assume lex: "cvi_lex q (c # xs) = (ps,p,rest)"
  let ?src = "c # xs"
  let ?body = "span_payload ps"
  let ?ok = "span_ok ps"
  let ?w = "lx_tick_word ?ok ?body"
  have head: "?src = cvi_tick # xs" using tick by simp
  have facts: "p = Some cvi_tick"
    "ps = [Node (if ?ok then CodeSpan ?body else Text ?body)]"
    "length ?body + 2 \<le> 32 * (length ?src - length rest)"
    by (rule lx_tick_lex_shape[OF head lex])+
  have capacity: "length ?src \<le> n" using cap by linarith
  have bcap: "length ?body + 2 \<le> n" using facts(3) cap by linarith
  have pieces: "pieces_on rs ps ?w" using lx_tick_word_pieces[of rs ?ok ?body] facts(2) by simp
  have size: "length ?w \<le> 32 * (length ?src - length rest)"
    using facts(3) by (cases ?ok; simp add: lx_tick_word_def; linarith)
  let ?s = "(lx_at rest None [])(LA := map LChar ?body,
      LF := (if ?ok then [LChar span_tick] else []))"
  have relocated: "derives n (relocate lx_span_lane LChar lchar (code_span span_tick))
      (lx_at ?src None []) [] ?s"
  proof -
    have eq: "place lx_span_pick LChar (lx_at ?src None [])
      (span_final (span_start ?src) rest ?body (if ?ok then [span_tick] else [])) = ?s"
      by (rule ext; case_tac x; simp add: place_def span_final_def span_start_def lx_at_def)
    show ?thesis using lx_span_relocated[OF head capacity lex] by (simp only: eq)
  qed
  have finish: "derives n (Predict (\<lambda>v. if v LF = None then Silent
      else Store LOut (LPiece (DoneCell (Normal (Mark CodeOpen))))) ;;
    route LA LOut lx_tick_ink ;;
    Predict (\<lambda>v. if v LF = None then Silent
      else Store LOut (LPiece (DoneCell (Normal (Mark CodeClose))))) ;;
    clear_stack LF ;; Store LPrev (LChar span_tick)) ?s []
      (lx_at rest (Some span_tick) ?w)"
    by (rule lx_tick_finish[OF bcap]) simp
  have run: "derives n lx_ticks (lx_at ?src q []) [] (lx_at rest p ?w)"
    unfolding lx_ticks_def
    using derives_seq0[OF lx_clear derives_seq0[OF relocated finish]] facts(1) span_tick_eq by simp
  show "\<exists>w. pieces_on rs ps w \<and> length w \<le> 32 * (length ?src - length rest) \<and>
      derives n lx_ticks (lx_at ?src q []) [] (lx_at rest p w)"
    using pieces size run by blast
qed

end
