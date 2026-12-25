theory Inline_Moves
  imports CommonMark_Grammar.Inline_Pass CommonMark_Attributes.Inline_Attributes
begin

section \<open>One scan step, derived from the dispatch of the grammar\<close>

text \<open>The grammar selects the phrase for a step from the first two source cells
  (@{const i_pick}). The tag of that selection, @{const i_tag_of}, is the only
  dispatch. A step of the scan is an elimination of the tag on the first two
  scalars of the text; there is no second case analysis on scalars. The lexeme and
  bracket-closing contracts @{const cvi_lex} and @{const cvi_close} supply the
  effect of the plain and closing steps.\<close>

rtg_attribute cvi_tag :: "source \<Rightarrow> i_tag" where \<open>
  InlineStart(s) ::= i_tag_of (map ISrc (take 2 s))
\<close>

lemma cvi_ne [simp]:
  "cvi_lbr \<noteq> cvi_rbr" "cvi_rbr \<noteq> cvi_lbr" "cvi_lbr \<noteq> cvi_bang" "cvi_bang \<noteq> cvi_lbr"
  "cvi_bang \<noteq> cvi_rbr" "cvi_rbr \<noteq> cvi_bang"
  by (simp_all add: cvi_defs)

lemma cvi_tag_Nil [simp]: "cvi_tag [] = TagNone"
  by (simp add: cvi_tag_def)

lemma cvi_tag_Cons:
  "cvi_tag (c # r) = (if c = cvi_lbr then TagOpen False
     else if c = cvi_bang \<and> cvi_head r = Some cvi_lbr then TagOpen True
     else if c = cvi_rbr then TagClose else TagPlain)"
proof (cases r)
  case Nil
  then show ?thesis by (simp add: cvi_tag_def cvi_head_def cvi_lbr_def cvi_bang_def cvi_rbr_def)
next
  case (Cons y ys)
  then show ?thesis by (simp add: cvi_tag_def cvi_head_def cvi_lbr_def cvi_bang_def cvi_rbr_def)
qed

lemma i_pick_tag: "i_pick (take 2 (map ISrc s)) = i_alt (cvi_tag s)"
  by (simp add: i_pick_def cvi_tag_def take_map)

rtg_attribute cvi_plain ::
  "scalar option \<Rightarrow> source \<Rightarrow> piece list \<Rightarrow> cvi_bracket list \<Rightarrow>
   scalar option \<times> source \<times> piece list \<times> cvi_bracket list" where \<open>
  PlainInline(q, s, acc, st) ::=
    from (cvi_lex q s) as ((ps, q', s1)) { (q', s1, rev ps @ acc, st) }
\<close>

text \<open>@{text "cvi_move refs q s acc st cfg"}: the local contract of one step. The
  previous scalar is @{text q}, the rest of the text @{text s}, the pieces of the
  group @{text acc} and the open brackets @{text st}; @{text cfg} is the
  configuration after the step. At the end of the text nothing moves.\<close>

rtg_attribute cvi_move ::
  "references \<Rightarrow> scalar option \<Rightarrow> source \<Rightarrow> piece list \<Rightarrow> cvi_bracket list \<Rightarrow>
   scalar option \<times> source \<times> piece list \<times> cvi_bracket list \<Rightarrow> bool" where \<open>
  InlineStep(refs, q, s, acc, st, cfg) ::= result(cfg) {
    match(s) {
      [] => (q, [], acc, st)
    | c # r => match(cvi_tag s) {
        Open: TagOpen img =>
          (Some cvi_lbr, (if img then tl r else r), [],
           Bracket img True (if img then tl r else r) acc # st)
      | Close: TagClose => match(st) {
          [] => cvi_plain q s acc st
        | b # bs => cvi_close refs r b acc bs
        }
      | Plain: _ => cvi_plain q s acc st
      }
    }
  }
\<close>

lemma cvi_move_Nil [simp]:
  "cvi_move refs q [] acc st cfg \<longleftrightarrow> cfg = (q, [], acc, st)"
  by (simp add: cvi_move_def)

lemma cvi_move_Cons:
  "cvi_move refs q (c # r) acc st cfg \<longleftrightarrow> cfg =
    (if c = cvi_lbr then (Some cvi_lbr, r, [], Bracket False True r acc # st)
     else if c = cvi_bang \<and> cvi_head r = Some cvi_lbr then
       (Some cvi_lbr, tl r, [], Bracket True True (tl r) acc # st)
     else if c = cvi_rbr \<and> st \<noteq> [] then cvi_close refs r (hd st) acc (tl st)
     else (case cvi_lex q (c # r) of (ps, q', s1) \<Rightarrow> (q', s1, rev ps @ acc, st)))"
proof (cases "c = cvi_lbr")
  case True
  then show ?thesis by (simp add: cvi_move_def cvi_tag_Cons)
next
  case nl: False
  show ?thesis
  proof (cases "c = cvi_bang \<and> cvi_head r = Some cvi_lbr")
    case True
    then show ?thesis by (simp add: nl cvi_move_def cvi_tag_Cons)
  next
    case nb: False
    show ?thesis
    proof (cases "c = cvi_rbr")
      case True
      then show ?thesis by (cases st) (simp_all add: nl nb cvi_move_def cvi_tag_Cons cvi_plain_def)
    next
      case False
      then show ?thesis by (simp add: nl nb cvi_move_def cvi_tag_Cons cvi_plain_def)
    qed
  qed
qed

lemma cvi_move_unique:
  "cvi_move refs q s acc st cfg \<Longrightarrow> cvi_move refs q s acc st cfg' \<Longrightarrow> cfg = cfg'"
  unfolding cvi_move_def by simp

text \<open>The step of an open bracket, of a closing bracket without an open bracket and
  of a plain lexeme, in the shape used by the individual cases.\<close>

lemma cvi_move_lbr:
  "cvi_move refs q (cvi_lbr # r) acc st cfg \<longleftrightarrow>
    cfg = (Some cvi_lbr, r, [], Bracket False True r acc # st)"
  by (simp add: cvi_move_Cons)

lemma cvi_move_bang:
  assumes "cvi_head r = Some cvi_lbr"
  shows "cvi_move refs q (cvi_bang # r) acc st cfg \<longleftrightarrow>
    cfg = (Some cvi_lbr, tl r, [], Bracket True True (tl r) acc # st)"
  using assms by (simp add: cvi_move_Cons)

lemma cvi_move_rbr_Nil:
  "cvi_move refs q (cvi_rbr # r) acc [] cfg \<longleftrightarrow> cfg = cvi_plain q (cvi_rbr # r) acc []"
  by (simp add: cvi_move_Cons cvi_plain_def)

lemma cvi_move_rbr_Cons:
  "cvi_move refs q (cvi_rbr # r) acc (b # bs) cfg \<longleftrightarrow> cfg = cvi_close refs r b acc bs"
  by (simp add: cvi_move_Cons)

lemma cvi_move_plain:
  assumes "c \<noteq> cvi_lbr" "\<not> (c = cvi_bang \<and> cvi_head r = Some cvi_lbr)"
    "\<not> (c = cvi_rbr \<and> st \<noteq> [])"
  shows "cvi_move refs q (c # r) acc st cfg \<longleftrightarrow> cfg = cvi_plain q (c # r) acc st"
  by (simp add: assms cvi_move_Cons cvi_plain_def)

lemma cvi_move_length:
  assumes "s \<noteq> []" "cvi_move refs q s acc st (q', s', acc', st')"
  shows "length s' < length s"
proof (cases s)
  case Nil
  with assms show ?thesis by simp
next
  case (Cons c r)
  have l: "length r < length s" using Cons by simp
  from assms(2) Cons have eq: "(q', s', acc', st') =
      (if c = cvi_lbr then (Some cvi_lbr, r, [], Bracket False True r acc # st)
       else if c = cvi_bang \<and> cvi_head r = Some cvi_lbr then
         (Some cvi_lbr, tl r, [], Bracket True True (tl r) acc # st)
       else if c = cvi_rbr \<and> st \<noteq> [] then cvi_close refs r (hd st) acc (tl st)
       else (case cvi_lex q (c # r) of (ps, q', s1) \<Rightarrow> (q', s1, rev ps @ acc, st)))"
    by (simp only: cvi_move_Cons)
  show ?thesis
  proof (cases "c = cvi_lbr")
    case True
    with eq l Cons show ?thesis by simp
  next
    case nl: False
    show ?thesis
    proof (cases "c = cvi_bang \<and> cvi_head r = Some cvi_lbr")
      case True
      then obtain r2 where "r = cvi_lbr # r2" by (cases r) (auto simp: cvi_head_def)
      with eq Cons True nl show ?thesis by simp
    next
      case nb: False
      show ?thesis
      proof (cases "c = cvi_rbr \<and> st \<noteq> []")
        case True
        with eq nl nb have "cvi_close refs r (hd st) acc (tl st) = (q', s', acc', st')" by simp
        from cvi_close_length[OF this] l show ?thesis by simp
      next
        case nr: False
        with eq nl nb Cons have "length s' = length (snd (snd (cvi_lex q s)))"
          by (auto split: prod.splits)
        with cvi_lex_length[OF assms(1)] show ?thesis by simp
      qed
    qed
  qed
qed

section \<open>The scan as a relation between local steps\<close>

text \<open>@{text "cvi_runs refs q s acc st out"} holds when a chain of steps satisfying
  @{const cvi_move} takes the configuration to the empty text and unwinding the pending
  brackets yields @{text out}. It is a postcondition of a machine run, not an
  evaluator: nothing below uses it to decide a transition.\<close>

rtg_relation cvi_runs ::
  "references \<Rightarrow> scalar option \<Rightarrow> source \<Rightarrow> piece list \<Rightarrow> cvi_bracket list \<Rightarrow>
   piece list \<Rightarrow> bool" for refs where \<open>
  stop(refs, q, [], acc, st, cvi_unwind acc st) ::= empty
| step(refs, q, c # r, acc, st, out) ::=
    cvi_move refs q (c # r) acc st (q', s', acc', st');
    cvi_runs refs q' s' acc' st' out
\<close>

lemma cvi_runs_nil [simp]: "cvi_runs refs q [] acc st out \<longleftrightarrow> out = cvi_unwind acc st"
  by (auto elim: cvi_runs.cases intro: cvi_runs.stop)

lemma cvi_runs_cons:
  "cvi_runs refs q (c # r) acc st out \<longleftrightarrow>
    (\<exists>q' s' acc' st'. cvi_move refs q (c # r) acc st (q', s', acc', st') \<and>
      cvi_runs refs q' s' acc' st' out)"
proof
  assume "cvi_runs refs q (c # r) acc st out"
  then show "\<exists>q' s' acc' st'. cvi_move refs q (c # r) acc st (q', s', acc', st') \<and>
      cvi_runs refs q' s' acc' st' out"
    by (cases rule: cvi_runs.cases) auto
next
  assume "\<exists>q' s' acc' st'. cvi_move refs q (c # r) acc st (q', s', acc', st') \<and>
      cvi_runs refs q' s' acc' st' out"
  then show "cvi_runs refs q (c # r) acc st out" by (blast intro: cvi_runs.step)
qed

lemma cvi_runs_unique: "cvi_runs refs q s acc st out \<Longrightarrow> cvi_runs refs q s acc st out' \<Longrightarrow> out = out'"
proof (induction arbitrary: out' rule: cvi_runs.induct)
  case (stop q acc st)
  then show ?case by simp
next
  case (step q c r acc st q' s' acc' st' out)
  from step.prems obtain q2 s2 acc2 st2 where mv: "cvi_move refs q (c # r) acc st (q2, s2, acc2, st2)"
    and run: "cvi_runs refs q2 s2 acc2 st2 out'" by (auto simp: cvi_runs_cons)
  have "(q2, s2, acc2, st2) = (q', s', acc', st')" by (rule cvi_move_unique[OF mv step.hyps(1)])
  then show ?case using run step.IH by blast
qed

section \<open>Field annotation\<close>

text \<open>@{text "cvi_field refs s out"}: @{text out} is the inline content of the leaf
  text @{text s} (paragraph or heading text, lines joined by LF, no final LF) in the
  presence of the link reference definitions @{text refs} of the whole document. It
  is an annotation whose scan satisfies the local contract of every step.\<close>

rtg_attribute cvi_field :: "references \<Rightarrow> source \<Rightarrow> inline list \<Rightarrow> bool" where \<open>
  InlineField(refs, s, out) ::= exists(ps) {
    cvi_runs refs None s [] [] ps;
    out = cvi_merges (resolve_runs (rev ps))
  }
\<close>

lemma cvi_field_unique: "cvi_field refs s out \<Longrightarrow> cvi_field refs s out' \<Longrightarrow> out = out'"
  unfolding cvi_field_def using cvi_runs_unique by blast

end
