theory Normalize
  imports Grammar.Tokens Program
begin

section \<open>Normalization and line-boundary pass\<close>

text \<open>The pass consumes the raw scalar stack and builds, on an empty second
  stack, the reversed stream of line tokens. Every line, including a final
  line without terminator, ends in an explicit line-end token. LF, CR and CRLF
  are one boundary each; NUL becomes the replacement character; EOF after a
  terminator creates no extra line. Only the previous scalar's kind is
  remembered (three modes), never data.\<close>

subsection \<open>Finite control\<close>

datatype norm_state = Scan scan_mode | Drop scan_mode

instantiation scan_mode :: finite
begin
instance
proof
  have "(UNIV :: scan_mode set) = {AtStart, InLine, AfterCR}"
    using scan_mode.exhaust by auto
  then show "finite (UNIV :: scan_mode set)" by (metis finite.emptyI finite.insertI)
qed
end

instantiation norm_state :: finite
begin
instance
proof
  have "(UNIV :: norm_state set) = {Scan AtStart, Scan InLine, Scan AfterCR,
      Drop AtStart, Drop InLine, Drop AfterCR}"
    by (rule set_eqI) (case_tac x; rename_tac mode; case_tac mode; simp)
  then show "finite (UNIV :: norm_state set)" by (metis finite.emptyI finite.insertI)
qed
end

text \<open>Push the token first and pop the input afterwards: the decision to
  emit is made on the visible head and the next state remembers only the
  three-valued mode. The state @{term "Inr q"} runs the continuation
  unchanged, with its states injected.\<close>

definition norm_pass ::
  "'i \<Rightarrow> 'i \<Rightarrow> (scalar \<Rightarrow> 'a) \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow> (line_token \<Rightarrow> 'a) \<Rightarrow> 'q \<Rightarrow>
   ('q,'i,'a) program \<Rightarrow> (norm_state + 'q,'i,'a) program" where
  "norm_pass src dst inject decode tok q0 p st t =
    (case st of
      Inr q \<Rightarrow> map_action Inr (p q t)
    | Inl (Drop m) \<Rightarrow> Pop (Inl (Scan m)) src
    | Inl (Scan m) \<Rightarrow>
        (case t src of
          None \<Rightarrow>
            (case scan_end m of
               None \<Rightarrow> Jump (Inr q0)
             | Some x \<Rightarrow> Push (Inr q0) dst (tok x))
        | Some a \<Rightarrow>
            (case scan_out m (decode a) of
               None \<Rightarrow> Pop (Inl (Scan (scan_next m (decode a)))) src
             | Some x \<Rightarrow> Push (Inl (Drop (scan_next m (decode a)))) dst (tok x))))"

lemma executes_inr:
  assumes P: "\<And>q t. P (Inr q) t = map_action Inr (p q t)"
    and ex: "executes n p q s out"
  shows "executes n P (Inr q) s out"
  using ex
proof induction
  case (finish q s)
  have "P (Inr q) (peek s) = Finish" using P[of q "peek s"] finish by simp
  then show ?case by (rule executes.finish)
next
  case (jump q s q' ys)
  have "P (Inr q) (peek s) = Jump (Inr q')" using P[of q "peek s"] jump.hyps(1) by simp
  then show ?case using jump.IH by (rule executes.jump)
next
  case (push q s q' i a ys)
  have "P (Inr q) (peek s) = Push (Inr q') i a" using P[of q "peek s"] push.hyps(1) by simp
  then show ?case using push.hyps(2) push.IH by (rule executes.push)
next
  case (pop q s q' i a xs ys)
  have "P (Inr q) (peek s) = Pop (Inr q') i" using P[of q "peek s"] pop.hyps(1) by simp
  then show ?case using pop.hyps(2) pop.IH by (rule executes.pop)
next
  case (emit q s q' c ys)
  have "P (Inr q) (peek s) = Emit (Inr q') c" using P[of q "peek s"] emit.hyps(1) by simp
  then show ?case using emit.IH by (rule executes.emit)
qed

lemma norm_pass_Inr [simp]:
  "norm_pass src dst inject decode tok q0 p (Inr q) t = map_action Inr (p q t)"
  by (simp add: norm_pass_def)

lemma norm_updates:
  assumes "i \<noteq> j"
  shows "(s(j := b, i := a))(i := x, j := y) = s(i := x, j := y)"
  using assms by (auto simp: fun_eq_iff fun_upd_def)

lemma norm_update:
  assumes "i \<noteq> j"
  shows "(s(i := a))(i := x, j := y) = s(i := x, j := y)"
  using assms by (auto simp: fun_eq_iff fun_upd_def)

lemma norm_pass_scan:
  assumes dec: "\<And>c. decode (inject c) = c" and ne: "src \<noteq> dst"
  shows "s src = map inject ys \<Longrightarrow> length (s dst) + length (line_scan m ys) \<le> n \<Longrightarrow>
    executes n p q0 (s(src := [], dst := rev (map tok (line_scan m ys)) @ s dst)) out \<Longrightarrow>
    executes n (norm_pass src dst inject decode tok q0 p) (Inl (Scan m)) s out"
proof (induction ys arbitrary: m s)
  case Nil
  note P = norm_pass_def[of src dst inject decode tok q0 p]
  show ?case
  proof (cases "scan_end m")
    case None
    then have st: "s(src := [], dst := s dst) = s" using Nil.prems(1) by auto
    show ?thesis
      apply (rule executes.jump[where q'="Inr q0"])
      using Nil.prems(1) None apply (simp add: P peek_def)
      apply (rule executes_inr[where p=p])
       apply simp
      using Nil.prems(3) None st by (simp only: line_scan.simps None opt_list_simps list.map rev.simps append_Nil)
  next
    case (Some x)
    have s0: "s src = []" using Nil.prems(1) by simp
    have st: "s(src := [], dst := rev [tok x] @ s dst) = s(dst := tok x # s dst)"
      using s0 ne by (auto simp: fun_eq_iff)
    show ?thesis
      apply (rule executes.push[where q'="Inr q0" and i=dst and a="tok x"])
      using s0 Some apply (simp add: P peek_def)
      using Nil.prems(2) Some apply (simp add: scan_end_def split: if_splits)
      apply (rule executes_inr[where p=p])
       apply simp
      using Nil.prems(3) Some st by (simp only: line_scan.simps Some opt_list_simps list.map rev.simps append_Nil)
  qed
next
  case (Cons c cs)
  note P = norm_pass_def[of src dst inject decode tok q0 p]
  have top: "peek s src = Some (inject c)" using Cons.prems(1) by (simp add: peek_def)
  have dc: "decode (inject c) = c" by (rule dec)
  show ?case
  proof (cases "scan_out m c")
    case None
    let ?s' = "s(src := map inject cs)"
    have IH: "executes n (norm_pass src dst inject decode tok q0 p)
      (Inl (Scan (scan_next m c))) ?s' out"
      apply (rule Cons.IH)
        using Cons.prems(1) apply simp
       using Cons.prems(2) None ne apply simp
      using Cons.prems(3) None apply
        (simp only: line_scan.simps None opt_list_simps append_Nil
          fun_upd_other[OF not_sym[OF ne]] norm_update[OF ne])
      done
    show ?thesis
      apply (rule executes.pop[where q'="Inl (Scan (scan_next m c))" and i=src and a="inject c"
            and xs="map inject cs"])
        using top None dc apply (simp add: P)
       using Cons.prems(1) apply simp
      using IH by simp
  next
    case (Some x)
    let ?s1 = "s(dst := tok x # s dst)"
    let ?s2 = "?s1(src := map inject cs)"
    have s1src: "?s1 src = inject c # map inject cs" using Cons.prems(1) ne by simp
    have IH: "executes n (norm_pass src dst inject decode tok q0 p)
      (Inl (Scan (scan_next m c))) ?s2 out"
      apply (rule Cons.IH)
        using ne apply simp
       using Cons.prems(2) Some ne apply simp
      using Cons.prems(3) Some by
        (simp only: line_scan.simps Some opt_list_simps map_append rev_append list.map rev.simps
          append_assoc append_Nil append_Cons fun_upd_other[OF not_sym[OF ne]]
          fun_upd_same norm_updates[OF ne])
    have dr: "norm_pass src dst inject decode tok q0 p (Inl (Drop (scan_next m c))) (peek ?s1)
      = Pop (Inl (Scan (scan_next m c))) src"
      by (simp add: P)
    show ?thesis
      apply (rule executes.push[where q'="Inl (Drop (scan_next m c))" and i=dst and a="tok x"])
        using top Some dc apply (simp add: P)
       using Cons.prems(2) Some apply simp
      apply (rule executes.pop[where q'="Inl (Scan (scan_next m c))" and i=src and a="inject c"
            and xs="map inject cs"])
        using dr apply simp
       using s1src apply simp
      using IH by simp
  qed
qed

theorem norm_pass_executes:
  assumes dec: "\<And>c. decode (inject c) = c" and ne: "src \<noteq> dst"
    and input: "s src = map inject xs" and room: "length (s dst) + length (line_tokens xs) \<le> n"
    and cont: "executes n p q0
      (s(src := [], dst := rev (map tok (line_tokens xs)) @ s dst)) out"
  shows "executes n (norm_pass src dst inject decode tok q0 p) (Inl (Scan AtStart)) s out"
proof (rule norm_pass_scan[where ys=xs])
  show "\<And>c. decode (inject c) = c" by (rule dec)
  show "src \<noteq> dst" by (rule ne)
  show "s src = map inject xs" by (rule input)
  show "length (s dst) + length (line_scan AtStart xs) \<le> n"
    using room by (simp only: line_tokens_def)
  show "executes n p q0 (s(src := [], dst := rev (map tok (line_scan AtStart xs)) @ s dst)) out"
    using cont by (simp only: line_tokens_def)
qed

corollary norm_pass_executes_fresh:
  assumes dec: "\<And>c. decode (inject c) = c" and ne: "src \<noteq> dst"
    and input: "s src = map inject xs" and empty: "s dst = []"
    and room: "length xs + 1 \<le> n"
    and cont: "executes n p q0 (s(src := [], dst := rev (map tok (line_tokens xs)))) out"
  shows "executes n (norm_pass src dst inject decode tok q0 p) (Inl (Scan AtStart)) s out"
proof (rule norm_pass_executes[where xs=xs])
  show "\<And>c. decode (inject c) = c" by (rule dec)
  show "src \<noteq> dst" by (rule ne)
  show "s src = map inject xs" by (rule input)
  show "length (s dst) + length (line_tokens xs) \<le> n"
    using room line_tokens_length[of xs] by (simp add: empty)
  show "executes n p q0 (s(src := [], dst := rev (map tok (line_tokens xs)) @ s dst)) out"
    using cont by (simp add: empty)
qed

end
