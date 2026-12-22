theory Tape_Payload
  imports Tape_Emit Tape_Words Tape_Inline_Events
begin

section \<open>Streaming slices from a bidirectional definition cursor\<close>

text \<open>Move the definition cursor past a prefix and emit the corresponding
  characters directly from it. Nothing is copied to the event stack. At
  the return point the entire prefix is still available in reverse, so
  the next lookup can rewind to the first definition.\<close>

definition stream_slice ::
  "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> 'a \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> event) \<Rightarrow> ('i,'a) script" where
  "stream_slice src back flag b test cv =
     Loop (Consume src) (\<lambda>v. case v src of None \<Rightarrow> False | Some x \<Rightarrow> test x)
       (Inspect (\<lambda>v. case v src of None \<Rightarrow> Skip
          | Some x \<Rightarrow> emit_one flag b (cv x) ;; move1 src back))"

lemma stream_slice_runs:
  assumes sep: "distinct [src,back,flag]" and pos: "0 < n"
      and raw: "s src = xs @ rest" and fresh: "s flag = fresh_flag b f"
      and cap: "length xs + length (s back) \<le> n"
      and pass: "\<forall>x\<in>set xs. test x" and stop: "rest = [] \<or> \<not> test (hd rest)"
  shows "runs n (stream_slice src back flag b test cv) s (walk f (map cv xs))
    (s(src := rest, back := rev xs @ s back, flag := fresh_flag b (walk_end f (map cv xs))))"
  using raw fresh cap pass
proof (induction xs arbitrary: s f)
  case Nil
  have eq: "s(src := rest, back := rev [] @ s back, flag := fresh_flag b (walk_end f (map cv []))) = s"
    using Nil.prems sep by (auto simp: fun_eq_iff)
  show ?case unfolding eq stream_slice_def
    by (simp only: list.map walk.simps, rule runs.stop)
       (use Nil.prems stop in \<open>cases rest; auto simp: peek_def\<close>)
next
  case (Cons x xs)
  let ?f = "event_fresh f (cv x)"
  let ?t = "s(flag := fresh_flag b ?f)"
  let ?u = "?t(src := xs @ rest, back := x # ?t back)"
  have top: "peek s src = Some x" by (simp add: peek_def Cons.prems)
  have emit: "runs n (emit_one flag b (cv x)) s (event_bytes f (cv x)) ?t"
    by (rule emit_one_runs[where s=s and i=flag, OF pos Cons.prems(2)])
  have move: "runs n (move1 src back) ?t [] ?u"
    by (rule move1_runs[where x=x and xs="xs @ rest"])
       (use sep Cons.prems in auto)
  have step: "runs n (Inspect (\<lambda>v. case v src of None \<Rightarrow> Skip
        | Some x \<Rightarrow> emit_one flag b (cv x) ;; move1 src back)) s (event_bytes f (cv x)) ?u"
    by (rule runs.inspect) (simp only: top option.simps runs_seq_end[OF emit move])
  have tail: "runs n (stream_slice src back flag b test cv) ?u (walk ?f (map cv xs))
       (?u(src := rest, back := rev xs @ ?u back, flag := fresh_flag b (walk_end ?f (map cv xs))))"
    by (rule Cons.IH) (use sep Cons.prems in auto)
  have eq: "?u(src := rest, back := rev xs @ ?u back, flag := fresh_flag b (walk_end ?f (map cv xs))) =
       s(src := rest, back := rev (x # xs) @ s back, flag := fresh_flag b (walk_end f (map cv (x # xs))))"
    using sep by (auto simp: fun_eq_iff)
  have guard: "case peek s src of None \<Rightarrow> False | Some z \<Rightarrow> test z"
    using Cons.prems by (simp add: top)
  have dec: "(\<lambda>v. case v src of None \<Rightarrow> False | Some x \<Rightarrow> test x) (peek ?u) \<Longrightarrow>
      decreases (Consume src) s ?u"
    using sep Cons.prems(1) by simp
  show ?case unfolding stream_slice_def
    apply (simp only: list.map walk.simps)
    apply (rule runs.more[where t="?u"])
       apply (rule guard)
      apply (rule step)
     using tail[unfolded stream_slice_def] eq apply (simp only: list.map)
    using dec apply simp
    done
qed

end
