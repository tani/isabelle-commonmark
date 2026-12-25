theory Phrase_Evaluation
  imports RTG.Phrase_Semantics
begin

section \<open>Executable evaluation of phrases under a height cap\<close>

text \<open>The judgement @{const derive} relates an inherited store to the output,
  the synthesized store and the greatest height written by a push. The
  function below computes that relation for a fixed cap \<open>B\<close> on the height
  of every stack. A push on a stack that already holds \<open>B\<close> items is an
  overflow, and removing the top of an empty stack is an underflow; both
  are rejected. A repetition runs its body at most \<open>2*B+1\<close> times, and
  every continuation must satisfy the declared rank. A rank that fails to
  decrease is rejected, so an accepted run is exactly a derivation.\<close>

primrec evaluate_loop ::
  "'i loop_rank \<Rightarrow> (('i,'a) tops \<Rightarrow> bool) \<Rightarrow>
    (('i,'a) store \<Rightarrow> ('out list \<times> ('i,'a) store \<times> nat) option) \<Rightarrow> nat \<Rightarrow>
    ('i,'a) store \<Rightarrow> ('out list \<times> ('i,'a) store \<times> nat) option" where
  "evaluate_loop R g f 0 s = (if g (peek s) then None else Some ([], s, 0))"
| "evaluate_loop R g f (Suc n) s =
    (if g (peek s)
     then (case f s of
        None \<Rightarrow> None
      | Some (u, t, k) \<Rightarrow>
          if g (peek t) \<and> \<not> decreases R s t then None
          else (case evaluate_loop R g f n t of
              None \<Rightarrow> None
            | Some (v, w, l) \<Rightarrow> Some (u @ v, w, max k l)))
     else Some ([], s, 0))"

primrec evaluate ::
  "nat \<Rightarrow> ('i,'a,'out) phrase \<Rightarrow> ('i,'a) store \<Rightarrow>
    ('out list \<times> ('i,'a) store \<times> nat) option" where
  "evaluate B Silent s = Some ([], s, 0)"
| "evaluate B (Store i a) s =
    (if length (s i) < B then Some ([], s(i := a # s i), Suc (length (s i))) else None)"
| "evaluate B (Discard i) s =
    (case s i of [] \<Rightarrow> None | _ # xs \<Rightarrow> Some ([], s(i := xs), 0))"
| "evaluate B (Yield c) s = Some ([c], s, 0)"
| "evaluate B (p ;; q) s =
    (case evaluate B p s of
      None \<Rightarrow> None
    | Some (u, r, k) \<Rightarrow>
        (case evaluate B q r of
          None \<Rightarrow> None
        | Some (v, t, l) \<Rightarrow> Some (u @ v, t, max k l)))"
| "evaluate B (Predict f) s = evaluate B (f (peek s)) s"
| "evaluate B (Repeat R g p) s = evaluate_loop R g (evaluate B p) (2 * B + 1) s"

end
