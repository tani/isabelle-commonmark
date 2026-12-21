theory CM_Tape_Compose
  imports CM_Tape_Program
begin

section \<open>Big-step effects and sequential composition of finite programs\<close>

text \<open>@{text "effects n p q s out t"} is @{const executes} with the store @{text t}
  held when the final @{const Finish} is reached made explicit.  A program half is
  an ordinary finite program that ends with @{const Finish}; @{text seq_prog} replaces
  that @{const Finish} by one @{const Jump} into the initial control of the next
  half, whose control lives in the right summand.  All control choices remain
  finite-table lookups, so no unbounded instruction is introduced.\<close>

inductive effects ::
  "nat \<Rightarrow> ('q,'i,'a) program \<Rightarrow> 'q \<Rightarrow> ('i,'a) store \<Rightarrow> html \<Rightarrow> ('i,'a) store \<Rightarrow> bool"
  for n p where
  finish: "p q (peek s) = Finish \<Longrightarrow> effects n p q s [] s"
| jump: "p q (peek s) = Jump q' \<Longrightarrow> effects n p q' s ys t \<Longrightarrow> effects n p q s ys t"
| push: "p q (peek s) = Push q' i a \<Longrightarrow> length (s i) < n \<Longrightarrow>
         effects n p q' (s(i := a # s i)) ys t \<Longrightarrow> effects n p q s ys t"
| pop: "p q (peek s) = Pop q' i \<Longrightarrow> s i = a # xs \<Longrightarrow>
        effects n p q' (s(i := xs)) ys t \<Longrightarrow> effects n p q s ys t"
| emit: "p q (peek s) = Emit q' c \<Longrightarrow> effects n p q' s ys t \<Longrightarrow> effects n p q s (c # ys) t"

lemma effects_executes: "effects n p q s ys t \<Longrightarrow> executes n p q s ys"
proof (induction rule: effects.induct)
  case (finish q s)
  then show ?case by (rule executes.finish)
next
  case (jump q s q' ys t)
  from jump.hyps(1) jump.IH show ?case by (rule executes.jump)
next
  case (push q s q' i a ys t)
  from push.hyps(1,2) push.IH show ?case by (rule executes.push)
next
  case (pop q s q' i a xs ys t)
  from pop.hyps(1,2) pop.IH show ?case by (rule executes.pop)
next
  case (emit q s q' c ys t)
  from emit.hyps(1) emit.IH show ?case by (rule executes.emit)
qed

lemma executes_effects: "executes n p q s ys \<Longrightarrow> \<exists>t. effects n p q s ys t"
proof (induction rule: executes.induct)
  case (finish q s)
  then show ?case by (blast intro: effects.finish)
next
  case (jump q s q' ys)
  then show ?case by (blast intro: effects.jump)
next
  case (push q s q' i a ys)
  from push.IH obtain t where "effects n p q' (s(i := a # s i)) ys t" by blast
  with push.hyps(1,2) show ?case by (blast intro: effects.push)
next
  case (pop q s q' i a xs ys)
  from pop.IH obtain t where "effects n p q' (s(i := xs)) ys t" by blast
  with pop.hyps(1,2) show ?case by (blast intro: effects.pop)
next
  case (emit q s q' c ys)
  then show ?case by (blast intro: effects.emit)
qed

lemma executes_iff_effects: "executes n p q s ys \<longleftrightarrow> (\<exists>t. effects n p q s ys t)"
  by (metis effects_executes executes_effects)

lemma effects_fits: "effects n p q s ys t \<Longrightarrow> fits n s \<Longrightarrow> fits n t"
proof (induction rule: effects.induct)
  case (finish q s)
  then show ?case by simp
next
  case (jump q s q' ys t)
  then show ?case by simp
next
  case (push q s q' i a ys t)
  from push.prems push.hyps(2) have "fits n (s(i := a # s i))" by (rule fits_push)
  with push.IH show ?case .
next
  case (pop q s q' i a xs ys t)
  from pop.prems pop.hyps(2) have "fits n (s(i := xs))" by (rule fits_pop)
  with pop.IH show ?case .
next
  case (emit q s q' c ys t)
  then show ?case by simp
qed

subsection \<open>Sequential composition\<close>

definition seq_prog ::
  "('q,'i,'a) program \<Rightarrow> 'r \<Rightarrow> ('r,'i,'a) program \<Rightarrow> ('q + 'r,'i,'a) program" where
  "seq_prog p1 r0 p2 x t =
    (case x of
      Inl q \<Rightarrow> (case p1 q t of Finish \<Rightarrow> Jump (Inr r0) | a \<Rightarrow> map_action Inl a)
    | Inr r \<Rightarrow> map_action Inr (p2 r t))"

text \<open>Inversion of single steps of the composite, in the shape needed by the
  big-step lemmas below.\<close>

lemma seq_Inr_finish: "seq_prog p1 r0 p2 (Inr r) t = Finish \<longleftrightarrow> p2 r t = Finish"
  by (cases "p2 r t") (simp_all add: seq_prog_def)

lemma seq_Inr_jump:
  "seq_prog p1 r0 p2 (Inr r) t = Jump x \<longleftrightarrow> (\<exists>r'. x = Inr r' \<and> p2 r t = Jump r')"
  by (cases "p2 r t") (auto simp: seq_prog_def)

lemma seq_Inr_push:
  "seq_prog p1 r0 p2 (Inr r) t = Push x i a \<longleftrightarrow> (\<exists>r'. x = Inr r' \<and> p2 r t = Push r' i a)"
  by (cases "p2 r t") (auto simp: seq_prog_def)

lemma seq_Inr_pop:
  "seq_prog p1 r0 p2 (Inr r) t = Pop x i \<longleftrightarrow> (\<exists>r'. x = Inr r' \<and> p2 r t = Pop r' i)"
  by (cases "p2 r t") (auto simp: seq_prog_def)

lemma seq_Inr_emit:
  "seq_prog p1 r0 p2 (Inr r) t = Emit x c \<longleftrightarrow> (\<exists>r'. x = Inr r' \<and> p2 r t = Emit r' c)"
  by (cases "p2 r t") (auto simp: seq_prog_def)

lemma seq_Inl_finish: "seq_prog p1 r0 p2 (Inl q) t \<noteq> Finish"
  by (cases "p1 q t") (simp_all add: seq_prog_def)

lemma seq_Inl_jump:
  "seq_prog p1 r0 p2 (Inl q) t = Jump x \<longleftrightarrow>
   (p1 q t = Finish \<and> x = Inr r0) \<or> (\<exists>q'. x = Inl q' \<and> p1 q t = Jump q')"
  by (cases "p1 q t") (auto simp: seq_prog_def)

lemma seq_Inl_push:
  "seq_prog p1 r0 p2 (Inl q) t = Push x i a \<longleftrightarrow> (\<exists>q'. x = Inl q' \<and> p1 q t = Push q' i a)"
  by (cases "p1 q t") (auto simp: seq_prog_def)

lemma seq_Inl_pop:
  "seq_prog p1 r0 p2 (Inl q) t = Pop x i \<longleftrightarrow> (\<exists>q'. x = Inl q' \<and> p1 q t = Pop q' i)"
  by (cases "p1 q t") (auto simp: seq_prog_def)

lemma seq_Inl_emit:
  "seq_prog p1 r0 p2 (Inl q) t = Emit x c \<longleftrightarrow> (\<exists>q'. x = Inl q' \<and> p1 q t = Emit q' c)"
  by (cases "p1 q t") (auto simp: seq_prog_def)

lemma effects_seq_Inr:
  "effects n p2 r s ys t \<Longrightarrow> effects n (seq_prog p1 r0 p2) (Inr r) s ys t"
proof (induction rule: effects.induct)
  case (finish r s)
  then show ?case by (intro effects.finish) (simp add: seq_Inr_finish)
next
  case (jump r s r' ys t)
  have "seq_prog p1 r0 p2 (Inr r) (peek s) = Jump (Inr r')"
    using jump.hyps(1) by (simp add: seq_Inr_jump)
  from this jump.IH show ?case by (rule effects.jump)
next
  case (push r s r' i a ys t)
  have "seq_prog p1 r0 p2 (Inr r) (peek s) = Push (Inr r') i a"
    using push.hyps(1) by (simp add: seq_Inr_push)
  from this push.hyps(2) push.IH show ?case by (rule effects.push)
next
  case (pop r s r' i a xs ys t)
  have "seq_prog p1 r0 p2 (Inr r) (peek s) = Pop (Inr r') i"
    using pop.hyps(1) by (simp add: seq_Inr_pop)
  from this pop.hyps(2) pop.IH show ?case by (rule effects.pop)
next
  case (emit r s r' c ys t)
  have "seq_prog p1 r0 p2 (Inr r) (peek s) = Emit (Inr r') c"
    using emit.hyps(1) by (simp add: seq_Inr_emit)
  from this emit.IH show ?case by (rule effects.emit)
qed

lemma effects_seq_Inl:
  "effects n p1 q s ys1 t \<Longrightarrow> effects n p2 r0 t ys2 t' \<Longrightarrow>
   effects n (seq_prog p1 r0 p2) (Inl q) s (ys1 @ ys2) t'"
proof (induction rule: effects.induct)
  case (finish q s)
  have "seq_prog p1 r0 p2 (Inl q) (peek s) = Jump (Inr r0)"
    using finish.hyps by (simp add: seq_Inl_jump)
  moreover from finish.prems have "effects n (seq_prog p1 r0 p2) (Inr r0) s ys2 t'"
    by (rule effects_seq_Inr)
  ultimately show ?case by (simp add: effects.jump)
next
  case (jump q s q' ys t)
  have "seq_prog p1 r0 p2 (Inl q) (peek s) = Jump (Inl q')"
    using jump.hyps(1) by (simp add: seq_Inl_jump)
  from this jump.IH[OF jump.prems] show ?case by (rule effects.jump)
next
  case (push q s q' i a ys t)
  have "seq_prog p1 r0 p2 (Inl q) (peek s) = Push (Inl q') i a"
    using push.hyps(1) by (simp add: seq_Inl_push)
  from this push.hyps(2) push.IH[OF push.prems] show ?case by (rule effects.push)
next
  case (pop q s q' i a xs ys t)
  have "seq_prog p1 r0 p2 (Inl q) (peek s) = Pop (Inl q') i"
    using pop.hyps(1) by (simp add: seq_Inl_pop)
  from this pop.hyps(2) pop.IH[OF pop.prems] show ?case by (rule effects.pop)
next
  case (emit q s q' c ys t)
  have "seq_prog p1 r0 p2 (Inl q) (peek s) = Emit (Inl q') c"
    using emit.hyps(1) by (simp add: seq_Inl_emit)
  from this emit.IH[OF emit.prems] show ?case by (simp add: effects.emit)
qed

lemma effects_seq:
  "effects n p1 q s ys1 t \<Longrightarrow> effects n p2 r0 t ys2 t' \<Longrightarrow>
   effects n (seq_prog p1 r0 p2) (Inl q) s (ys1 @ ys2) t'"
  by (rule effects_seq_Inl)

lemma executes_seq:
  assumes "effects n p1 q s ys1 t" "executes n p2 r0 t ys2"
  shows "executes n (seq_prog p1 r0 p2) (Inl q) s (ys1 @ ys2)"
proof -
  obtain t' where "effects n p2 r0 t ys2 t'"
    using executes_effects[OF assms(2)] by (rule exE)
  from effects_seq[OF assms(1) this] show ?thesis by (rule effects_executes)
qed

subsection \<open>Whole-stack transfer\<close>

text \<open>Move all of stack @{text src} onto stack @{text dst}, one element per pop and
  push, so the order is reversed.  Each element is mapped by the finite function
  @{text cv} on the way (use @{term id} for plain transfer).  The control state is
  @{const None} while looking at the source and @{term "Some y"} while carrying the
  already converted element @{text y} between the pop and the push.\<close>

definition transfer_prog :: "'i \<Rightarrow> 'i \<Rightarrow> ('a \<Rightarrow> 'a) \<Rightarrow> ('a option,'i,'a) program" where
  "transfer_prog src dst cv q t =
    (case q of
      None \<Rightarrow> (case t src of None \<Rightarrow> Finish | Some x \<Rightarrow> Pop (Some (cv x)) src)
    | Some y \<Rightarrow> Push None dst y)"

definition transfer_store :: "'i \<Rightarrow> 'i \<Rightarrow> ('a \<Rightarrow> 'a) \<Rightarrow> ('i,'a) store \<Rightarrow> ('i,'a) store" where
  "transfer_store src dst cv s = s(src := [], dst := rev (map cv (s src)) @ s dst)"

lemma transfer_effects_gen:
  "src \<noteq> dst \<Longrightarrow> length (s src) = k \<Longrightarrow> length (s src) + length (s dst) \<le> n \<Longrightarrow>
   effects n (transfer_prog src dst cv) None s [] (transfer_store src dst cv s)"
proof (induction k arbitrary: s)
  case 0
  then have "s src = []" by simp
  then have "transfer_prog src dst cv None (peek s) = Finish"
    by (simp add: transfer_prog_def peek_def)
  moreover have "transfer_store src dst cv s = s"
    using \<open>s src = []\<close> by (auto simp: transfer_store_def)
  ultimately show ?case by (auto intro: effects.finish)
next
  case (Suc k)
  from Suc.prems(2) obtain x xs where sx: "s src = x # xs" and len: "length xs = k"
    by (cases "s src") auto
  define s1 where "s1 = s(src := xs)"
  define s2 where "s2 = s1(dst := cv x # s1 dst)"
  have h1: "transfer_prog src dst cv None (peek s) = Pop (Some (cv x)) src"
    using sx by (simp add: transfer_prog_def peek_def)
  have h2: "transfer_prog src dst cv (Some (cv x)) (peek s1) = Push None dst (cv x)"
    by (simp add: transfer_prog_def)
  have room: "length (s1 dst) < n"
    using Suc.prems(3) sx Suc.prems(1) by (simp add: s1_def)
  have s2src: "length (s2 src) = k"
    using Suc.prems(1) len by (simp add: s2_def s1_def)
  have s2len: "length (s2 src) + length (s2 dst) \<le> n"
    using Suc.prems(1,3) sx by (simp add: s2_def s1_def)
  have ih: "effects n (transfer_prog src dst cv) None s2 [] (transfer_store src dst cv s2)"
    by (rule Suc.IH[OF Suc.prems(1) s2src s2len])
  have st: "transfer_store src dst cv s2 = transfer_store src dst cv s"
    using Suc.prems(1) sx by (auto simp: transfer_store_def s2_def s1_def fun_eq_iff)
  have e2: "effects n (transfer_prog src dst cv) (Some (cv x)) s1 [] (transfer_store src dst cv s)"
  proof (rule effects.push)
    show "transfer_prog src dst cv (Some (cv x)) (peek s1) = Push None dst (cv x)" by (rule h2)
    show "length (s1 dst) < n" by (rule room)
    show "effects n (transfer_prog src dst cv) None (s1(dst := cv x # s1 dst)) []
            (transfer_store src dst cv s)"
      using ih st unfolding s2_def by simp
  qed
  show ?case
  proof (rule effects.pop)
    show "transfer_prog src dst cv None (peek s) = Pop (Some (cv x)) src" by (rule h1)
    show "s src = x # xs" by (rule sx)
    show "effects n (transfer_prog src dst cv) (Some (cv x)) (s(src := xs)) []
            (transfer_store src dst cv s)"
      using e2 unfolding s1_def by simp
  qed
qed

theorem transfer_effects:
  assumes "src \<noteq> dst" "length (s src) + length (s dst) \<le> n"
  shows "effects n (transfer_prog src dst cv) None s [] (transfer_store src dst cv s)"
  by (rule transfer_effects_gen[OF assms(1) HOL.refl assms(2)])

lemma transfer_store_src: "src \<noteq> dst \<Longrightarrow> transfer_store src dst cv s src = []"
  by (simp add: transfer_store_def)

lemma transfer_store_dst:
  "src \<noteq> dst \<Longrightarrow> transfer_store src dst cv s dst = rev (map cv (s src)) @ s dst"
  by (simp add: transfer_store_def)

lemma transfer_store_other:
  "j \<noteq> src \<Longrightarrow> j \<noteq> dst \<Longrightarrow> transfer_store src dst cv s j = s j"
  by (simp add: transfer_store_def)

lemma transfer_store_fits:
  "src \<noteq> dst \<Longrightarrow> fits n s \<Longrightarrow> length (s src) + length (s dst) \<le> n \<Longrightarrow>
   fits n (transfer_store src dst cv s)"
  by (rule effects_fits[OF transfer_effects])

lemma transfer_executes:
  assumes "src \<noteq> dst" "length (s src) + length (s dst) \<le> n"
  shows "executes n (transfer_prog src dst cv) None s []"
  by (rule effects_executes[OF transfer_effects[OF assms]])

text \<open>Transfer followed by an arbitrary second half, run from the transferred store.\<close>

lemma transfer_then:
  assumes "src \<noteq> dst" "length (s src) + length (s dst) \<le> n"
    and "effects n p2 r0 (transfer_store src dst cv s) ys t"
  shows "effects n (seq_prog (transfer_prog src dst cv) r0 p2) (Inl None) s ys t"
  using effects_seq[OF transfer_effects[OF assms(1,2)] assms(3)] by simp

end
