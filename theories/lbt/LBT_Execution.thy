theory LBT_Execution
  imports LBT_Configuration
begin

fun stepL :: "('q,'a,'b) transition \<Rightarrow> ('q,'a,'b) configuration \<Rightarrow> ('q,'a,'b) configuration option" where
 "stepL d (Conf q l [] out) = None"
| "stepL d (Conf q l (a#r) out) =
   (case d q a of None \<Rightarrow> None | Some (Write p b m outOpt) \<Rightarrow>
     let ys = (case outOpt of None \<Rightarrow> out | Some z \<Rightarrow> z#out) in
       case m of
         Stay \<Rightarrow> Some (Conf p l (b#r) ys)
       | MoveLeft \<Rightarrow> (case l of [] \<Rightarrow> None | c#cs \<Rightarrow> Some (Conf p cs (c#b#r) ys))
       | MoveRight \<Rightarrow> (if r=[] then None else Some (Conf p (b#l) r ys)))"

inductive reachL ::
  "('q,'a,'b) transition \<Rightarrow> ('q,'a,'b) configuration \<Rightarrow> ('q,'a,'b) configuration \<Rightarrow> bool"
  ("_ \<turnstile>\<^sub>T _ \<longrightarrow>\<^sup>* _" [51, 51, 51] 50)
  for d where
  refl:
   "d \<turnstile>\<^sub>T s \<longrightarrow>\<^sup>* s"
| extend:
   "d \<turnstile>\<^sub>T s \<longrightarrow>\<^sup>* u \<Longrightarrow>
    stepL d u = Some v \<Longrightarrow>
    d \<turnstile>\<^sub>T s \<longrightarrow>\<^sup>* v"

subsection \<open>Workspace and alphabet invariants\<close>

lemma stepL_size:
 assumes "stepL d s = Some t"
 shows "tape_size t = tape_size s"
 using assms
proof (cases s)
 case (Conf q l r out)
 then show ?thesis
   using assms by (cases r) (auto simp: Let_def split: list.splits option.splits instruction.splits motion.splits if_splits)
qed

lemma stepL_alphabet:
 assumes h: "finite_control Q A B d" "alphabet_ok Q A B s" "stepL d s = Some t"
 shows "alphabet_ok Q A B t"
proof (cases s)
 case (Conf q l r out)
 then show ?thesis
 proof (cases r)
  case Nil
  with Conf h show ?thesis by simp
 next
  case (Cons a rs)
  obtain p b m outOpt where tr: "d q a = Some (Write p b m outOpt)"
    using h(3) Conf Cons by (cases "d q a") (auto split: instruction.splits)
  have pre: "q\<in>Q" "a\<in>A" "set l \<subseteq> A" "set rs \<subseteq> A" "set out \<subseteq> B"
    using h(2) Conf Cons by auto
  have post: "p\<in>Q \<and> b\<in>A \<and> (case outOpt of None \<Rightarrow> True | Some z \<Rightarrow> z\<in>B)"
    using h(1) pre tr unfolding finite_control_def by blast
  show ?thesis using pre post h(3) tr Conf Cons
    by (cases m; cases l; cases outOpt) (auto simp: Let_def split: if_splits)
 qed
qed

theorem tape_invariant:
 "d \<turnstile>\<^sub>T s \<longrightarrow>\<^sup>* t \<Longrightarrow> tape_size t = tape_size s"
 by (induction rule: reachL.induct) (auto dest: stepL_size)

theorem local_alphabet_invariant:
 "d \<turnstile>\<^sub>T s \<longrightarrow>\<^sup>* t \<Longrightarrow> finite_control Q A B d \<Longrightarrow> alphabet_ok Q A B s \<Longrightarrow> alphabet_ok Q A B t"
 by (induction rule: reachL.induct) (auto intro: stepL_alphabet)

lemma reachL_join:
 assumes h: "d \<turnstile>\<^sub>T s \<longrightarrow>\<^sup>* t" and k: "d \<turnstile>\<^sub>T t \<longrightarrow>\<^sup>* u"
 shows "d \<turnstile>\<^sub>T s \<longrightarrow>\<^sup>* u"
 using k h by (induction rule: reachL.induct) (auto intro: reachL.extend)

subsection \<open>Determinism of terminal configurations\<close>

lemma reachL_first_step:
  assumes "d \<turnstile>\<^sub>T u \<longrightarrow>\<^sup>* t"
  shows "t = u \<or> (\<exists>w. stepL d u = Some w \<and> d \<turnstile>\<^sub>T w \<longrightarrow>\<^sup>* t)"
  using assms by (induction rule: reachL.induct) (auto intro: reachL.refl reachL.extend)


lemma reachL_comparable:
  assumes "d \<turnstile>\<^sub>T s \<longrightarrow>\<^sup>* t" "d \<turnstile>\<^sub>T s \<longrightarrow>\<^sup>* u"
  shows "d \<turnstile>\<^sub>T t \<longrightarrow>\<^sup>* u \<or> d \<turnstile>\<^sub>T u \<longrightarrow>\<^sup>* t"
  using assms(2,1)
proof (induction arbitrary: t rule: reachL.induct)
  case refl
  then show ?case by (simp add: reachL.refl)
next
  case (extend s u v)
  have comp: "d \<turnstile>\<^sub>T t \<longrightarrow>\<^sup>* u \<or> d \<turnstile>\<^sub>T u \<longrightarrow>\<^sup>* t"
    by (rule extend.IH[OF extend.prems])
  from comp show ?case
  proof
    assume "d \<turnstile>\<^sub>T t \<longrightarrow>\<^sup>* u"
    then show ?thesis using extend.hyps(2) by (blast intro: reachL.extend)
  next
    assume h: "d \<turnstile>\<^sub>T u \<longrightarrow>\<^sup>* t"
    from reachL_first_step[OF h] show ?thesis
    proof
      assume "t = u"
      then show ?thesis using extend.hyps(2) by (blast intro: reachL.extend reachL.refl)
    next
      assume "\<exists>w. stepL d u = Some w \<and> d \<turnstile>\<^sub>T w \<longrightarrow>\<^sup>* t"
      then show ?thesis using extend.hyps(2) by auto
    qed
  qed
qed

lemma reachL_from_terminal:
  assumes "stepL d t = None" "d \<turnstile>\<^sub>T t \<longrightarrow>\<^sup>* u"
  shows "u = t"
  using reachL_first_step[OF assms(2)] assms(1) by auto

theorem reachL_terminal_unique:
  assumes "d \<turnstile>\<^sub>T s \<longrightarrow>\<^sup>* t" "stepL d t = None"
    and "d \<turnstile>\<^sub>T s \<longrightarrow>\<^sup>* u" "stepL d u = None"
  shows "t = u"
  using reachL_comparable[OF assms(1) assms(3)] reachL_from_terminal[OF assms(2)]
    reachL_from_terminal[OF assms(4)] by blast


section \<open>Counting local steps\<close>

text \<open>@{text "stepsL d k s t"} holds when exactly @{text k} local steps lead from
  @{text s} to @{text t}; @{text "withinL d k s t"} allows any number up to @{text k}.\<close>

inductive stepsL :: "('q,'a,'b) transition \<Rightarrow> nat \<Rightarrow> ('q,'a,'b) configuration \<Rightarrow>
    ('q,'a,'b) configuration \<Rightarrow> bool"
  for d where
  refl: "stepsL d 0 s s"
| extend: "stepsL d k s u \<Longrightarrow> stepL d u = Some v \<Longrightarrow> stepsL d (Suc k) s v"

definition withinL :: "('q,'a,'b) transition \<Rightarrow> nat \<Rightarrow> ('q,'a,'b) configuration \<Rightarrow>
    ('q,'a,'b) configuration \<Rightarrow> bool" where
  "withinL d k s t \<longleftrightarrow> (\<exists>m\<le>k. stepsL d m s t)"

lemma stepsL_reachL: "stepsL d k s t \<Longrightarrow> reachL d s t"
  by (induction rule: stepsL.induct) (auto intro: reachL.intros)

lemma stepsL_eq: "stepsL d k s t \<Longrightarrow> k = l \<Longrightarrow> stepsL d l s t"
  by blast

lemma stepsL_join:
  assumes "stepsL d k a b" "stepsL d l b c"
  shows "stepsL d (k + l) a c"
  using assms(2,1) by (induction rule: stepsL.induct) (auto intro: stepsL.extend)

lemma stepsL_one: "stepL d a = Some b \<Longrightarrow> stepsL d (Suc 0) a b"
  by (rule stepsL.extend[OF stepsL.refl])

lemma stepsL_then: "stepL d a = Some b \<Longrightarrow> stepsL d k b c \<Longrightarrow> stepsL d (Suc k) a c"
  using stepsL_join[OF stepsL_one] by fastforce

lemma withinL_exact: "stepsL d k s t \<Longrightarrow> withinL d k s t"
  unfolding withinL_def by blast

lemma withinL_reachL: "withinL d k s t \<Longrightarrow> reachL d s t"
  unfolding withinL_def by (blast intro: stepsL_reachL)

lemma withinL_trans: "withinL d k a b \<Longrightarrow> withinL d l b c \<Longrightarrow> withinL d (k + l) a c"
  unfolding withinL_def by (blast dest: stepsL_join add_le_mono)

lemma withinL_mono: "withinL d k a b \<Longrightarrow> k \<le> l \<Longrightarrow> withinL d l a b"
  unfolding withinL_def by (blast intro: order_trans)

lemma withinL_one: "stepL d a = Some b \<Longrightarrow> withinL d 1 a b"
  unfolding withinL_def by (rule exI[of _ "Suc 0"], rule conjI, simp, rule stepsL_one)

lemma reachL_stepsL:
 "reachL d s t \<Longrightarrow> \<exists>k. stepsL d k s t"
 by (induction rule: reachL.induct) (blast intro: stepsL.intros)+

end
