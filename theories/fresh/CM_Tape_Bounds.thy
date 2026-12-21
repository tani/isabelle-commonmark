theory CM_Tape_Bounds
  imports CM_Tape_Layout
begin

section \<open>Finite control, uniform bounds and terminal uniqueness for sweeps\<close>

subsection \<open>Finite alphabet and control\<close>

instance tape_cell :: (finite, finite) finite
proof
  let ?f = "\<lambda>x :: unit + ('a \<Rightarrow> 'b option) + unit.
    case x of Inl _ \<Rightarrow> LeftEnd | Inr (Inl t) \<Rightarrow> Column t | Inr (Inr _) \<Rightarrow> RightEnd"
  have "surj ?f"
  proof (rule surjI)
    fix y :: "('a,'b) tape_cell"
    show "?f (case y of LeftEnd \<Rightarrow> Inl () | Column t \<Rightarrow> Inr (Inl t) | RightEnd \<Rightarrow> Inr (Inr ())) = y"
      by (cases y) simp_all
  qed
  then have "UNIV = range ?f" by (simp add: surj_def image_def set_eq_iff)
  moreover have "finite (range ?f)" by (rule finite_imageI) simp
  ultimately show "finite (UNIV :: ('a,'b) tape_cell set)" by simp
qed

instance sweep_state :: (finite, finite, finite) finite
proof
  let ?f = "\<lambda>x :: 'a + 'a + ('a \<times> 'b \<times> 'c option) + ('a \<times> 'b)
      + ('a \<times> 'b \<times> 'c option) + 'a + unit.
    case x of
      Inl q \<Rightarrow> Start q
    | Inr (Inl q) \<Rightarrow> Ready q
    | Inr (Inr (Inl (q,i,x))) \<Rightarrow> Pushing q i x
    | Inr (Inr (Inr (Inl (q,i)))) \<Rightarrow> Seeking q i
    | Inr (Inr (Inr (Inr (Inl (q,i,x))))) \<Rightarrow> Pulling q i x
    | Inr (Inr (Inr (Inr (Inr (Inl q))))) \<Rightarrow> Reset q
    | Inr (Inr (Inr (Inr (Inr (Inr _))))) \<Rightarrow> Accept"
  have "surj ?f"
  proof (rule surjI)
    fix y :: "('a,'b,'c) sweep_state"
    show "?f (case y of
        Start q \<Rightarrow> Inl q
      | Ready q \<Rightarrow> Inr (Inl q)
      | Pushing q i x \<Rightarrow> Inr (Inr (Inl (q,i,x)))
      | Seeking q i \<Rightarrow> Inr (Inr (Inr (Inl (q,i))))
      | Pulling q i x \<Rightarrow> Inr (Inr (Inr (Inr (Inl (q,i,x)))))
      | Reset q \<Rightarrow> Inr (Inr (Inr (Inr (Inr (Inl q)))))
      | Accept \<Rightarrow> Inr (Inr (Inr (Inr (Inr (Inr ())))))) = y"
      by (cases y) simp_all
  qed
  then have "UNIV = range ?f" by (simp add: surj_def image_def set_eq_iff)
  moreover have "finite (range ?f)" by (rule finite_imageI) simp
  ultimately show "finite (UNIV :: ('a,'b,'c) sweep_state set)" by simp
qed

lemma sweep_control:
  fixes p :: "('q::finite,'i::finite,'a::finite) program"
  shows "finite_control UNIV UNIV UNIV (sweep p)"
  unfolding finite_control_def by (auto split: option.splits)

lemma sweep_table_finite:
  fixes p :: "('q::finite,'i::finite,'a::finite) program"
  shows "finite (finite_table UNIV UNIV (sweep p))"
  by (rule local_table_finite[OF sweep_control])

text \<open>Every reachable configuration stays in the finite control and alphabet, and the
  work tape never changes length. The output is excluded from the work size.\<close>
theorem sweep_reach_bounds:
  fixes p :: "('q::finite,'i::finite,'a::finite) program"
  assumes "sweep p \<turnstile>\<^sub>T c \<longrightarrow>\<^sup>* c'"
  shows "alphabet_ok UNIV UNIV UNIV c' \<and> tape_size c' = tape_size c"
proof -
  have "alphabet_ok UNIV UNIV UNIV c'"
    using local_alphabet_invariant[OF assms sweep_control] by (cases c) simp
  with tape_invariant[OF assms] show ?thesis by simp
qed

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


subsection \<open>Acceptance is entered only by Ready-Finish\<close>

lemma sweep_accept_blocked [simp]: "sweep p Accept a = None"
  by (cases a) simp_all

lemma stepL_accept_terminal [simp]: "stepL (sweep p) (Conf Accept l r out) = None"
  by (cases r) simp_all

lemma sweep_instruction_accept:
  assumes "sweep p q a = Some (Write Accept b m z)"
  shows "\<exists>q' v. q = Ready q' \<and> a = Column v \<and> p q' v = Finish
    \<and> b = Column v \<and> m = Stay \<and> z = None"
  using assms by (cases q; cases a; auto split: action.splits option.splits; (case_tac x33; auto)?)

lemma sweep_enters_accept:
  assumes "stepL (sweep p) c = Some c'" "control c' = Accept"
  shows "\<exists>q l v r out. c = Conf (Ready q) l (Column v # r) out \<and> p q v = Finish
    \<and> c' = Conf Accept l (Column v # r) out"
proof (cases c)
  case (Conf q l rs out)
  then show ?thesis
  proof (cases rs)
    case Nil
    with Conf assms show ?thesis by simp
  next
    case (Cons a r)
    obtain st b m z where ins: "sweep p q a = Some (Write st b m z)"
      using assms Conf Cons by (cases "sweep p q a") (auto split: instruction.splits)
    have "st = Accept" using assms Conf Cons ins
      by (cases m; cases l; cases z) (auto simp: Let_def split: if_splits)
    with sweep_instruction_accept[OF ins[unfolded this]] obtain q' v where
      "q = Ready q'" "a = Column v" "p q' v = Finish"
      "b = Column v" "m = Stay" "z = None" by blast
    with assms Conf Cons ins show ?thesis by auto
  qed
qed

lemma reachL_last_step:
  assumes "d \<turnstile>\<^sub>T s \<longrightarrow>\<^sup>* t" "s \<noteq> t"
  shows "\<exists>u. d \<turnstile>\<^sub>T s \<longrightarrow>\<^sup>* u \<and> stepL d u = Some t"
  using assms by (cases rule: reachL.cases) auto

theorem sweep_accept_only_by_finish:
  assumes "sweep p \<turnstile>\<^sub>T s \<longrightarrow>\<^sup>* t" "control t = Accept" "control s \<noteq> Accept"
  shows "\<exists>q l v r out. sweep p \<turnstile>\<^sub>T s \<longrightarrow>\<^sup>* Conf (Ready q) l (Column v # r) out
    \<and> p q v = Finish \<and> t = Conf Accept l (Column v # r) out"
proof -
  have "s \<noteq> t" using assms(2,3) by auto
  then obtain u where "sweep p \<turnstile>\<^sub>T s \<longrightarrow>\<^sup>* u" "stepL (sweep p) u = Some t"
    using reachL_last_step[OF assms(1)] by blast
  with sweep_enters_accept[OF _ assms(2)] show ?thesis by blast
qed

lemma sweep_pop_underflow_blocked:
  "p q v = Pop r i \<Longrightarrow> v i = None \<Longrightarrow>
   stepL (sweep p) (Conf (Ready q) l (Column v # rs) out) = None"
  by simp

theorem sweep_accept_result_unique:
  assumes "sweep p \<turnstile>\<^sub>T s \<longrightarrow>\<^sup>* t" "control t = Accept"
    and "sweep p \<turnstile>\<^sub>T s \<longrightarrow>\<^sup>* t'" "control t' = Accept"
  shows "t = t' \<and> result t = result t'"
proof -
  have "stepL (sweep p) t = None" using assms(2) by (cases t) simp
  moreover have "stepL (sweep p) t' = None" using assms(4) by (cases t') simp
  ultimately have "t = t'" using reachL_terminal_unique[OF assms(1) _ assms(3)] by blast
  then show ?thesis by simp
qed

corollary sweep_blocked_cannot_accept:
  assumes "stepL (sweep p) c = None" "control c \<noteq> Accept"
    "sweep p \<turnstile>\<^sub>T c \<longrightarrow>\<^sup>* t"
  shows "control t \<noteq> Accept"
  using reachL_from_terminal[OF assms(1,3)] assms(2) by simp

subsection \<open>Boot layout size\<close>

theorem boot_space:
  assumes "sweep p \<turnstile>\<^sub>T boot n p0 s \<longrightarrow>\<^sup>* c"
  shows "tape_size c = n + 2"
  using tape_invariant[OF assms] by (simp add: boot_def)

end
