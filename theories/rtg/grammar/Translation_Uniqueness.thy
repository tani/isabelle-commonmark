theory Translation_Uniqueness
  imports Productions
begin

section \<open>Functionality of the unbounded semantics\<close>

text \<open>The derivation judgement is a partial function of the inherited
  store. This is independent of machines, certificates and of
  well-formedness: names designate fixed productions, and every
  alternative of a phrase is chosen by the visible tops of the stacks.\<close>

definition deterministic :: "('i,'a,'out) translation \<Rightarrow> bool" where
  "deterministic T \<longleftrightarrow> (\<forall>s y t b y' t' b'. T s y t b \<longrightarrow> T s y' t' b' \<longrightarrow>
     y = y' \<and> t = t' \<and> b = b')"

lemma iterate_deterministic:
  assumes A: "deterministic A"
  shows "iterate_rule R g A s y t b \<Longrightarrow> iterate_rule R g A s y' t' b' \<Longrightarrow>
    y = y' \<and> t = t' \<and> b = b'"
proof (induction arbitrary: y' t' b' rule: iterate_rule.induct)
  case (exit s)
  from exit.prems show ?case
    by (auto elim: iterate_rule.cases simp: exit.hyps)
next
  case (step s u t k v w l)
  note A1 = step.hyps(1,2) and IH = step.IH
  from step.prems show ?case
  proof (cases rule: iterate_rule.cases)
    case exit
    with A1 show ?thesis by simp
  next
    case (step u' t1 k' v' l')
    note S = step
    from A A1(2) S have "u = u'" "t = t1" "k = k'"
      unfolding deterministic_def by blast+
    with IH S show ?thesis by blast
  qed
qed

lemma iterate_deterministic_rule:
  "deterministic A \<Longrightarrow> deterministic (iterate_rule R g A)"
  by (simp add: deterministic_def[of "iterate_rule R g A"] iterate_deterministic)

lemma derive_deterministic:
  "deterministic (derive p)"
proof (induction p)
  case Silent
  then show ?case by (simp add: deterministic_def)
next
  case (Store i a)
  then show ?case by (simp add: deterministic_def)
next
  case (Discard i)
  then show ?case by (simp add: deterministic_def)
next
  case (Yield c)
  then show ?case by (simp add: deterministic_def)
next
  case (Follow p q)
  show ?case unfolding derive.simps deterministic_def
  proof (intro allI impI, elim exE conjE)
    fix s y t b y' t' b' u v r k l u' v' r' k' l'
    assume p1: "derive p s u r k" and q1: "derive q r v t l"
      and p2: "derive p s u' r' k'" and q2: "derive q r' v' t' l'"
      and "y = u @ v" "b = max k l" "y' = u' @ v'" "b' = max k' l'"
    moreover from Follow.IH(1) p1 p2 have "u = u'" "r = r'" "k = k'"
      unfolding deterministic_def by blast+
    moreover from Follow.IH(2) q1 q2 \<open>r = r'\<close> have "v = v'" "t = t'" "l = l'"
      unfolding deterministic_def by blast+
    ultimately show "y = y' \<and> t = t' \<and> b = b'" by simp
  qed
next
  case (Predict f)
  show ?case unfolding derive.simps deterministic_def
  proof (intro allI impI)
    fix s y t b y' t' b'
    assume "derive (f (peek s)) s y t b" "derive (f (peek s)) s y' t' b'"
    with Predict.IH[OF rangeI, of "peek s"] show "y = y' \<and> t = t' \<and> b = b'"
      unfolding deterministic_def by blast
  qed
next
  case (Repeat R g p)
  then show ?case by (simp add: iterate_deterministic_rule)
qed

lemma meaning_deterministic: "deterministic (meaning G)"
  unfolding start_expansion
  by (rule derive_deterministic)

theorem translates_unique:
  "translates G xs ys b \<Longrightarrow> translates G xs zs c \<Longrightarrow> ys = zs \<and> b = c"
proof -
  assume "translates G xs ys b" "translates G xs zs c"
  then obtain t k t' k' where m: "meaning G (input_attributes G xs) ys t k"
    "meaning G (input_attributes G xs) zs t' k'" and "b = max (length xs) k"
    "c = max (length xs) k'"
    unfolding translates_def by blast
  with meaning_deterministic[of G] show ?thesis unfolding deterministic_def by blast
qed

theorem generates_unique:
  "generates G xs ys \<Longrightarrow> generates G xs zs \<Longrightarrow> ys = zs"
  unfolding generates_def using translates_unique by blast

end
