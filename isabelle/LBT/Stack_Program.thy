theory Stack_Program
imports CommonMark.Linear_Tape
begin

section \<open>Four bounded stacks of bits\<close>

datatype reg = W | X | Y | Z
type_synonym mem = "reg \<Rightarrow> bool list"
type_synonym tops = "reg \<Rightarrow> bool option"
type_synonym testS = "tops \<Rightarrow> bool"

fun peekS :: "bool list \<Rightarrow> bool option" where
 "peekS [] = None"
| "peekS (b#bs) = Some b"
definition topsS :: "mem \<Rightarrow> tops" where "topsS m = (\<lambda>r. peekS (m r))"
definition fitsS :: "nat \<Rightarrow> mem \<Rightarrow> bool" where "fitsS k m = (\<forall>r. length (m r) \<le> k)"

datatype atomS = NopS | PushS reg bool | PopS reg | EmitS bool
fun actS :: "atomS \<Rightarrow> mem \<Rightarrow> mem" where
 "actS NopS m = m"
| "actS (PushS r b) m = m(r := b#m r)"
| "actS (PopS r) m = m(r := tl (m r))"
| "actS (EmitS b) m = m"

fun bitsS :: "atomS \<Rightarrow> bool list" where
 "bitsS (EmitS b) = [b]"
| "bitsS _ = []"

datatype progS = SkipS | DoS atomS | SeqS progS progS | IfS testS progS progS | WhileS testS progS

inductive execS for k where
 skip: "fitsS k m \<Longrightarrow> execS k SkipS m [] m"
| act: "fitsS k m \<Longrightarrow> fitsS k (actS a m) \<Longrightarrow> execS k (DoS a) m (bitsS a) (actS a m)"
| seq: "execS k p m u n \<Longrightarrow> execS k q n v l \<Longrightarrow> execS k (SeqS p q) m (u@v) l"
| yes: "g (topsS m) \<Longrightarrow> execS k p m u n \<Longrightarrow> execS k (IfS g p q) m u n"
| no: "\<not> g (topsS m) \<Longrightarrow> execS k q m u n \<Longrightarrow> execS k (IfS g p q) m u n"
| stop: "\<not> g (topsS m) \<Longrightarrow> fitsS k m \<Longrightarrow> execS k (WhileS g p) m [] m"
| loop: "g (topsS m) \<Longrightarrow> execS k p m u n \<Longrightarrow> execS k (WhileS g p) n v l \<Longrightarrow> execS k (WhileS g p) m (u@v) l"

type_synonym 'q controller = "'q \<Rightarrow> tops \<Rightarrow> ('q \<times> atomS) option"
definition closedS :: "'q set \<Rightarrow> 'q controller \<Rightarrow> bool" where
 "closedS Q d = (finite Q \<and> (\<forall>q\<in>Q. \<forall>ts p a. d q ts = Some (p,a) \<longrightarrow> p\<in>Q))"

inductive runS for d k where
 refl: "fitsS k m \<Longrightarrow> runS d k q m [] q m"
| step: "fitsS k m \<Longrightarrow> d q (topsS m) = Some (p,a) \<Longrightarrow> runS d k p (actS a m) u r n \<Longrightarrow>
       runS d k q m (bitsS a @ u) r n"

lemma fitsS_mono: "fitsS k m \<Longrightarrow> k\<le>l \<Longrightarrow> fitsS l m"
 unfolding fitsS_def by (blast intro: order_trans)

lemma execS_fits: "execS k p m w n \<Longrightarrow> fitsS k m \<and> fitsS k n"
 by (induction rule: execS.induct) auto

lemma execS_mono: "execS k p m w n \<Longrightarrow> k\<le>l \<Longrightarrow> execS l p m w n"
 by (induction rule: execS.induct) (auto intro: execS.intros fitsS_mono)

lemma runS_fits: "runS d k p m w q n \<Longrightarrow> fitsS k m \<and> fitsS k n"
 by (induction rule: runS.induct) auto

lemma reg_finite: "finite (UNIV::reg set)"
proof -
 have reg_all: "(UNIV::reg set)={W,X,Y,Z}" by (rule set_eqI, rename_tac a, case_tac a) auto
 show ?thesis by (subst reg_all) simp
qed
end
