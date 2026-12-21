theory Stack_Machine
imports CommonMark.Linear_Tape
begin

text \<open>Lay out four bit stacks in parallel tape tracks. Local sweeps implement each
  primitive stack instruction while preserving a fixed number of columns.\<close>

section \<open>Four bounded stacks of bits\<close>

text \<open>Name the four binary stacks simulated by parallel tracks on one tape.\<close>
datatype reg = W | X | Y | Z

text \<open>Assign a word of bits to each stack register.\<close>
type_synonym mem = "reg \<Rightarrow> bool list"

text \<open>Record only the top bit or emptiness of each stack for finite control.\<close>
type_synonym tops = "reg \<Rightarrow> bool option"

text \<open>Allow a branch to inspect the visible stack tops.\<close>
type_synonym testS = "tops \<Rightarrow> bool"

text \<open>Read a stack without removing its leading bit.\<close>
fun peekS :: "bool list \<Rightarrow> bool option" where
 "peekS [] = None"
| "peekS (b#bs) = Some b"

text \<open>Collect the observations available to the controller.\<close>
definition topsS :: "mem \<Rightarrow> tops" where "topsS m = (\<lambda>r. peekS (m r))"

text \<open>Require every register to fit within the same stack capacity.\<close>
definition fitsS :: "nat \<Rightarrow> mem \<Rightarrow> bool" where "fitsS k m = (\<forall>r. length (m r) \<le> k)"

text \<open>Choose a primitive operation that updates one stack or emits a bit.\<close>
datatype atomS = NopS | PushS reg bool | PopS reg | EmitS bool

text \<open>Describe the memory effect of a primitive instruction.\<close>
fun actS :: "atomS \<Rightarrow> mem \<Rightarrow> mem" where
 "actS NopS m = m"
| "actS (PushS r b) m = m(r := b#m r)"
| "actS (PopS r) m = m(r := tl (m r))"
| "actS (EmitS b) m = m"

text \<open>Separate the output of a primitive instruction from its work storage.\<close>
fun bitsS :: "atomS \<Rightarrow> bool list" where
 "bitsS (EmitS b) = [b]"
| "bitsS _ = []"

text \<open>Build structured programs from primitive actions, tests and iteration.\<close>
datatype progS = SkipS | DoS atomS | SeqS progS progS | IfS testS progS progS | WhileS testS progS

text \<open>Under the stack capacity, a program takes an initial bank, emits a
  word and leaves a final bank.\<close>

text \<open>Relate initial and final memories with the emitted word and capacity bound.\<close>
inductive execS ::
  "nat \<Rightarrow> progS \<Rightarrow> mem \<Rightarrow> bool list \<Rightarrow> mem \<Rightarrow> bool"
  ("_ \<turnstile>\<^sub>S _ : _ \<midarrow> _ \<rightarrow> _" [51, 51, 51, 51, 51] 50)
  for k where
  skip:
   "fitsS k m \<Longrightarrow>
    k \<turnstile>\<^sub>S SkipS : m \<midarrow> [] \<rightarrow> m"
| act:
   "fitsS k m \<Longrightarrow>
    fitsS k (actS a m) \<Longrightarrow>
    k \<turnstile>\<^sub>S (DoS a) : m \<midarrow> (bitsS a) \<rightarrow> (actS a m)"
| seq:
   "k \<turnstile>\<^sub>S p : m \<midarrow> u \<rightarrow> n \<Longrightarrow>
    k \<turnstile>\<^sub>S q : n \<midarrow> v \<rightarrow> l \<Longrightarrow>
    k \<turnstile>\<^sub>S (SeqS p q) : m \<midarrow> (u@v) \<rightarrow> l"
| yes:
   "g (topsS m) \<Longrightarrow>
    k \<turnstile>\<^sub>S p : m \<midarrow> u \<rightarrow> n \<Longrightarrow>
    k \<turnstile>\<^sub>S (IfS g p q) : m \<midarrow> u \<rightarrow> n"
| no:
   "\<not> g (topsS m) \<Longrightarrow>
    k \<turnstile>\<^sub>S q : m \<midarrow> u \<rightarrow> n \<Longrightarrow>
    k \<turnstile>\<^sub>S (IfS g p q) : m \<midarrow> u \<rightarrow> n"
| stop:
   "\<not> g (topsS m) \<Longrightarrow>
    fitsS k m \<Longrightarrow>
    k \<turnstile>\<^sub>S (WhileS g p) : m \<midarrow> [] \<rightarrow> m"
| loop:
   "g (topsS m) \<Longrightarrow>
    k \<turnstile>\<^sub>S p : m \<midarrow> u \<rightarrow> n \<Longrightarrow>
    k \<turnstile>\<^sub>S (WhileS g p) : n \<midarrow> v \<rightarrow> l \<Longrightarrow>
    k \<turnstile>\<^sub>S (WhileS g p) : m \<midarrow> (u@v) \<rightarrow> l"

text \<open>Choose a next instruction and control position using only the visible tops.\<close>
type_synonym 'q controller = "'q \<Rightarrow> tops \<Rightarrow> ('q \<times> atomS) option"

text \<open>Require controller successors to stay in the designated control set.\<close>
definition closedS :: "'q set \<Rightarrow> 'q controller \<Rightarrow> bool" where
 "closedS Q d = (finite Q \<and> (\<forall>q\<in>Q. \<forall>ts p a. d q ts = Some (p,a) \<longrightarrow> p\<in>Q))"

text \<open>Express finite controller execution with bounded stacks and accumulated output.\<close>
inductive runS for d k where
 refl: "fitsS k m \<Longrightarrow> runS d k q m [] q m"
| step: "fitsS k m \<Longrightarrow> d q (topsS m) = Some (p,a) \<Longrightarrow> runS d k p (actS a m) u r n \<Longrightarrow>
       runS d k q m (bitsS a @ u) r n"

text \<open>Recover the stack capacity invariant from a structured execution. Used in
  controlS_correct.\<close>
lemma execS_fits: "k \<turnstile>\<^sub>S p : m \<midarrow> w \<rightarrow> n \<Longrightarrow> fitsS k m \<and> fitsS k n" by (induction rule: execS.induct) auto

text \<open>Recover the capacity invariant from a controller run. Used in controlS_enter.\<close>
lemma runS_fits: "runS d k p m w q n \<Longrightarrow> fitsS k m \<and> fitsS k n" by (induction rule: runS.induct) auto

text \<open>Enumerate the four stack registers for finite tape columns.\<close>
lemma reg_finite: "finite (UNIV::reg set)"
proof -
 have reg_all: "(UNIV::reg set)={W,X,Y,Z}" by (rule set_eqI, rename_tac a, case_tac a) auto
 show ?thesis by (subst reg_all) simp
qed

section \<open>Local implementation of four bounded stacks\<close>

text \<open>A cell carries one bit of each stack, or a blank, and a single flag
marking the first column. The top of each stack is at that first column.
One spare column guarantees that a sweep looking for the first blank
always succeeds. No instruction inspects the adjacent cells.\<close>

text \<open>Register finiteness of reg so the local machine can enumerate its control and tape
  choices.\<close>
instance reg :: finite by standard (rule reg_finite)

text \<open>Track the local sweep needed to implement a stack instruction.\<close>
datatype stackPhase =
   AtTop
 | ShiftRight reg bool
 | ReturnLeft
 | SeekBlank reg
 | CarryLeft reg "bool option"
 | SetLeft reg "bool option"

text \<open>Register finiteness of stackPhase so the local machine can enumerate its control
  and tape choices.\<close>
instance stackPhase :: finite
proof
 have eq: "(UNIV :: stackPhase set) = {AtTop, ReturnLeft} \<union>
    range (\<lambda>(i,b). ShiftRight i b) \<union> range SeekBlank \<union>
    range (\<lambda>(i,b). CarryLeft i b) \<union> range (\<lambda>(i,b). SetLeft i b)"
   by (rule set_eqI, rename_tac a, case_tac a) (auto simp: image_iff)
 show "finite (UNIV :: stackPhase set)" by (subst eq) simp
qed

text \<open>Store four aligned stack entries and the first-column marker in a tape cell.\<close>
type_synonym stackCell = "bool \<times> tops"

text \<open>Specialize local instructions to the controller state and sweep phase.\<close>
type_synonym 'q stackInsn = "('q \<times> stackPhase,stackCell,bool) instruction"

text \<open>Specialize tape configurations to the four-track stack simulation.\<close>
type_synonym 'q stackConf = "('q \<times> stackPhase,stackCell,bool) configuration"

text \<open>Begin a primitive stack action at the marked top column.\<close>
fun launchStack :: "'q \<Rightarrow> stackCell \<Rightarrow> atomS \<Rightarrow> 'q stackInsn" where
 "launchStack q c NopS = Write (q,AtTop) c Stay None"
| "launchStack q c (PushS i b) = Write (q,ShiftRight i b) c Stay None"
| "launchStack q c (PopS i) = Write (q,SeekBlank i) c Stay None"
| "launchStack q c (EmitS b) = Write (q,AtTop) c Stay (Some b)"

text \<open>Implement the local steps of a controller instruction or a pending sweep.\<close>
fun stackDelta :: "'q controller \<Rightarrow> ('q \<times> stackPhase,stackCell,bool) transition" where
 "stackDelta d (q,AtTop) (h,c) = (case d q c of
     None \<Rightarrow> None | Some (p,a) \<Rightarrow> Some (launchStack p (h,c) a))"
| "stackDelta d (q,ShiftRight i b) (h,c) =
     (let z = (h,c(i:=Some b)) in case c i of
          None \<Rightarrow> Some (Write (q,ReturnLeft) z Stay None)
        | Some b' \<Rightarrow> Some (Write (q,ShiftRight i b') z MoveRight None))"
| "stackDelta d (q,ReturnLeft) (h,c) =
     (if h then Some (Write (q,AtTop) (h,c) Stay None)
           else Some (Write (q,ReturnLeft) (h,c) MoveLeft None))"
| "stackDelta d (q,SeekBlank i) (h,c) =
     (case c i of None \<Rightarrow> Some (Write (q,CarryLeft i None) (h,c) Stay None)
      | Some _ \<Rightarrow> Some (Write (q,SeekBlank i) (h,c) MoveRight None))"
| "stackDelta d (q,CarryLeft i b) (h,c) =
     (if h then Some (Write (q,AtTop) (h,c) Stay None)
           else Some (Write (q,SetLeft i b) (h,c) MoveLeft None))"
| "stackDelta d (q,SetLeft i b) (h,c) =
     Some (Write (q,CarryLeft i (c i)) (h,c(i:=b)) Stay None)"

text \<open>Combine controller positions with the finite set of sweep phases.\<close>
definition stackStates :: "'q set \<Rightarrow> ('q \<times> stackPhase) set" where
 "stackStates Q = Q \<times> UNIV"

text \<open>Locate the control phase entered by a primitive instruction. Used in stack_closed.\<close>
lemma launch_target:
 "launchStack q c a = Write p y m z \<Longrightarrow> fst p = q" by (cases a) auto

text \<open>Keep the tape controller inside its designated state set. Used in stack_finite.\<close>
lemma stack_closed:
 assumes "closedS Q d" "s \<in> stackStates Q" "stackDelta d s x = Some (Write p y m z)"
 shows "p \<in> stackStates Q"
proof -
 obtain q f where s: "s=(q,f)" by (cases s)
 obtain h c where x: "x=(h,c)" by (cases x)
 have q: "q\<in>Q" using assms(2) by (simp add: s stackStates_def)
 have d: "\<And>p a. d q c = Some (p,a) \<Longrightarrow> p\<in>Q" using assms(1) q unfolding closedS_def by blast
 have tr: "stackDelta d (q,f) (h,c) = Some (Write p y m z)" using assms(3) unfolding s x .
 have "fst p \<in> Q" using tr q
   by (cases f) (auto simp: Let_def split: option.splits prod.splits if_splits dest: launch_target d)
 then show ?thesis by (cases p) (simp add: stackStates_def)
qed

text \<open>Combine the finite register and sweep choices into finite control. Used in
  build_pipeline.\<close>
theorem stack_finite:
 assumes "closedS Q d"
 shows "finite_control (stackStates Q) UNIV UNIV (stackDelta d)"
proof -
 have c: "finite (stackStates Q)" using assms by (simp add: closedS_def stackStates_def)
 show ?thesis unfolding finite_control_def
   using c by (auto split: option.splits intro: stack_closed[OF assms])
qed

section \<open>Column representation\<close>

text \<open>Drop the top level of every register when encoding the next tape column.\<close>
definition tailsS :: "mem \<Rightarrow> mem" where "tailsS m = (\<lambda>i. tl (m i))"

text \<open>Lay the four stacks side by side with blank padding up to the capacity.\<close>
primrec columnsS :: "nat \<Rightarrow> bool \<Rightarrow> mem \<Rightarrow> stackCell list" where
 "columnsS 0 h m = []"
| "columnsS (Suc k) h m = (h,topsS m) # columnsS k False (tailsS m)"

text \<open>Fix the length of the column representation independently of stack contents. The
  simplifier applies this rule automatically.\<close>
lemma columns_length [simp]: "length (columnsS k h m) = k" by (induction k arbitrary: m h) simp_all

text \<open>Compute which visible tops change after updating a register. Used in push_columns.\<close>
lemma tops_update:
 "topsS (m(i:=xs)) = (topsS m)(i:=peekS xs)" by (rule ext) (simp add: topsS_def)

text \<open>Initialize a marked column layout with one spare cell for a sweep.\<close>
definition stackConfig :: "nat \<Rightarrow> 'q \<Rightarrow> mem \<Rightarrow> bool list \<Rightarrow> 'q stackConf" where
 "stackConfig k q m out = Conf (q,AtTop) [] (columnsS (Suc k) True m) out"

text \<open>Relate the tape length to stack capacity including the spare column. The simplifier
  applies this rule automatically.\<close>
lemma stackConfig_size [simp]:
 "tape_size (stackConfig k q m out) = Suc k" by (simp add: stackConfig_def)

text \<open>Read the accumulated output from a simulated stack configuration. The simplifier
  applies this rule automatically.\<close>
lemma stackConfig_result [simp]:
 "result (stackConfig k q m out) = rev out" by (simp add: stackConfig_def)

text \<open>Read the controller position at the top of the simulated stacks. The simplifier
  applies this rule automatically.\<close>
lemma stackConfig_control [simp]:
 "control (stackConfig k q m out) = (q,AtTop)" by (simp add: stackConfig_def)

text \<open>Reduce the configuration alphabet test to the controller state condition. The
  simplifier applies this rule automatically.\<close>
lemma stackConfig_ok [simp]:
 "alphabet_ok (stackStates Q) UNIV UNIV (stackConfig k q m out) \<longleftrightarrow> q\<in>Q"
 by (simp add: stackConfig_def stackStates_def)

section \<open>Simulation by local sweeps\<close>

text \<open>Embed one local transition in the finite reachability relation. Used in
  push_columns.\<close>
lemma one_stepL:
 "stepL d s = Some t \<Longrightarrow> d \<turnstile>\<^sub>T s \<longrightarrow>\<^sup>* t" by (rule reachL.extend[OF reachL.refl])

text \<open>The rightward sweep writes its carried bit and carries the previous
bit to the next column. At the first blank the head reverses direction.
The induction stops the return sweep upon re-entering the starting column,
so it works for every suffix of the tape.\<close>

text \<open>Trace the column shift that implements a push. Used in stack_atom.\<close>
lemma push_columns:
 assumes "length (m i) < n"
 shows "(stackDelta d) \<turnstile>\<^sub>T
      (Conf (q,ShiftRight i b) l (columnsS n h m) out) \<longrightarrow>\<^sup>*
      (Conf (q,ReturnLeft) l (columnsS n h (m(i:=b#m i))) out)"
 using assms
proof (induction n arbitrary: h m b l)
 case 0
 then show ?case by simp
next
 case (Suc n)
 show ?case
 proof (cases "m i")
  case Nil
  have top: "topsS m i = None" by (simp add: topsS_def Nil)
  have tail: "tailsS (m(i:=b#m i)) = tailsS m" by (rule ext) (simp add: tailsS_def Nil)
  show ?thesis by (rule one_stepL, simp only: columnsS.simps tail tops_update) (simp add: Let_def top)
 next
  case (Cons a xs)
  let ?z = "(h,(topsS m)(i:=Some b))"
  let ?t = "(tailsS m)(i:=a#tailsS m i)"
  obtain k where n: "n = Suc k" using Suc.prems Cons by (cases n) auto
  have top: "topsS m i = Some a" by (simp add: topsS_def Cons)
  have tail: "tailsS (m(i:=b#m i)) = ?t" by (rule ext) (simp add: tailsS_def Cons)
  have len: "length (tailsS m i) < n"
    using Suc.prems by (simp add: tailsS_def Cons)
  have first: "(stackDelta d) \<turnstile>\<^sub>T
        (Conf (q,ShiftRight i b) l (columnsS (Suc n) h m) out) \<longrightarrow>\<^sup>*
        (Conf (q,ShiftRight i a) (?z#l) (columnsS n False (tailsS m)) out)"
    by (rule one_stepL) (simp add: Let_def top n)
  have sweep: "(stackDelta d) \<turnstile>\<^sub>T
        (Conf (q,ShiftRight i a) (?z#l) (columnsS n False (tailsS m)) out) \<longrightarrow>\<^sup>*
        (Conf (q,ReturnLeft) (?z#l) (columnsS n False ?t) out)"
    by (rule Suc.IH[where m="tailsS m", OF len])
  show ?thesis
    by (rule reachL.extend[OF reachL_join[OF first sweep]], simp only: columnsS.simps tail tops_update) (simp add: n)
 qed
qed

text \<open>For a pop the outward sweep leaves the tape unchanged. On the way
back, one step moves left carrying the old symbol, and a stationary step
stores it, saving the displaced symbol for the next move. An empty stack
thus remains empty.\<close>

text \<open>Trace the opposite shift that implements a pop. Used in stack_atom.\<close>
lemma pop_columns:
 assumes "length (m i) < n"
 shows "(stackDelta d) \<turnstile>\<^sub>T
      (Conf (q,SeekBlank i) l (columnsS n h m) out) \<longrightarrow>\<^sup>*
      (Conf (q,CarryLeft i (topsS m i)) l (columnsS n h (m(i:=tl (m i)))) out)"
 using assms
proof (induction n arbitrary: h m l)
 case 0
 then show ?case by simp
next
 case (Suc n)
 show ?case
 proof (cases "m i")
  case Nil
  have top: "topsS m i = None" by (simp add: topsS_def Nil)
  have eq: "m(i:=tl (m i)) = m" by (rule ext) (simp add: Nil)
  show ?thesis by (rule one_stepL, subst eq) (simp add: top)
 next
  case (Cons a xs)
  let ?z = "(h,topsS m)"
  let ?b = "topsS (tailsS m) i"
  let ?t = "(tailsS m)(i:=tl (tailsS m i))"
  obtain k where n: "n = Suc k" using Suc.prems Cons by (cases n) auto
  have top: "topsS m i = Some a" by (simp add: topsS_def Cons)
  have head: "topsS (m(i:=tl (m i))) = (topsS m)(i:=?b)"
    by (rule ext) (simp add: topsS_def tailsS_def)
  have tail: "tailsS (m(i:=tl (m i))) = ?t" by (rule ext) (simp add: tailsS_def)
  have len: "length (tailsS m i) < n"
    using Suc.prems by (simp add: tailsS_def Cons)
  have first: "(stackDelta d) \<turnstile>\<^sub>T
        (Conf (q,SeekBlank i) l (columnsS (Suc n) h m) out) \<longrightarrow>\<^sup>*
        (Conf (q,SeekBlank i) (?z#l) (columnsS n False (tailsS m)) out)"
    by (rule one_stepL) (simp add: top n)
  have sweep: "(stackDelta d) \<turnstile>\<^sub>T
        (Conf (q,SeekBlank i) (?z#l) (columnsS n False (tailsS m)) out) \<longrightarrow>\<^sup>*
        (Conf (q,CarryLeft i ?b) (?z#l) (columnsS n False ?t) out)"
    by (rule Suc.IH[where m="tailsS m", OF len])
  have leftward: "(stackDelta d) \<turnstile>\<^sub>T
        (Conf (q,SeekBlank i) l (columnsS (Suc n) h m) out) \<longrightarrow>\<^sup>*
        (Conf (q,SetLeft i ?b) l (?z#columnsS n False ?t) out)"
    by (rule reachL.extend[OF reachL_join[OF first sweep]]) (simp add: n)
  show ?thesis by (rule reachL.extend[OF leftward], simp only: columnsS.simps head tail) simp
 qed
qed

section \<open>Controller simulation\<close>

text \<open>Simulate a complete primitive instruction by a finite local sweep. Used in
  stack_run.\<close>
lemma stack_atom:
 assumes tr: "d q (topsS m) = Some (p,a)" and fit: "fitsS k m"
 shows "(stackDelta d) \<turnstile>\<^sub>T (stackConfig k q m out) \<longrightarrow>\<^sup>*
        (stackConfig k p (actS a m) (rev (bitsS a) @ out))"
proof (cases a)
 case NopS
 show ?thesis by (rule one_stepL) (simp add: stackConfig_def tr NopS)
next
 case (EmitS b)
 show ?thesis by (rule one_stepL) (simp add: stackConfig_def tr EmitS)
next
 case (PushS i b)
 have len: "length (m i) < Suc k" using fit[unfolded fitsS_def, THEN spec, of i] by simp
 have first: "(stackDelta d) \<turnstile>\<^sub>T (stackConfig k q m out) \<longrightarrow>\<^sup>*
        (Conf (p,ShiftRight i b) [] (columnsS (Suc k) True m) out)"
   by (rule one_stepL) (simp add: stackConfig_def tr PushS)
 have sweep: "(stackDelta d) \<turnstile>\<^sub>T
        (Conf (p,ShiftRight i b) [] (columnsS (Suc k) True m) out) \<longrightarrow>\<^sup>*
        (Conf (p,ReturnLeft) [] (columnsS (Suc k) True (m(i:=b#m i))) out)"
   by (rule push_columns) (rule len)
 show ?thesis by (rule reachL.extend[OF reachL_join[OF first sweep]])
   (simp add: stackConfig_def PushS)
next
 case (PopS i)
 have len: "length (m i) < Suc k" using fit[unfolded fitsS_def, THEN spec, of i] by simp
 have first: "(stackDelta d) \<turnstile>\<^sub>T (stackConfig k q m out) \<longrightarrow>\<^sup>*
        (Conf (p,SeekBlank i) [] (columnsS (Suc k) True m) out)"
   by (rule one_stepL) (simp add: stackConfig_def tr PopS)
 have sweep: "(stackDelta d) \<turnstile>\<^sub>T
        (Conf (p,SeekBlank i) [] (columnsS (Suc k) True m) out) \<longrightarrow>\<^sup>*
        (Conf (p,CarryLeft i (topsS m i)) [] (columnsS (Suc k) True (m(i:=tl (m i)))) out)"
   by (rule pop_columns) (rule len)
 show ?thesis by (rule reachL.extend[OF reachL_join[OF first sweep]])
   (simp add: stackConfig_def PopS)
qed

text \<open>Compose local sweeps to implement a controller run. Used in execS_correct.\<close>
theorem stack_run:
 assumes "runS d k p m w q n"
 shows "(stackDelta d) \<turnstile>\<^sub>T (stackConfig k p m out) \<longrightarrow>\<^sup>* (stackConfig k q n (rev w @ out))"
 using assms
proof (induction arbitrary: out rule: runS.induct)
 case (refl m q)
 then show ?case by (simp add: reachL.refl)
next
 case (step m q p a u r n)
 have first: "(stackDelta d) \<turnstile>\<^sub>T (stackConfig k q m out) \<longrightarrow>\<^sup>*
          (stackConfig k p (actS a m) (rev (bitsS a) @ out))"
   by (rule stack_atom, rule step.hyps(2), rule step.hyps(1))
 show ?case using reachL_join[OF first step.IH[of "rev (bitsS a) @ out"]] by simp
qed

text \<open>Ensure a stopped controller has no outgoing local instruction. Used in
  execS_correct.\<close>
theorem stack_stop:
 "d q (topsS m) = None \<Longrightarrow> stepL (stackDelta d) (stackConfig k q m out) = None"
 by (simp add: stackConfig_def)

section \<open>Initial tape\<close>

text \<open>The head starts on the first cell. Filling just track W means
copying each input bit to a column, padding with blank columns and
marking the initial column, even for the empty input.\<close>

text \<open>Embed an input bit into the main stack track.\<close>
definition bitColumn :: "bool \<Rightarrow> tops" where
 "bitColumn b = (\<lambda>r. if r=W then Some b else None)"

text \<open>Pad unused tape positions with an empty column.\<close>
definition blankColumn :: tops where
 "blankColumn = (\<lambda>_. None)"

text \<open>Distinguish the head end of the bank for return sweeps.\<close>
fun markFirst :: "bool \<Rightarrow> tops list \<Rightarrow> stackCell list" where
 "markFirst h [] = []"
| "markFirst h (c#cs) = (h,c)#markFirst False cs"

text \<open>Identify the marked column layout of the initial bank. Used in stack_input.\<close>
lemma columns_initial:
 assumes "length xs \<le> n"
 shows "columnsS n h (\<lambda>r. if r=W then xs else []) =
   markFirst h (map bitColumn xs @ replicate (n - length xs) blankColumn)"
 using assms
proof (induction n arbitrary: xs h)
 case 0
 then show ?case by simp
next
 case (Suc n)
 show ?case
 proof (cases xs)
  case Nil
  have ih: "columnsS n False (\<lambda>_. []) = markFirst False (replicate n blankColumn)"
   using Suc.IH[of "[]" False] by simp
  have head: "topsS (\<lambda>_. []) = blankColumn" by (simp add: topsS_def blankColumn_def)
  have tail: "tailsS (\<lambda>_. []) = (\<lambda>_. [])" by (simp add: tailsS_def)
  show ?thesis by (subst Nil) (simp add: Nil ih head tail)
 next
  case (Cons b bs)
  have len: "length bs \<le> n" using Suc.prems Cons by simp
  have head: "topsS (\<lambda>r. if r=W then b#bs else []) = bitColumn b"
   by (rule ext) (simp add: topsS_def bitColumn_def)
  have tail: "tailsS (\<lambda>r. if r=W then b#bs else []) = (\<lambda>r. if r=W then bs else [])"
   by (rule ext) (simp add: tailsS_def)
  show ?thesis by (subst Cons) (simp add: Cons head tail Suc.IH[OF len])
 qed
qed

text \<open>Connect the encoded input tape with the initial stack configuration. Used in
  successfulL_raw.\<close>
theorem stack_input:
 assumes "length xs \<le> k"
 shows "stackConfig k q (\<lambda>r. if r=W then xs else []) [] =
   Conf (q,AtTop) [] (markFirst True (map bitColumn xs @ replicate (Suc k - length xs) blankColumn)) []"
 unfolding stackConfig_def using columns_initial[of xs "Suc k" True] assms by simp

text \<open>Distinguish an unused column from one carrying a source bit. The simplifier applies
  this rule automatically.\<close>
lemma blankColumn_distinct [simp]: "bitColumn b \<noteq> blankColumn"
proof
 assume "bitColumn b = blankColumn"
 then have "bitColumn b W = blankColumn W" by simp
 then show False by (simp add: bitColumn_def blankColumn_def)
qed

text \<open>Recover the main track contribution of a tape column.\<close>
definition readColumn :: "stackCell \<Rightarrow> bool list" where
 "readColumn c = (case snd c W of None \<Rightarrow> [] | Some b \<Rightarrow> [b])"

section \<open>Control states as program positions\<close>

text \<open>A control state records the next instruction and its statically
determined continuation. Entering a loop body puts the loop test back on
the continuation. Repeating the loop returns to exactly that same test.
The resulting set of positions is finite even for divergent programs.\<close>

text \<open>Schedule the next primitive action from a list of pending programs.\<close>
fun controlS :: "progS list controller" where
 "controlS [] ts = None"
| "controlS (SkipS#ks) ts = Some (ks,NopS)"
| "controlS (DoS a#ks) ts = Some (ks,a)"
| "controlS (SeqS p q#ks) ts = Some (p#q#ks,NopS)"
| "controlS (IfS g p q#ks) ts = Some ((if g ts then p else q)#ks,NopS)"
| "controlS (WhileS g p#ks) ts =
     Some ((if g ts then p#WhileS g p#ks else ks),NopS)"

text \<open>Enumerate pending program positions needed to execute a structured program.\<close>
primrec positionsS :: "progS \<Rightarrow> progS list \<Rightarrow> progS list set" where
 "positionsS SkipS ks = {SkipS#ks}"
| "positionsS (DoS a) ks = {DoS a#ks}"
| "positionsS (SeqS p q) ks =
      insert (SeqS p q#ks) (positionsS p (q#ks) \<union> positionsS q ks)"
| "positionsS (IfS g p q) ks =
      insert (IfS g p q#ks) (positionsS p ks \<union> positionsS q ks)"
| "positionsS (WhileS g p) ks =
      insert (WhileS g p#ks) (positionsS p (WhileS g p#ks))"

text \<open>Include the entry position in the program position set. Used in positionsS_closed.\<close>
lemma positionsS_entry [simp]: "p#ks \<in> positionsS p ks" by (cases p) simp_all

text \<open>Bound the positions of a structured program by a finite set. Used in
  controlS_finite.\<close>
lemma positionsS_finite: "finite (positionsS p ks)" by (induction p arbitrary: ks) simp_all

text \<open>Keep the possible continuations within that position set. Used in controlS_finite.\<close>
lemma positionsS_closed:
 "u \<in> positionsS p ks \<Longrightarrow> controlS u ts = Some (v,a) \<Longrightarrow> v\<in>positionsS p ks \<or> v=ks"
 by (induction p arbitrary: ks) (auto split: if_splits, metis positionsS_entry)

text \<open>Collect controller states used by the finite simulation.\<close>
definition statesS :: "progS \<Rightarrow> progS list set" where
 "statesS p = insert [] (positionsS p [])"

text \<open>Include the starting instruction in the controller states. The simplifier applies
  this rule automatically.\<close>
lemma statesS_start [simp]: "[p] \<in> statesS p" by (simp add: statesS_def)

text \<open>Include the empty continuation used at termination. The simplifier applies this
  rule automatically.\<close>
lemma statesS_end [simp]: "[] \<in> statesS p" by (simp add: statesS_def)

text \<open>Show that the program scheduler only needs finitely many control states. Used in
  build_pipeline.\<close>
theorem controlS_finite: "closedS (statesS p) controlS"
 by (auto simp: closedS_def statesS_def positionsS_finite dest: positionsS_closed)

section \<open>Simulation with an arbitrary continuation\<close>

text \<open>Relate program entry to the first scheduling decision. Used in
  controlS_continuation.\<close>
lemma controlS_enter:
 assumes step: "controlS s (topsS m) = Some (p,NopS)"
     and tail: "runS controlS k p m w r n"
 shows "runS controlS k s m w r n"
proof -
 have m: "fitsS k m" using runS_fits[OF tail] by simp
 have tail_run: "runS controlS k p (actS NopS m) w r n" using tail by simp
 show ?thesis using runS.step[OF m step tail_run] by simp
qed

text \<open>Resume the saved continuation after finishing a subprogram. Used in
  controlS_correct.\<close>
lemma controlS_continuation:
 assumes run: "k \<turnstile>\<^sub>S p : m \<midarrow> u \<rightarrow> n" and tail: "runS controlS k ks n v r l"
 shows "runS controlS k (p#ks) m (u@v) r l"
 using run tail
proof (induction arbitrary: ks v rule: execS.induct)
 case skip
 show ?case using controlS_enter[OF _ skip.prems, where s="SkipS#ks"] by simp
next
 case (act m a)
 show ?case by (rule runS.step[OF act.hyps(1) _ act.prems]) simp
next
 case (seq p m u n q w j)
 have rest: "runS controlS k (q#ks) n (w@v) r l" by (rule seq.IH(2)[OF seq.prems])
 show ?case using controlS_enter[OF controlS.simps(4) seq.IH(1)[OF rest]] by simp
next
 case (yes g m p u n q)
 show ?case by (rule controlS_enter[OF _ yes.IH[OF yes.prems]]) (simp add: yes.hyps)
next
 case (no g m q u n p)
 show ?case by (rule controlS_enter[OF _ no.IH[OF no.prems]]) (simp add: no.hyps)
next
 case (stop g m p)
 show ?case using controlS_enter[OF _ stop.prems, where s="WhileS g p#ks"]
   by (simp add: stop.hyps)
next
 case (loop g m p u n w j)
 have rest: "runS controlS k (WhileS g p#ks) n (w@v) r l" by (rule loop.IH(2)[OF loop.prems])
 show ?case using controlS_enter[OF _ loop.IH(1)[OF rest], where s="WhileS g p#ks"]
   by (simp add: loop.hyps)
qed

text \<open>Connect structured execution to a run of the program scheduler. Used in
  execS_correct.\<close>
theorem controlS_correct:
 assumes h: "k \<turnstile>\<^sub>S p : m \<midarrow> w \<rightarrow> n"
 shows "runS controlS k [p] m w [] n"
 using controlS_continuation[OF h runS.refl[OF conjunct2[OF execS_fits[OF h]]], where ks="[]"]
 by simp

section \<open>Prefix codes for binary data\<close>

text \<open>Represent program values as leaves and ordered binary pairs.\<close>
datatype datumL = NilL | PairL datumL datumL

text \<open>Give each tree a self-delimiting bit string for the main stack.\<close>
primrec bitsL :: "datumL \<Rightarrow> bool list" where
 "bitsL NilL = [False]"
| "bitsL (PairL a b) = True # bitsL a @ bitsL b"

text \<open>Measure storage by the bit length of that tree representation.\<close>
abbreviation costL where "costL t \<equiv> length (bitsL t)"

text \<open>The norm counts bits in the prefix encoding of a binary tree.\<close>

text \<open>Introduce notation for the bit length of a binary tree so that the operands are
  visible in the surrounding judgements.\<close>
notation costL ("\<parallel>_\<parallel>")

text \<open>Recover the first binary tree without disturbing an arbitrary suffix. Used in
  bitsL_inj.\<close>
lemma bitsL_prefix:
 "(bitsL a @ u = bitsL b @ v) = (a=b \<and> u=v)"
 by (induction a arbitrary: b u v) (case_tac b; simp_all add: conj_assoc)+

text \<open>Deduce injectivity of the tree code by prefix cancellation. Used in
  grammar_bits_iff.\<close>
theorem bitsL_inj: "bitsL a = bitsL b \<Longrightarrow> a=b"
 using bitsL_prefix[of a "[]" b "[]"] by simp

text \<open>Reserve at least one bit even for a leaf value. Used in builds_groupL.\<close>
lemma bitsL_positive: "0 < \<parallel>x\<parallel>" by (cases x) simp_all

text \<open>Initialize the main stack with a word and leave all auxiliary stacks empty.\<close>
definition bank :: "bool list \<Rightarrow> mem" where
 "bank w = (\<lambda>r. if r=W then w else [])"

text \<open>Reduce the initial bank capacity test to the length of the supplied word. The
  simplifier applies this rule automatically.\<close>
lemma bank_fits [simp]: "fitsS k (bank w) \<longleftrightarrow> length w \<le> k"
 by (auto simp: fitsS_def bank_def split: if_splits)

text \<open>Specify a silent stack transformation that returns the auxiliary stacks empty.\<close>
abbreviation actsL where "actsL k p xs ys \<equiv> k \<turnstile>\<^sub>S p : (bank xs) \<midarrow> [] \<rightarrow> (bank ys)"

text \<open>A silent stack action transforms the first stack with the other stacks
  initially and finally empty.\<close>

text \<open>Introduce notation for a silent action on the first stack so that the operands are
  visible in the surrounding judgements.\<close>
notation actsL ("_ \<turnstile>\<^sub>A _ : _ \<Down> _" [51, 51, 51, 51] 50)

text \<open>Compose two silent actions through their common intermediate word. Used in
  wrapL_correct.\<close>
lemma seqL: "k \<turnstile>\<^sub>A p : xs \<Down> ys \<Longrightarrow> k \<turnstile>\<^sub>A q : ys \<Down> zs \<Longrightarrow> k \<turnstile>\<^sub>A (SeqS p q) : xs \<Down> zs"
 using execS.seq[where u="[]" and v="[]"] by simp

text \<open>Implement pushing a bit when the stack has a free position. Used in wrapL_correct.\<close>
lemma pushL: "Suc (length xs) \<le> k \<Longrightarrow> k \<turnstile>\<^sub>A (DoS (PushS W b)) : xs \<Down> (b#xs)"
proof -
 have eq: "actS (PushS W b) (bank xs) = bank (b#xs)" by (rule ext) (simp add: bank_def)
 show "Suc (length xs) \<le> k \<Longrightarrow> k \<turnstile>\<^sub>A (DoS (PushS W b)) : xs \<Down> (b#xs)"
   using execS.act[where a="PushS W b" and k=k and m="bank xs"] by (simp add: eq del: actS.simps)
qed

text \<open>Implement removing the first bit of a nonempty main stack. Used in drainS_exec.\<close>
lemma popL: "Suc (length xs) \<le> k \<Longrightarrow> k \<turnstile>\<^sub>A (DoS (PopS W)) : (b#xs) \<Down> xs"
proof -
 have eq: "actS (PopS W) (bank (b#xs)) = bank xs" by (rule ext) (simp add: bank_def)
 show "Suc (length xs) \<le> k \<Longrightarrow> k \<turnstile>\<^sub>A (DoS (PopS W)) : (b#xs) \<Down> xs"
   using execS.act[where a="PopS W" and k=k and m="bank (b#xs)"] by (simp add: eq del: actS.simps)
qed

section \<open>Streaming the result of a stack program\<close>

text \<open>The first stack contains the first output bit at its top.  A final
loop emits each bit before popping it.  It neither allocates another copy
on the work tape nor reads the append-only output.\<close>

text \<open>Emit the main stack in order until no bits remain.\<close>
definition drainS :: progS where
 "drainS = WhileS (\<lambda>t. t W \<noteq> None)
    (SeqS (IfS (\<lambda>t. t W = Some True) (DoS (EmitS True)) (DoS (EmitS False)))
          (DoS (PopS W)))"

text \<open>Emit the visible bit selected by the top test. Used in drainS_exec.\<close>
lemma emitS_top:
 assumes fit: "Suc (length bs) \<le> k"
 shows "k \<turnstile>\<^sub>S (IfS (\<lambda>t. t W = Some True) (DoS (EmitS True)) (DoS (EmitS False))) :
         (bank (b#bs)) \<midarrow> [b] \<rightarrow> (bank (b#bs))"
proof -
 have emit: "k \<turnstile>\<^sub>S (DoS (EmitS b)) : (bank (b#bs)) \<midarrow> [b] \<rightarrow> (bank (b#bs))"
   using execS.act[where k=k and a="EmitS b" and m="bank (b#bs)"] fit by simp
 show ?thesis
 proof (cases b)
  case True
  show ?thesis
   by (rule execS.yes) (simp add: topsS_def bank_def True, use emit True in simp)
 next
  case False
  show ?thesis
   by (rule execS.no) (simp add: topsS_def bank_def False, use emit False in simp)
 qed
qed

text \<open>Write the entire main word and restore the empty bank. Used in build_word_machine.\<close>
lemma drainS_exec:
 assumes "length bs \<le> k"
 shows "k \<turnstile>\<^sub>S drainS : (bank bs) \<midarrow> bs \<rightarrow> (bank [])"
 using assms
proof (induction bs)
 case Nil
 show ?case unfolding drainS_def
   by (rule execS.stop) (simp_all add: topsS_def bank_def fitsS_def)
next
 case (Cons b bs)
 have fit: "Suc (length bs) \<le> k" using Cons.prems by simp
 have rest: "k \<turnstile>\<^sub>S drainS : (bank bs) \<midarrow> bs \<rightarrow> (bank [])" using Cons.IH fit by simp
 have body: "k \<turnstile>\<^sub>S (SeqS (IfS (\<lambda>t. t W = Some True) (DoS (EmitS True)) (DoS (EmitS False)))
             (DoS (PopS W))) : (bank (b#bs)) \<midarrow> [b] \<rightarrow> (bank bs)"
   using execS.seq[OF emitS_top[OF fit, where b=b] popL[OF fit, where b=b]] by simp
 show ?case unfolding drainS_def
   using execS.loop[OF _ body rest[unfolded drainS_def]]
   by (simp add: topsS_def bank_def)
qed

section \<open>Deterministic local execution\<close>

text \<open>Expose the first step of a nontrivial local run. Used in reachL_to_halt.\<close>
lemma reachL_first:
 assumes path: "d \<turnstile>\<^sub>T s \<longrightarrow>\<^sup>* t" and first: "stepL d s = Some u"
 shows "s=t \<or> d \<turnstile>\<^sub>T u \<longrightarrow>\<^sup>* t"
 using path first
proof (induction rule: reachL.induct)
 case refl
 then show ?case by simp
next
 case (extend s r v)
 show ?case
 proof (cases "s=r")
  case True
  then have "u=v" using extend.prems extend.hyps(2) by simp
  then show ?thesis by (simp add: reachL.refl)
 next
  case False
  then have tail: "d \<turnstile>\<^sub>T u \<longrightarrow>\<^sup>* r" using extend.IH extend.prems by blast
  show ?thesis using reachL.extend[OF tail extend.hyps(2)] by blast
 qed
qed

text \<open>Follow local transitions to a halting configuration. Used in execS_correct.\<close>
lemma reachL_to_halt:
 assumes halt: "d \<turnstile>\<^sub>T s \<longrightarrow>\<^sup>* t" "stepL d t = None" and path: "d \<turnstile>\<^sub>T s \<longrightarrow>\<^sup>* u"
 shows "d \<turnstile>\<^sub>T u \<longrightarrow>\<^sup>* t"
 using path halt(1)
proof (induction rule: reachL.induct)
 case refl
 then show ?case by simp
next
 case (extend s r v)
 show ?case using reachL_first[OF extend.IH[OF extend.prems] extend.hyps(2)] halt(2) extend.hyps(2) by auto
qed

text \<open>Exclude further progress from an already halted configuration. Used in
  execS_correct.\<close>
lemma reachL_from_halt:
 assumes "d \<turnstile>\<^sub>T s \<longrightarrow>\<^sup>* t" "stepL d s = None"
 shows "s=t"
 using assms by (induction rule: reachL.induct) auto

text \<open>Specialize the local tape interpreter to structured stack programs.\<close>
abbreviation machineS where "machineS \<equiv> stackDelta controlS"

text \<open>Every reachable configuration has the prescribed size and uses
the fixed alphabets. From every such configuration the same terminal
configuration is reachable, excluding spurious stops at tape boundaries.\<close>

text \<open>State the successful bounded computation required of the compiled machine.\<close>
definition successfulL where
 "successfulL Q p k xs ys \<longleftrightarrow>
   (let s = stackConfig k [p] (bank xs) [] in
     length xs \<le> k \<and> alphabet_ok Q UNIV UNIV s \<and>
     (\<exists>t. machineS \<turnstile>\<^sub>T s \<longrightarrow>\<^sup>* t \<and> stepL machineS t = None \<and> control t = ([],AtTop) \<and> result t = ys \<and>
       (\<forall>u. machineS \<turnstile>\<^sub>T s \<longrightarrow>\<^sup>* u \<longrightarrow>
         tape_size u = Suc k \<and> alphabet_ok Q UNIV UNIV u \<and>
         machineS \<turnstile>\<^sub>T u \<longrightarrow>\<^sup>* t \<and> (stepL machineS u = None \<longrightarrow> u=t))))"

text \<open>Realize a bounded stack computation on the marked work tape. Used in
  build_pipeline.\<close>
theorem execS_correct:
 assumes run: "k \<turnstile>\<^sub>S p : (bank xs) \<midarrow> ys \<rightarrow> (bank [])"
 shows "finite_control (stackStates (statesS p)) UNIV UNIV machineS \<and>
        successfulL (stackStates (statesS p)) p k xs ys"
proof -
 let ?Q = "stackStates (statesS p)"
 let ?s = "stackConfig k [p] (bank xs) []"
 let ?t = "stackConfig k [] (bank []) (rev ys)"
 have fin: "finite_control ?Q UNIV UNIV machineS" by (rule stack_finite[OF controlS_finite])
 have init: "alphabet_ok ?Q UNIV UNIV ?s" by simp
 have lim: "length xs \<le> k" using execS_fits[OF run] by simp
 have path: "machineS \<turnstile>\<^sub>T ?s \<longrightarrow>\<^sup>* ?t"
   using stack_run[OF controlS_correct[OF run], where out="[]"] by simp
 have stop: "stepL machineS ?t = None" by (rule stack_stop) simp
 have inv: "\<forall>u. machineS \<turnstile>\<^sub>T ?s \<longrightarrow>\<^sup>* u \<longrightarrow>
    tape_size u = Suc k \<and> alphabet_ok ?Q UNIV UNIV u \<and>
    machineS \<turnstile>\<^sub>T u \<longrightarrow>\<^sup>* ?t \<and> (stepL machineS u = None \<longrightarrow> u=?t)"
 proof (intro allI impI)
  fix u assume h: "machineS \<turnstile>\<^sub>T ?s \<longrightarrow>\<^sup>* u"
  have tail: "machineS \<turnstile>\<^sub>T u \<longrightarrow>\<^sup>* ?t" by (rule reachL_to_halt[OF path stop h])
  show "tape_size u = Suc k \<and> alphabet_ok ?Q UNIV UNIV u \<and>
        machineS \<turnstile>\<^sub>T u \<longrightarrow>\<^sup>* ?t \<and> (stepL machineS u = None \<longrightarrow> u=?t)"
    using tape_invariant[OF h] local_alphabet_invariant[OF h fin init] tail
          reachL_from_halt[OF tail] by simp
 qed
 show ?thesis unfolding successfulL_def Let_def
   by (intro conjI fin lim init exI[where x="?t"] path stop inv) (simp_all add: stackConfig_def)
qed

text \<open>Expose the layout, halting condition and output required by the transducer
  specification. Used in machine_table.\<close>
lemma successfulL_raw:
 assumes run: "successfulL Q p k xs ys"
 defines "s \<equiv> Conf ([p],AtTop) []
      (markFirst True (map bitColumn xs @ replicate (Suc k - length xs) blankColumn)) []"
 shows "\<exists>t. machineS \<turnstile>\<^sub>T s \<longrightarrow>\<^sup>* t \<and> stepL machineS t = None \<and> control t = ([],AtTop) \<and> result t = ys \<and>
   (\<forall>u. machineS \<turnstile>\<^sub>T s \<longrightarrow>\<^sup>* u \<longrightarrow> tape_size u = Suc k \<and> alphabet_ok Q UNIV UNIV u)"
proof -
 have fit: "length xs \<le> k" using run unfolding successfulL_def Let_def by blast
 have init: "stackConfig k [p] (bank xs) [] = s"
   unfolding bank_def s_def by (rule stack_input[OF fit])
 show ?thesis using run unfolding successfulL_def Let_def init by blast
qed

end
