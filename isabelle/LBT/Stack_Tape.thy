theory Stack_Tape
imports Stack_Program
begin

section \<open>Local implementation of four bounded stacks\<close>

text \<open>A cell carries one bit of each stack, or a blank, and a single flag
marking the first column. The top of each stack is at that first column.
One spare column guarantees that a sweep looking for the first blank
always succeeds. No instruction inspects the adjacent cells.\<close>

instance reg :: finite by standard (rule reg_finite)

datatype stackPhase =
   AtTop
 | ShiftRight reg bool
 | ReturnLeft
 | SeekBlank reg
 | CarryLeft reg "bool option"
 | SetLeft reg "bool option"

instance stackPhase :: finite
proof
 have eq: "(UNIV :: stackPhase set) = {AtTop, ReturnLeft} \<union>
    range (\<lambda>(i,b). ShiftRight i b) \<union> range SeekBlank \<union>
    range (\<lambda>(i,b). CarryLeft i b) \<union> range (\<lambda>(i,b). SetLeft i b)"
   by (rule set_eqI, rename_tac a, case_tac a) (auto simp: image_iff)
 show "finite (UNIV :: stackPhase set)" by (subst eq) simp
qed

type_synonym stackCell = "bool \<times> tops"
type_synonym 'q stackInsn = "('q \<times> stackPhase,stackCell,bool) instruction"
type_synonym 'q stackConf = "('q \<times> stackPhase,stackCell,bool) configuration"

fun launchStack :: "'q \<Rightarrow> stackCell \<Rightarrow> atomS \<Rightarrow> 'q stackInsn" where
 "launchStack q c NopS = Write (q,AtTop) c Stay None"
| "launchStack q c (PushS i b) = Write (q,ShiftRight i b) c Stay None"
| "launchStack q c (PopS i) = Write (q,SeekBlank i) c Stay None"
| "launchStack q c (EmitS b) = Write (q,AtTop) c Stay (Some b)"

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

definition stackStates :: "'q set \<Rightarrow> ('q \<times> stackPhase) set" where
 "stackStates Q = Q \<times> UNIV"

lemma launch_target:
 "launchStack q c a = Write p y m z \<Longrightarrow> fst p = q"
 by (cases a) auto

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

theorem stack_finite:
 assumes "closedS Q d"
 shows "finite_control (stackStates Q) UNIV UNIV (stackDelta d)"
proof -
 have c: "finite (stackStates Q)" using assms by (simp add: closedS_def stackStates_def)
 show ?thesis unfolding finite_control_def
   using c by (auto split: option.splits intro: stack_closed[OF assms])
qed

section \<open>Column representation\<close>

definition tailsS :: "mem \<Rightarrow> mem" where "tailsS m = (\<lambda>i. tl (m i))"
primrec columnsS :: "nat \<Rightarrow> bool \<Rightarrow> mem \<Rightarrow> stackCell list" where
 "columnsS 0 h m = []"
| "columnsS (Suc k) h m = (h,topsS m) # columnsS k False (tailsS m)"

lemma columns_length [simp]: "length (columnsS k h m) = k"
 by (induction k arbitrary: m h) simp_all

lemma tops_update:
 "topsS (m(i:=xs)) = (topsS m)(i:=peekS xs)"
 by (rule ext) (simp add: topsS_def)
lemma tails_update:
 "tailsS (m(i:=xs)) = (tailsS m)(i:=tl xs)"
 by (rule ext) (simp add: tailsS_def)

definition stackConfig :: "nat \<Rightarrow> 'q \<Rightarrow> mem \<Rightarrow> bool list \<Rightarrow> 'q stackConf" where
 "stackConfig k q m out = Conf (q,AtTop) [] (columnsS (Suc k) True m) out"

lemma stackConfig_size [simp]:
 "tape_size (stackConfig k q m out) = Suc k"
 by (simp add: stackConfig_def)
lemma stackConfig_result [simp]:
 "result (stackConfig k q m out) = rev out"
 by (simp add: stackConfig_def)
lemma stackConfig_control [simp]:
 "control (stackConfig k q m out) = (q,AtTop)"
 by (simp add: stackConfig_def)
lemma stackConfig_ok [simp]:
 "alphabet_ok (stackStates Q) UNIV UNIV (stackConfig k q m out) \<longleftrightarrow> q\<in>Q"
 by (simp add: stackConfig_def stackStates_def)

section \<open>Simulation by local sweeps\<close>

lemma one_stepL:
 "stepL d s = Some t \<Longrightarrow> reachL d s t"
 by (rule reachL.extend[OF reachL.refl])

text \<open>The rightward sweep writes its carried bit and carries the previous
bit to the next column. At the first blank the head reverses direction.
The induction stops the return sweep upon re-entering the starting column,
so it works for every suffix of the tape.\<close>

lemma push_columns:
 assumes "length (m i) < n"
 shows "reachL (stackDelta d)
      (Conf (q,ShiftRight i b) l (columnsS n h m) out)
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
  have tail: "tailsS (m(i:=b#m i)) = tailsS m"
   by (rule ext) (simp add: tailsS_def Nil)
  show ?thesis by (rule one_stepL, simp only: columnsS.simps tail tops_update) (simp add: Let_def top)
 next
  case (Cons a xs)
  let ?z = "(h,(topsS m)(i:=Some b))"
  let ?t = "(tailsS m)(i:=a#tailsS m i)"
  obtain k where n: "n = Suc k" using Suc.prems Cons by (cases n) auto
  have top: "topsS m i = Some a" by (simp add: topsS_def Cons)
  have tail: "tailsS (m(i:=b#m i)) = ?t"
    by (rule ext) (simp add: tailsS_def Cons)
  have len: "length (tailsS m i) < n"
    using Suc.prems by (simp add: tailsS_def Cons)
  have first: "reachL (stackDelta d)
        (Conf (q,ShiftRight i b) l (columnsS (Suc n) h m) out)
        (Conf (q,ShiftRight i a) (?z#l) (columnsS n False (tailsS m)) out)"
    by (rule one_stepL) (simp add: Let_def top n)
  have sweep: "reachL (stackDelta d)
        (Conf (q,ShiftRight i a) (?z#l) (columnsS n False (tailsS m)) out)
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

lemma pop_columns:
 assumes "length (m i) < n"
 shows "reachL (stackDelta d)
      (Conf (q,SeekBlank i) l (columnsS n h m) out)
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
  have tail: "tailsS (m(i:=tl (m i))) = ?t"
    by (rule ext) (simp add: tailsS_def)
  have len: "length (tailsS m i) < n"
    using Suc.prems by (simp add: tailsS_def Cons)
  have first: "reachL (stackDelta d)
        (Conf (q,SeekBlank i) l (columnsS (Suc n) h m) out)
        (Conf (q,SeekBlank i) (?z#l) (columnsS n False (tailsS m)) out)"
    by (rule one_stepL) (simp add: top n)
  have sweep: "reachL (stackDelta d)
        (Conf (q,SeekBlank i) (?z#l) (columnsS n False (tailsS m)) out)
        (Conf (q,CarryLeft i ?b) (?z#l) (columnsS n False ?t) out)"
    by (rule Suc.IH[where m="tailsS m", OF len])
  have leftward: "reachL (stackDelta d)
        (Conf (q,SeekBlank i) l (columnsS (Suc n) h m) out)
        (Conf (q,SetLeft i ?b) l (?z#columnsS n False ?t) out)"
    by (rule reachL.extend[OF reachL_join[OF first sweep]]) (simp add: n)
  show ?thesis by (rule reachL.extend[OF leftward], simp only: columnsS.simps head tail) simp
 qed
qed

section \<open>Controller simulation\<close>

lemma stack_atom:
 assumes tr: "d q (topsS m) = Some (p,a)" and fit: "fitsS k m"
 shows "reachL (stackDelta d) (stackConfig k q m out)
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
 have first: "reachL (stackDelta d) (stackConfig k q m out)
        (Conf (p,ShiftRight i b) [] (columnsS (Suc k) True m) out)"
   by (rule one_stepL) (simp add: stackConfig_def tr PushS)
 have sweep: "reachL (stackDelta d)
        (Conf (p,ShiftRight i b) [] (columnsS (Suc k) True m) out)
        (Conf (p,ReturnLeft) [] (columnsS (Suc k) True (m(i:=b#m i))) out)"
   by (rule push_columns) (rule len)
 show ?thesis by (rule reachL.extend[OF reachL_join[OF first sweep]])
   (simp add: stackConfig_def PushS)
next
 case (PopS i)
 have len: "length (m i) < Suc k" using fit[unfolded fitsS_def, THEN spec, of i] by simp
 have first: "reachL (stackDelta d) (stackConfig k q m out)
        (Conf (p,SeekBlank i) [] (columnsS (Suc k) True m) out)"
   by (rule one_stepL) (simp add: stackConfig_def tr PopS)
 have sweep: "reachL (stackDelta d)
        (Conf (p,SeekBlank i) [] (columnsS (Suc k) True m) out)
        (Conf (p,CarryLeft i (topsS m i)) [] (columnsS (Suc k) True (m(i:=tl (m i)))) out)"
   by (rule pop_columns) (rule len)
 show ?thesis by (rule reachL.extend[OF reachL_join[OF first sweep]])
   (simp add: stackConfig_def PopS)
qed

theorem stack_run:
 assumes "runS d k p m w q n"
 shows "reachL (stackDelta d) (stackConfig k p m out) (stackConfig k q n (rev w @ out))"
 using assms
proof (induction arbitrary: out rule: runS.induct)
 case (refl m q)
 then show ?case by (simp add: reachL.refl)
next
 case (step m q p a u r n)
 have first: "reachL (stackDelta d) (stackConfig k q m out)
          (stackConfig k p (actS a m) (rev (bitsS a) @ out))"
   by (rule stack_atom, rule step.hyps(2), rule step.hyps(1))
 show ?case using reachL_join[OF first step.IH[of "rev (bitsS a) @ out"]] by simp
qed

theorem stack_stop:
 "d q (topsS m) = None \<Longrightarrow> stepL (stackDelta d) (stackConfig k q m out) = None"
 by (simp add: stackConfig_def)

section \<open>Initial tape\<close>

text \<open>The head starts on the first cell. Filling just track W means
copying each input bit to a column, padding with blank columns and
marking the initial column, even for the empty input.\<close>

definition bitColumn :: "bool \<Rightarrow> tops" where
 "bitColumn b = (\<lambda>r. if r=W then Some b else None)"
definition blankColumn :: tops where
 "blankColumn = (\<lambda>_. None)"

fun markFirst :: "bool \<Rightarrow> tops list \<Rightarrow> stackCell list" where
 "markFirst h [] = []"
| "markFirst h (c#cs) = (h,c)#markFirst False cs"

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

theorem stack_input:
 assumes "length xs \<le> k"
 shows "stackConfig k q (\<lambda>r. if r=W then xs else []) [] =
   Conf (q,AtTop) [] (markFirst True (map bitColumn xs @ replicate (Suc k - length xs) blankColumn)) []"
 unfolding stackConfig_def using columns_initial[of xs "Suc k" True] assms by simp

lemma bitColumn_inj: "inj bitColumn"
proof (rule injI)
 fix b c
 assume "bitColumn b = bitColumn c"
 then have "bitColumn b W = bitColumn c W" by simp
 then show "b = c" by (simp add: bitColumn_def)
qed

lemma blankColumn_distinct [simp]: "bitColumn b \<noteq> blankColumn"
proof
 assume "bitColumn b = blankColumn"
 then have "bitColumn b W = blankColumn W" by simp
 then show False by (simp add: bitColumn_def blankColumn_def)
qed

definition readColumn :: "stackCell \<Rightarrow> bool list" where
 "readColumn c = (case snd c W of None \<Rightarrow> [] | Some b \<Rightarrow> [b])"

lemma stack_input_decode:
 "concat (map readColumn (markFirst h (map bitColumn xs @ replicate n blankColumn))) = xs"
proof (induction xs arbitrary: h)
 case Nil
 then show ?case by (induction n arbitrary: h) (simp_all add: readColumn_def blankColumn_def)
next
 case (Cons b xs)
 have head: "readColumn (h,bitColumn b) = [b]" by (simp add: readColumn_def bitColumn_def)
 show ?case by (simp add: head Cons.IH)
qed

end
