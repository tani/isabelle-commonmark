theory Block_Stack
imports Opening_Space
begin

section \<open>Defunctionalizing container recursion\<close>

text \<open>A suspended caller has one return instruction and its already
constructed siblings. No caller retains a copy of the input, the reference
table, an inherited path or an absolute fuel counter. Spent slots remember
the distances between fuel levels in unary. A return crosses these slots to
restore exactly the fuel of its continuation.\<close>

datatype return_kind = RQuote | RItem nat "nat option" nat
datatype block_slot = Spent | Saved return_kind siblings

fun as_frame :: "return_kind \<Rightarrow> frame" where
 "as_frame RQuote = QuoteFrame"
| "as_frame (RItem d start w) = ItemFrame w"

fun stack_path :: "block_slot list \<Rightarrow> pathCM" where
 "stack_path [] = []"
| "stack_path (Spent # ks) = stack_path ks"
| "stack_path (Saved r s # ks) = stack_path ks @ [as_frame r]"

fun resumeB :: "return_kind \<Rightarrow> siblings \<Rightarrow> cursorB \<Rightarrow> cursorB" where
 "resumeB RQuote s (Cursor child ds xs) =
   Cursor (addB s (Some (Quote (rev (flushB child))))) ds xs"
| "resumeB (RItem d start w) s (Cursor child ds xs) =
   Cursor (addItem s d start child) ds xs"

datatype decisionB = StopB | AdvanceB bool cursorB
   | DescendB return_kind siblings line bool cursorB

definition decision :: "tables \<Rightarrow> pathCM \<Rightarrow> line option \<Rightarrow> bool
   \<Rightarrow> cursorB \<Rightarrow> decisionB" where
 "decision t path fl e c =
   (case c of Cursor s ds src \<Rightarrow> (case src of [] \<Rightarrow> StopB | x#xs \<Rightarrow>
     (let (l,present) = (case fl of None \<Rightarrow> view path (Line 0 x) | Some p \<Rightarrow> (p,True))
     in if \<not>present then StopB else
        (case openLine t False True l of
          BlankLine \<Rightarrow> (if e \<and> fl=None then StopB else AdvanceB e (Cursor (blankB s) ds xs))
        | Quoted q \<Rightarrow> DescendB RQuote s q False (Cursor emptyB ds src)
        | Item d start w body \<Rightarrow>
            DescendB (RItem d start w) s body (blank body) (Cursor emptyB ds src)
        | opn \<Rightarrow> (let (v,env,rest) = leaf t path opn l ds src
                  in AdvanceB False (Cursor (addB s v) env rest))))))"

fun expandB :: "nat \<Rightarrow> tables \<Rightarrow> pathCM \<Rightarrow> cursorB \<Rightarrow> decisionB \<Rightarrow> cursorB" where
 "expandB n t path c StopB = c"
| "expandB n t path c (AdvanceB e z) = sequenceB n t path None e z"
| "expandB n t path c (DescendB r s p b z) =
   sequenceB n t path None False
     (resumeB r s (sequenceB n t (path @ [as_frame r]) (Some p) b z))"

lemma sequence_unfold:
 "sequenceB (Suc n) t path fl e c = expandB n t path c (decision t path fl e c)"
proof (cases c)
 case (Cursor s ds src)
 show ?thesis
 proof (cases src)
  case Nil
  then show ?thesis by (simp add: Cursor decision_def)
 next
  case (Cons x xs)
  obtain l present where l: "(case fl of None \<Rightarrow> view path (Line 0 x) | Some p \<Rightarrow> (p,True)) = (l,present)"
    by (rule prod.exhaust)
  show ?thesis by (cases "openLine t False True l")
     (simp_all add: Cursor Cons decision_def l split: if_splits cursorB.splits prod.splits)
 qed
qed

datatype block_machine =
   InvokeB nat "line option" bool cursorB "block_slot list"
 | YieldB nat cursorB "block_slot list"

fun block_step :: "tables \<Rightarrow> block_machine \<Rightarrow> block_machine option" where
 "block_step t (InvokeB 0 fl e c ks) = Some (YieldB 0 c ks)"
| "block_step t (InvokeB (Suc n) fl e c ks) =
   (case decision t (stack_path ks) fl e c of
      StopB \<Rightarrow> Some (YieldB (Suc n) c ks)
    | AdvanceB b z \<Rightarrow> Some (InvokeB n None b z (Spent#ks))
    | DescendB r s p b z \<Rightarrow> Some (InvokeB n (Some p) b z (Saved r s#ks)))"
| "block_step t (YieldB n c []) = None"
| "block_step t (YieldB n c (Spent#ks)) = Some (YieldB (Suc n) c ks)"
| "block_step t (YieldB n c (Saved r s#ks)) =
     Some (InvokeB n None False (resumeB r s c) (Spent#ks))"

inductive block_run for t where
 idle: "block_run t u u"
| take_step: "block_step t u = Some v \<Longrightarrow> block_run t v w \<Longrightarrow> block_run t u w"

lemma block_run_join:
 "block_run t u v \<Longrightarrow> block_run t v w \<Longrightarrow> block_run t u w"
 by (induction rule: block_run.induct) (auto intro: block_run.take_step)

lemma cross_spent:
 "block_run t (YieldB n z (Spent#ks)) (YieldB (Suc n) z ks)"
 by (rule block_run.take_step[OF _ block_run.idle]) simp

theorem sequence_simulation:
 "block_run t (InvokeB n fl e c ks)
   (YieldB n (sequenceB n t (stack_path ks) fl e c) ks)"
proof (induction n arbitrary: fl e c ks)
 case 0
 show ?case by (rule block_run.take_step[OF _ block_run.idle]) simp
next
 case (Suc n)
 show ?case
 proof (cases "decision t (stack_path ks) fl e c")
  case StopB
  show ?thesis by (rule block_run.take_step[OF _ block_run.idle])
     (simp only: block_step.simps sequence_unfold StopB expandB.simps decisionB.case)
 next
  case (AdvanceB b z)
  have h: "block_run t (InvokeB n None b z (Spent#ks))
     (YieldB (Suc n) (sequenceB n t (stack_path ks) None b z) ks)"
   using block_run_join[OF Suc.IH[of None b z "Spent#ks"] cross_spent] by simp
  show ?thesis
   by (simp only: sequence_unfold AdvanceB expandB.simps, rule block_run.take_step[OF _ h])
      (simp add: AdvanceB)
 next
  case (DescendB r s p b z)
  let ?child = "sequenceB n t (stack_path ks @ [as_frame r]) (Some p) b z"
  let ?parent = "resumeB r s ?child"
  let ?v = "YieldB (Suc n) (sequenceB n t (stack_path ks) None False ?parent) ks"
  have h: "block_run t (InvokeB n None False ?parent (Spent#ks)) ?v"
    using block_run_join[OF Suc.IH[of None False ?parent "Spent#ks"] cross_spent] by simp
  have k: "block_run t (YieldB n ?child (Saved r s#ks)) ?v"
    by (rule block_run.take_step[OF _ h]) simp
  have l: "block_run t (InvokeB n (Some p) b z (Saved r s#ks)) (YieldB n ?child (Saved r s#ks))"
    using Suc.IH[of "Some p" b z "Saved r s#ks"] by simp
  show ?thesis
    by (simp only: sequence_unfold DescendB expandB.simps,
        rule block_run.take_step[OF _ block_run_join[OF l k]]) (simp add: DescendB)
 qed
qed

section \<open>Finite return alphabet and unary budget\<close>

definition startsB :: "nat option set" where
 "startsB = insert None (Some ` {..<10^9})"

definition kindsB :: "return_kind set" where
 "kindsB = insert RQuote ((\<lambda>(d,k,w). RItem d k w) ` ({..127} \<times> startsB \<times> {..17}))"

lemma finite_kindsB: "finite kindsB"
 by (simp add: kindsB_def startsB_def)

lemma item_kind:
 assumes "openLine t False True l = Item d k w q"
 shows "RItem d k w \<in> kindsB"
proof -
 have h: "d \<le> 127 \<and> w \<le> 17 \<and> (\<forall>n. k=Some n \<longrightarrow> n < 10^9)"
   using open_item_bounds[OF assms] .
 have st: "k\<in>startsB" using h by (cases k) (auto simp: startsB_def)
 have m: "(d,k,w) \<in> {..127} \<times> startsB \<times> {..17}" using h st by simp
 show ?thesis unfolding kindsB_def
    by (rule Set.insertI2, rule image_eqI[OF _ m]) simp
qed

lemma decision_descend:
 assumes h: "decision t path fl e c = DescendB r s p b z"
 obtains ds x xs l where "c = Cursor s ds (x#xs)" "z = Cursor emptyB ds (x#xs)"
   "(case fl of None \<Rightarrow> view path (Line 0 x) | Some q \<Rightarrow> (q,True)) = (l,True)"
   "(r=RQuote \<and> openLine t False True l = Quoted p) \<or>
    (\<exists>d k w. r=RItem d k w \<and> openLine t False True l = Item d k w p)"
proof -
 obtain y ds src where c: "c=Cursor y ds src" by (cases c)
 obtain x xs where src: "src=x#xs" using h c by (cases src) (auto simp: decision_def)
 obtain l f where fs: "(case fl of None \<Rightarrow> view path (Line 0 x) | Some q \<Rightarrow> (q,True)) = (l,f)"
  by (rule prod.exhaust)
 have h': "y=s \<and> z=Cursor emptyB ds (x#xs) \<and> f \<and>
      ((r=RQuote \<and> openLine t False True l = Quoted p) \<or>
       (\<exists>d k w. r=RItem d k w \<and> openLine t False True l = Item d k w p))"
   using h by (cases "openLine t False True l")
    (auto simp: decision_def c src fs split: if_splits prod.splits)
 show ?thesis using c src fs h' by (intro that[of ds x xs l]) auto
qed

lemma decision_kind:
 assumes h: "decision t path fl e c = DescendB r s p b z"
 shows "r \<in> kindsB"
proof -
 have q: "RQuote\<in>kindsB" by (simp add: kindsB_def)
 show ?thesis by (rule decision_descend[OF h]) (auto intro: item_kind q)
qed

fun slot_code :: "block_slot \<Rightarrow> return_kind option" where
 "slot_code Spent = None"
| "slot_code (Saved r s) = Some r"

definition return_alphabet where "return_alphabet = insert None (Some ` kindsB)"

lemma finite_return_alphabet: "finite return_alphabet"
 by (simp add: return_alphabet_def finite_kindsB)

fun active_fuel :: "block_machine \<Rightarrow> nat" where
 "active_fuel (InvokeB n fl e c ks) = n"
| "active_fuel (YieldB n c ks) = n"

fun callsB :: "block_machine \<Rightarrow> block_slot list" where
 "callsB (InvokeB n fl e c ks) = ks"
| "callsB (YieldB n c ks) = ks"

definition controlB where
 "controlB u = replicate (active_fuel u) None @ map slot_code (callsB u)"

text \<open>Control is a two-part tape. The boundary between active unary fuel
and the slots is the head position. The active mode and two flags require
only finitely many states. The children stored in saved slots are charged
to the payload estimate below.\<close>

lemma block_step_control:
 assumes "block_step t u = Some v"
 shows "length (controlB v) = length (controlB u) \<and>
     set (controlB v) \<subseteq> set (controlB u) \<union> return_alphabet"
proof (cases u)
 case (InvokeB n fl e c ks)
 show ?thesis
 proof (cases n)
  case 0
  with InvokeB assms show ?thesis by (auto simp: controlB_def)
 next
  case (Suc m)
  show ?thesis
  proof (cases "decision t (stack_path ks) fl e c")
   case StopB
   with InvokeB Suc assms show ?thesis by (auto simp: controlB_def)
  next
   case (AdvanceB b z)
   have step: "v = InvokeB m None b z (Spent#ks)" using InvokeB assms Suc AdvanceB by simp
   show ?thesis by (simp add: step InvokeB Suc controlB_def set_replicate_conv_if
                  del: set_map split: if_splits; blast)
  next
   case (DescendB r s p b z)
   have step: "v = InvokeB m (Some p) b z (Saved r s#ks)" using InvokeB assms Suc DescendB by simp
   have rr: "Some r \<in> return_alphabet" unfolding return_alphabet_def
     by (rule Set.insertI2, rule imageI, rule decision_kind[OF DescendB])
   show ?thesis using rr
     by (simp add: step InvokeB Suc controlB_def set_replicate_conv_if
         del: set_map split: if_splits; blast)
  qed
 qed
next
 case (YieldB n c ks)
 show ?thesis
 proof (cases ks)
  case Nil
  with YieldB assms show ?thesis by simp
 next
  case (Cons slot slots)
  show ?thesis
  proof (cases slot)
   case Spent
   have step: "v = YieldB (Suc n) c slots" using YieldB assms Cons Spent by simp
   show ?thesis by (simp add: step YieldB Cons Spent controlB_def set_replicate_conv_if
                  del: set_map split: if_splits; blast)
  next
   case (Saved r s)
   have step: "v = InvokeB n None False (resumeB r s c) (Spent#slots)" using YieldB assms Cons Saved by simp
   have rr: "None \<in> return_alphabet" by (simp add: return_alphabet_def)
   show ?thesis using rr
     by (simp add: step YieldB Cons Saved controlB_def set_replicate_conv_if
         del: set_map split: if_splits; blast)
  qed
 qed
qed

theorem block_control_bound:
 assumes h: "block_run t (InvokeB n fl e c []) u"
 shows "active_fuel u + length (callsB u) = n \<and> set (controlB u) \<subseteq> return_alphabet"
proof -
 have gen: "block_run t v w \<Longrightarrow> length (controlB w) = length (controlB v) \<and>
             set (controlB w) \<subseteq> set (controlB v) \<union> return_alphabet" for v w
 proof (induction rule: block_run.induct)
  case idle
  show ?case by simp
 next
  case (take_step a b z)
  show ?case using block_step_control[OF take_step.hyps(1)] take_step.IH by auto
 qed
 have init: "set (controlB (InvokeB n fl e c [])) \<subseteq> return_alphabet"
   by (auto simp: controlB_def return_alphabet_def set_replicate_conv_if split: if_splits)
 have len: "active_fuel u + length (callsB u) = n" using gen[OF h] by (simp add: controlB_def)
 show ?thesis using gen[OF h] init len by blast
qed

section \<open>All intermediate payloads\<close>

fun cursor_cost :: "(siblings \<Rightarrow> nat) \<Rightarrow> (tape \<Rightarrow> nat) \<Rightarrow> cursorB \<Rightarrow> nat" where
 "cursor_cost Y D (Cursor s ds xs) = Y s + D ds"

fun saved_cost :: "(siblings \<Rightarrow> nat) \<Rightarrow> block_slot list \<Rightarrow> nat" where
 "saved_cost Y [] = 0"
| "saved_cost Y (Spent#ks) = saved_cost Y ks"
| "saved_cost Y (Saved r s#ks) = Y s + saved_cost Y ks"

fun currentB :: "block_machine \<Rightarrow> cursorB" where
 "currentB (InvokeB n fl e c ks) = c"
| "currentB (YieldB n c ks) = c"

definition payloadB where
 "payloadB Y D u = cursor_cost Y D (currentB u) + saved_cost Y (callsB u)"

fun sourceB :: "cursorB \<Rightarrow> linesCM" where "sourceB (Cursor s ds xs) = xs"

lemma block_continuation:
 assumes h: "block_run t (InvokeB n fl e c []) u"
 shows "block_run t u (YieldB n (sequenceB n t [] fl e c) [])"
proof -
 have gen: "block_run t a b \<Longrightarrow> block_run t a d \<Longrightarrow> block_step t d = None \<Longrightarrow> block_run t b d" for a b d
 proof (induction rule: block_run.induct)
  case idle
  then show ?case by simp
 next
  case (take_step a b z)
  from take_step.prems(1) show ?case
    by (cases rule: block_run.cases) (use take_step.hyps(1) take_step.prems(2) take_step.IH in auto)
 qed
 show ?thesis using gen[OF h sequence_simulation] by simp
qed

section \<open>Monotone tape growth and shrinking input\<close>

definition tail_of :: "'a list \<Rightarrow> 'a list \<Rightarrow> bool" where
 "tail_of ys xs \<longleftrightarrow> (\<exists>p. xs = p @ ys)"

lemma tail_reflB [simp]: "tail_of xs xs" by (auto simp: tail_of_def)
lemma tail_consB [simp]: "tail_of xs (x#xs)" by (auto simp: tail_of_def)
lemma tail_prependB: "tail_of ys xs \<Longrightarrow> tail_of ys (x#xs)"
 unfolding tail_of_def by (metis append_Cons)
lemma tail_appendB: "tail_of xs ys \<Longrightarrow> tail_of ys zs \<Longrightarrow> tail_of xs zs"
 unfolding tail_of_def by (metis append_assoc)
lemma tail_dropB [simp]: "tail_of (drop n xs) xs"
 unfolding tail_of_def by (rule exI[of _ "take n xs"]) simp
lemma tail_tlB [simp]: "tail_of (tl xs) xs" by (cases xs) simp_all

lemma definition_suffix:
 "definitions n t ds xs = (env,ys) \<Longrightarrow> tail_of ds env"
proof (induction n arbitrary: ds xs)
 case 0
 then show ?case by simp
next
 case (Suc n)
 show ?case
 proof (cases "referenceDef t xs")
  case None
  with Suc.prems show ?thesis by simp
 next
  case (Some w)
  obtain d zs where w: "w=(d,zs)" by (cases w)
  have h: "definitions n t (d#ds) zs = (env,ys)" using Suc.prems Some w by simp
  show ?thesis by (rule tail_appendB[OF tail_consB Suc.IH[OF h]])
 qed
qed

lemma collected_suffix:
 "collectDefs t ds acc = (env,ys) \<Longrightarrow> tail_of ds env"
 unfolding collectDefs_def by (rule definition_suffix)

lemma endParagraph_suffix:
 "endParagraph t ds acc src = (v,env,ys) \<Longrightarrow> tail_of ds env \<and> ys = src"
 by (auto simp: endParagraph_def split: prod.splits dest: collected_suffix)

lemma paragraph_suffix:
 "parseParagraph xs t path ds acc = (v,env,ys) \<Longrightarrow> tail_of ds env \<and> tail_of ys xs"
proof (induction xs arbitrary: ds acc)
 case Nil
 then show ?case by (auto dest: endParagraph_suffix)
next
 case (Cons x xs)
 obtain l p where h: "view path (Line 0 x) = (l,p)" by (rule prod.exhaust)
 let ?body = "dropWhile white (content l)"
 show ?case
 proof (cases "openLine t True p l")
  case Prose
  have "parseParagraph xs t path ds (?body#acc) = (v,env,ys)" using Cons.prems Prose h by simp
  from Cons.IH[OF this] show ?thesis by (auto intro: tail_prependB)
 next
  case (Underline k)
  obtain env' txt0 where c: "collectDefs t ds acc = (env',txt0)" by (rule prod.exhaust)
  have d: "tail_of ds env'" using collected_suffix[OF c] .
  show ?thesis
  proof (cases "txt0=[]")
   case True
   have "parseParagraph xs t path env' [?body] = (v,env,ys)"
     using Cons.prems h Underline c True by simp
   from Cons.IH[OF this] d show ?thesis by (auto intro: tail_prependB tail_appendB)
  next
   case False
   with Cons.prems h Underline c d show ?thesis by auto
  qed
 qed (use Cons.prems h in \<open>auto dest: endParagraph_suffix\<close>)
qed

lemma literalBody_suffix:
 "literalBody xs path kind firstLine acc = (as',ys) \<Longrightarrow> tail_of ys xs"
proof (induction xs arbitrary: firstLine acc)
 case Nil
 then show ?case by simp
next
 case (Cons x xs)
 from Cons show ?case by (auto simp: Let_def split: prod.splits action.splits intro: tail_prependB)
qed

lemma literalLeaf_suffix:
 "literalLeaf path kind l src = (b,ys) \<Longrightarrow> tail_of ys src"
 by (cases kind) (auto simp: literalLeaf_def Let_def split: prod.splits
       dest: literalBody_suffix intro: tail_appendB[OF _ tail_tlB])

lemma leaf_suffix:
 "leaf t path opn l ds src = (v,env,ys) \<Longrightarrow> tail_of ds env \<and> tail_of ys src"
 by (cases opn) (auto simp: leaf_def split: prod.splits
       dest: literalLeaf_suffix paragraph_suffix intro: tail_appendB[OF _ tail_tlB])

lemma tape_grows:
 assumes "\<And>v ds. D ds \<le> D (v#ds)" "tail_of ds env"
 shows "(D ds::nat) \<le> D env"
proof -
 obtain prefix where h: "env = prefix @ ds" using assms(2) unfolding tail_of_def by blast
 show ?thesis unfolding h
   by (induction prefix) (simp_all, meson assms(1) order_trans)
qed


lemma decision_advance:
 assumes h: "decision t path fl e c = AdvanceB b z"
 obtains s ds xs where "c=Cursor s ds xs" "tail_of (sourceB z) xs"
       "z=Cursor (blankB s) ds (sourceB z) \<or>
          (\<exists>v env. z=Cursor (addB s v) env (sourceB z) \<and> tail_of ds env)"
proof -
 obtain s ds src where c: "c=Cursor s ds src" by (cases c)
 obtain x xs where src: "src=x#xs" using h c by (cases src) (auto simp: decision_def)
 obtain l f where fs: "(case fl of None \<Rightarrow> view path (Line 0 x) | Some q \<Rightarrow> (q,True)) = (l,f)"
   by (rule prod.exhaust)
 obtain v env ys where leaf: "leaf t path (openLine t False True l) l ds src = (v,env,ys)"
   by (metis prod.exhaust)
 have tail: "tail_of ds env \<and> tail_of ys src" using leaf_suffix[OF leaf] .
 have z: "z = Cursor (blankB s) ds xs \<or> z = Cursor (addB s v) env ys"
   using h leaf by (cases "openLine t False True l")
      (auto simp: decision_def c src fs split: if_splits prod.splits)
 show ?thesis
  by (rule that[OF c]) (use tail z src in auto)
qed

lemma step_payload:
 fixes Y :: "siblings \<Rightarrow> nat" and D :: "tape \<Rightarrow> nat"
 assumes add: "\<And>s v. Y s \<le> Y (addB s v)"
 and blank: "\<And>s. Y s \<le> Y (blankB s)"
 and quote: "\<And>s child. Y s + Y child \<le> Y (addB s (Some (Quote (rev (flushB child)))))"
 and item: "\<And>s d k child. Y s + Y child \<le> Y (addItem s d k child)"
 and tape: "\<And>v ds. D ds \<le> D (v#ds)"
 and h: "block_step t u = Some v"
 shows "payloadB Y D u \<le> payloadB Y D v"
proof (cases u)
 case (InvokeB n fl e c ks)
 show ?thesis
 proof (cases n)
  case 0
  with InvokeB h show ?thesis by (auto simp: payloadB_def)
 next
  case (Suc m)
  show ?thesis
  proof (cases "decision t (stack_path ks) fl e c")
   case StopB
   with InvokeB h Suc show ?thesis by (auto simp: payloadB_def)
  next
   case (AdvanceB b z)
   have step: "v = InvokeB m None b z (Spent#ks)" using InvokeB h Suc AdvanceB by simp
   have a: "cursor_cost Y D c \<le> cursor_cost Y D z"
   proof (rule decision_advance[OF AdvanceB])
    fix s ds xs
    assume src: "c = Cursor s ds xs"
    assume "z=Cursor (blankB s) ds (sourceB z) \<or>
       (\<exists>v env. z=Cursor (addB s v) env (sourceB z) \<and> tail_of ds env)"
    then show ?thesis
    proof
     assume "z=Cursor (blankB s) ds (sourceB z)"
     then show ?thesis using src blank[of s] by (cases z) simp
    next
     assume "\<exists>v env. z=Cursor (addB s v) env (sourceB z) \<and> tail_of ds env"
     then obtain w env where wf: "z=Cursor (addB s w) env (sourceB z)" "tail_of ds env" by blast
     have grow: "D ds \<le> D env" by (rule tape_grows[where D=D, OF tape wf(2)])
     have "Y s + D ds \<le> Y (addB s w) + D env"
       using add[of s w] grow by arith
     then show ?thesis using src wf(1) by (cases z) simp
    qed
   qed
   show ?thesis using a by (simp add: InvokeB step payloadB_def)
  next
   case (DescendB r s p b z)
   have step: "v = InvokeB m (Some p) b z (Saved r s#ks)" using InvokeB h Suc DescendB by simp
   show ?thesis by (rule decision_descend[OF DescendB])
       (simp add: payloadB_def InvokeB step; arith)
  qed
 qed
next
 case (YieldB n c ks)
 show ?thesis
 proof (cases ks)
  case Nil
  with YieldB h show ?thesis by simp
 next
  case (Cons k rest)
  show ?thesis
  proof (cases k)
   case Spent
   with YieldB h Cons show ?thesis by (auto simp: payloadB_def)
  next
   case (Saved r s)
   have step: "v = InvokeB n None False (resumeB r s c) (Spent#rest)" using YieldB h Cons Saved by simp
   obtain child ds xs where c: "c=Cursor child ds xs" by (cases c)
   show ?thesis
   proof (cases r)
    case RQuote
    show ?thesis using quote[of s child]
      by (simp add: payloadB_def YieldB Cons Saved step c RQuote; arith)
   next
    case (RItem d start w)
    show ?thesis using item[of s child d start]
      by (simp add: payloadB_def YieldB Cons Saved step c RItem; arith)
   qed
  qed
 qed
qed


theorem reachable_payload_bound:
 fixes Y :: "siblings \<Rightarrow> nat" and D :: "tape \<Rightarrow> nat"
 assumes add: "\<And>s v. Y s \<le> Y (addB s v)"
 and blank: "\<And>s. Y s \<le> Y (blankB s)"
 and quote: "\<And>s child. Y s + Y child \<le> Y (addB s (Some (Quote (rev (flushB child)))))"
 and item: "\<And>s d k child. Y s + Y child \<le> Y (addItem s d k child)"
 and tape: "\<And>v ds. D ds \<le> D (v#ds)"
 and h: "block_run t (InvokeB n fl e c []) u"
 shows "payloadB Y D u \<le> cursor_cost Y D (sequenceB n t [] fl e c)"
proof -
 have gen: "block_run t a b \<Longrightarrow> payloadB Y D a \<le> payloadB Y D b" for a b
 proof (induction rule: block_run.induct)
  case idle
  show ?case by simp
 next
  case (take_step a b z)
  have h1: "payloadB Y D a \<le> payloadB Y D b"
    by (rule step_payload[where Y=Y and D=D, OF add blank quote item tape take_step.hyps(1)])
  show ?case by (rule order_trans[OF h1 take_step.IH])
 qed
 show ?thesis using gen[OF block_continuation[OF h]] by (simp add: payloadB_def)
qed


lemma step_suffix:
 assumes h: "block_step t u = Some v"
 shows "tail_of (sourceB (currentB v)) (sourceB (currentB u))"
proof (cases u)
 case (InvokeB n fl e c ks)
 show ?thesis
 proof (cases n)
  case 0
  with h InvokeB show ?thesis by auto
 next
  case (Suc m)
  show ?thesis
  proof (cases "decision t (stack_path ks) fl e c")
   case StopB
   with h InvokeB Suc show ?thesis by auto
  next
   case (AdvanceB b z)
   have step: "v = InvokeB m None b z (Spent#ks)" using InvokeB h Suc AdvanceB by simp
   show ?thesis by (rule decision_advance[OF AdvanceB]) (simp add: InvokeB step)
  next
   case (DescendB r s p b z)
   have step: "v = InvokeB m (Some p) b z (Saved r s#ks)" using InvokeB h Suc DescendB by simp
   show ?thesis by (rule decision_descend[OF DescendB]) (simp add: InvokeB step)
  qed
 qed
next
 case (YieldB n c ks)
 have r: "sourceB (resumeB k s c) = sourceB c" for k s by (cases k; cases c) simp_all
 show ?thesis
 proof (cases ks)
  case Nil
  with h YieldB show ?thesis by simp
 next
  case (Cons k rest)
  with h YieldB show ?thesis by (cases k) (auto simp: r)
 qed
qed

theorem reachable_suffix:
 assumes h: "block_run t (InvokeB n fl e c []) u"
 shows "\<exists>prefix. sourceB c = prefix @ sourceB (currentB u)"
proof -
 have gen: "block_run t a b \<Longrightarrow> tail_of (sourceB (currentB b)) (sourceB (currentB a))" for a b
 proof (induction rule: block_run.induct)
  case idle
  show ?case by simp
 next
  case (take_step a b z)
  show ?case by (rule tail_appendB[OF take_step.IH step_suffix[OF take_step.hyps(1)]])
 qed
 show ?thesis using gen[OF h] by (simp add: tail_of_def)
qed

fun firstB :: "block_machine \<Rightarrow> line option" where
 "firstB (InvokeB n fl e c ks) = fl"
| "firstB (YieldB n c ks) = None"

definition first_ok where
 "first_ok u \<longleftrightarrow> (\<forall>l. firstB u = Some l \<longrightarrow>
   (\<exists>x xs. sourceB (currentB u) = x#xs \<and> column l + colmass (content l) \<le> colmass x))"

lemma step_first:
 assumes h: "block_step t u = Some v" and ok: "first_ok u"
 shows "first_ok v"
proof (cases u)
 case (InvokeB n fl e c ks)
 show ?thesis
 proof (cases n)
  case 0
  with h InvokeB show ?thesis by (auto simp: first_ok_def)
 next
  case (Suc m)
  show ?thesis
  proof (cases "decision t (stack_path ks) fl e c")
   case StopB
   with h InvokeB Suc show ?thesis by (auto simp: first_ok_def)
  next
   case (AdvanceB b z)
   with h InvokeB Suc show ?thesis by (auto simp: first_ok_def)
  next
   case (DescendB r s p b z)
   have step: "v = InvokeB m (Some p) b z (Saved r s#ks)" using InvokeB h Suc DescendB by simp
   show ?thesis
   proof (rule decision_descend[OF DescendB])
    fix ds x xs l
    assume src: "c = Cursor s ds (x#xs)" "z = Cursor emptyB ds (x#xs)"
    assume fs: "(case fl of None \<Rightarrow> view (stack_path ks) (Line 0 x) | Some q \<Rightarrow> (q,True)) = (l,True)"
    assume kind: "(r=RQuote \<and> openLine t False True l = Quoted p) \<or>
       (\<exists>d k w. r=RItem d k w \<and> openLine t False True l = Item d k w p)"
    have estimate: "column p + colmass (content p) \<le> column l + colmass (content l)"
      using kind by (auto intro: quoted_columns item_columns)
    have parent: "column l + colmass (content l) \<le> colmass x"
      using ok fs by (cases fl) (auto simp: first_ok_def InvokeB src intro: view_columns)
    show ?thesis using order_trans[OF estimate parent] by (simp add: first_ok_def step src)
   qed
  qed
 qed
next
 case (YieldB n c ks)
 show ?thesis
 proof (cases ks)
  case Nil
  with h YieldB show ?thesis by simp
 next
  case (Cons k rest)
  with h YieldB show ?thesis by (cases k) (auto simp: first_ok_def)
 qed
qed

theorem reachable_firstLine:
 assumes h: "block_run t (InvokeB n None e c []) u" and fl: "firstB u = Some l"
 shows "\<exists>x xs. sourceB (currentB u) = x#xs \<and> column l + colmass (content l) \<le> colmass x"
proof -
 have gen: "block_run t a b \<Longrightarrow> first_ok a \<Longrightarrow> first_ok b" for a b
   by (induction rule: block_run.induct) (auto intro: step_first)
 have init: "first_ok (InvokeB n None e c [])" by (simp add: first_ok_def)
 show ?thesis using gen[OF h init] fl unfolding first_ok_def by blast
qed

end
