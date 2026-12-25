theory Grammar_To_Tape imports Stack_To_Tape RTG_Stacks.Dispatch_Correct begin

lemma boot:
  assumes fit: "length xs \<le> B"
  shows "stores B (raw i xs) (side (raw (i,True) (map Some xs)) i True None)"
    "(\<lambda>_. None)(i:=getcell None (raw (i,True) (map Some xs) (i,True))) = peek (raw i xs)"
  using fit by (cases xs; auto simp: stores_def raw_def side_def view_def getcell_def peek_def fun_eq_iff)+

theorem stack_to_tape:
  assumes f: "length xs \<le> B" and t: "budget B m p q (raw i xs) ys"
  shows "tape_run (Suc B) (Suc (2*m)) None (on_tape p) (StartT i q) (\<lambda>_. None) (raw (i,True) (map Some xs)) ys"
  apply (rule tape_run.mt[where r="ReadyT q" and a=None and i=i and d=True])
    apply simp
   apply (rule has_room[OF boot(1)[OF f]])
  apply (simp only: boot(2)[OF f])
  using simulate[OF t boot(1)[OF f], where j=0] by simp

theorem grammar_to_tape:
  fixes G :: "('v,'i::finite,'a::finite,'inp,'out::finite) grammar"
  assumes cert: "certified G" and out: "generates G xs ys"
  defines "M \<equiv> compile_grammar G"
  shows "tape_run (Suc (capacity M xs))
    (Suc (2*(grammar_work G * (2 * multiplier G * (length xs + 1)) ^ grammar_nesting G)))
    None (on_tape dispatch) (StartT (input_track M) [body M]) (\<lambda>_. None)
    (raw (input_track M, True) (map (Some o inject_raw M) xs)) ys"
proof -
  have e: "raw_store M xs = raw (input_track M) (map (inject_raw M) xs)"
    by (auto simp: raw_store_def raw_def fun_eq_iff)
  note st = direct_dispatch(4,5)[OF cert out, folded M_def, unfolded e]
  have fit: "length (map (inject_raw M) xs) \<le> capacity M xs"
    using st(1)[unfolded fits_def, rule_format, of "input_track M"] by (simp add: raw_def)
  show ?thesis using stack_to_tape[OF fit st(2)] by (simp only: map_map)
qed

theorem tape_unique:
 assumes x: "tape_run B t z p q h s xs" and y: "tape_run B u z p q h s ys"
 shows "xs=ys"
  by (rule budget_unique[where m="2*t+2*u"], rule budget_ge[OF tape_to_stack[OF x]], simp, rule budget_ge[OF tape_to_stack[OF y]], simp)

fun destinations where
 "destinations HaltT = {}"
| "destinations (GoT r) = {r}"
| "destinations (WriteT r i a) = {r}"
| "destinations (MoveT r i d a) = {r}"
| "destinations (OutT r c) = {r}"

definition controls :: "'q set \<Rightarrow> ('q,'i,'a) stage set" where
 "controls A = ReadyT ` A \<union> (\<lambda>(i,q). StartT i q) ` (UNIV \<times> A)
   \<union> (\<lambda>(q,i,a). SetT q i a) ` (A \<times> UNIV \<times> UNIV)"

lemma finite_controls: "finite A \<Longrightarrow> finite (controls A :: ('q,'i::finite,'a::finite) stage set)"
 by (simp add: controls_def)

lemma closed_controls:
 assumes cl: "\<And>q h. q \<in> A \<Longrightarrow> next_pc (p q h) \<subseteq> A" and q: "x \<in> controls A"
 shows "destinations (on_tape p x h) \<subseteq> controls A"
proof (cases x)
  case (ReadyT r)
  have r: "r\<in>A" using q by (auto simp: ReadyT controls_def)
  have se: "SetT a b c \<in> controls A" if "a \<in> A" for a b c
    unfolding controls_def by (rule UnI2, rule image_eqI[where x="(a,b,c)"]) (simp_all add: that)
  have re: "ReadyT a \<in> controls A" if "a \<in> A" for a unfolding controls_def using that by auto
  show ?thesis using cl[OF r, of h] by (cases "p r h"; auto simp: ReadyT intro: re se)
qed (use q in \<open>auto simp: controls_def\<close>)
ML \<open>
  val endpoints = @{thms tape_to_stack tape_to_grammar grammar_to_tape tape_unique finite_controls closed_controls}
  val _ = if null (Thm_Deps.all_oracles endpoints) andalso forall (null o Thm.hyps_of) endpoints
          then () else error "Unexpected proof dependency"
\<close>
end
