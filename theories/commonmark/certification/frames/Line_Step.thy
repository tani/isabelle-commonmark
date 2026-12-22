theory Line_Step
  imports Continuation Validity Block_Range Cuts.Block_Budget
begin

section \<open>The effect of one line as selected by the grammar\<close>

text \<open>The line phase of the grammar either continues an open literal leaf (indented code, HTML
  block, fenced code), when all containers matched and the leaf has a continuation view, or it
  hands the rest of the line to the general block-start rules. A step relates a configuration
  and a line to a result configuration only through these two local summaries: the effect of
  the general rules and the effect of the continuation decision. It is a relation, not a
  function; every state-dependent fact below holds for every result of a step.\<close>

inductive bc_step :: "bc_cfg \<Rightarrow> source \<Rightarrow> bc_cfg \<Rightarrow> bool" where
  bc_step_general:
    "bc_matchl (rev fs) lf (0,line) = (j,(col,xs)) \<Longrightarrow> j \<noteq> length fs \<or> continue_view lf = None \<Longrightarrow>
     bc_step (BCfg fs lf rf) line (bc_general (BCfg fs lf rf) j (col,xs))"
| bc_step_continue:
    "bc_matchl (rev fs) lf (0,line) = (length fs,(col,xs)) \<Longrightarrow> continue_view lf \<noteq> None \<Longrightarrow>
     bc_step (BCfg fs lf rf) line
       (continue_effect (BCfg fs lf rf) (length fs) (col,xs)
         (continued_decision lf (col,xs)) (continued_payload lf (col,xs)))"

text \<open>A ghost sequence of steps over the lines of a document. It only names the intermediate
  configurations; the grammar derivation is what produces them.\<close>

inductive bc_run :: "bc_cfg \<Rightarrow> source list \<Rightarrow> bc_cfg \<Rightarrow> bool" where
  bc_run_nil [intro]: "bc_run c [] c"
| bc_run_line [intro]: "bc_step c l c' \<Longrightarrow> bc_run c' ls d \<Longrightarrow> bc_run c (l # ls) d"

subsection \<open>Invariant of reachable configurations\<close>

definition line_inv :: "bc_cfg \<Rightarrow> bool" where
  "line_inv c \<longleftrightarrow> bc_wf (bfs c) \<and> cfg_ok c \<and> cfg_sound c"

lemma line_invD:
  "line_inv c \<Longrightarrow> bc_wf (bfs c)" "line_inv c \<Longrightarrow> cfg_ok c" "line_inv c \<Longrightarrow> cfg_sound c"
  by (simp_all add: line_inv_def)

lemma line_inv_init [simp]: "line_inv bc_init"
  by (simp add: line_inv_def bc_init_def)

lemma line_inv_cfg [simp]:
  "line_inv (BCfg fs lf rf) \<longleftrightarrow> bc_wf fs \<and> cfg_ok (BCfg fs lf rf) \<and> list_all frame_sound fs"
  by (simp add: line_inv_def)

lemma line_inv_flag [simp]: "line_inv (bc_flag b c) = line_inv c"
  by (simp add: line_inv_def)

lemma line_inv_close_leaf: "line_inv c \<Longrightarrow> line_inv (bc_close_leaf c)"
  by (simp add: line_inv_def bc_close_leaf_wf cfg_ok_close_leaf cfg_sound_close_leaf)

lemma line_inv_general:
  assumes "line_inv (BCfg fs lf rf)" "1 \<le> k" "k \<le> length fs"
  shows "line_inv (bc_general (BCfg fs lf rf) k l)"
proof -
  have "bc_wf fs" "cfg_ok (BCfg fs lf rf)" "cfg_sound (BCfg fs lf rf)" using assms(1) by (simp_all add: line_inv_def)
  then show ?thesis
    by (simp add: line_inv_def bc_general_wf[OF _ assms(2,3)] cfg_ok_general cfg_sound_general)
qed

lemma continue_effect_inv:
  assumes "line_inv (BCfg fs lf rf)"
  shows "line_inv (continue_effect (BCfg fs lf rf) (length fs) l d p)"
proof -
  have wf: "bc_wf fs" and ok: "cfg_ok (BCfg fs lf rf)" and sound: "list_all frame_sound fs"
    using assms by simp_all
  have one: "1 \<le> length fs" using bc_wf_nonempty[OF wf] by (cases fs) auto
  have leaf: "\<And>lf'. leaf_ok lf' \<Longrightarrow> line_inv (BCfg fs lf' rf)" using wf ok sound by simp
  show ?thesis
  proof (cases d)
    case General
    then show ?thesis using line_inv_general[OF assms one order_refl] by (simp add: continue_effect_def)
  next
    case FenceEnd
    then show ?thesis using line_inv_close_leaf[OF assms] by (simp add: continue_effect_def)
  next
    case (Extend b)
    show ?thesis using assms ok
      by (cases lf) (auto simp: continue_effect_def Extend intro!: leaf)
  next
    case ExtendAndClose
    show ?thesis using assms ok
      by (cases lf) (auto simp: continue_effect_def ExtendAndClose
          intro!: line_inv_close_leaf leaf)
  qed
qed

lemma bc_stepE:
  assumes "bc_step c line c'"
  obtains (general) fs lf j col xs rf where "c = BCfg fs lf rf"
    "bc_matchl (rev fs) lf (0,line) = (j,(col,xs))" "j \<noteq> length fs \<or> continue_view lf = None"
    "c' = bc_general c j (col,xs)"
  | (continue) fs lf col xs rf where "c = BCfg fs lf rf"
    "bc_matchl (rev fs) lf (0,line) = (length fs,(col,xs))" "continue_view lf \<noteq> None"
    "c' = continue_effect c (length fs) (col,xs) (continued_decision lf (col,xs)) (continued_payload lf (col,xs))"
  using assms by (cases rule: bc_step.cases) auto

lemma bc_step_inv:
  assumes "bc_step c line c'" "line_inv c"
  shows "line_inv c'"
  using assms(1)
proof (cases rule: bc_stepE)
  case (general fs lf j col xs rf)
  have bounds: "1 \<le> j \<and> j \<le> length fs"
    by (rule bc_match_bounds[OF _ general(2)]) (use assms(2) general(1) in \<open>simp add: line_inv_def\<close>)
  show ?thesis using line_inv_general[of fs lf rf j "(col,xs)"] assms(2) general bounds by simp
next
  case (continue fs lf col xs rf)
  then show ?thesis using continue_effect_inv assms(2) by simp
qed

end
