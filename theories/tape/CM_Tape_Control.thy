theory CM_Tape_Control
  imports CM_Tape_Script CM_Tape_Sweeps CM_Tape_Bounds CM_Tape_Normalize
begin

section \<open>Finite control graphs for structured scripts\<close>

text \<open>Each loop reinstalls its own address as continuation, not a copy
  per iteration. Inspection takes a finite union over visible columns.\<close>

primrec graph :: "('i,'a) script \<Rightarrow> ('i,'a) pc \<Rightarrow> ('i,'a) pc set" where
  "graph Skip r = {Skip # r}"
| "graph (Put i x) r = {Put i x # r}"
| "graph (Toss i) r = {Toss i # r}"
| "graph (Send c) r = {Send c # r}"
| "graph (a ;; b) r = insert ((a ;; b) # r) (graph a (b # r) \<union> graph b r)"
| "graph (Inspect f) r = insert (Inspect f # r) (\<Union>v. graph (f v) r)"
| "graph (Loop g a) r = insert (Loop g a # r) (graph a (Loop g a # r))"

lemma graph_finite:
  fixes a :: "('i::finite,'a::finite) script"
  shows "finite (graph a r)"
  by (induction a arbitrary: r) simp_all

lemma graph_entry: "a # r \<in> graph a r"
  by (cases a) simp_all

fun next_pc :: "('q,'i,'a) action \<Rightarrow> 'q set" where
  "next_pc Finish = {}"
| "next_pc (Jump q) = {q}"
| "next_pc (Push q i x) = {q}"
| "next_pc (Pop q i) = {q}"
| "next_pc (Emit q c) = {q}"

lemma graph_next:
  "q \<in> graph a r \<Longrightarrow> next_pc (dispatch q v) \<subseteq> insert r (graph a r)"
proof (induction a arbitrary: q r)
  case (Seq a b)
  from Seq.prems Seq.IH(1)[of q "b # r"] Seq.IH(2)[of q r]
  show ?case by (auto intro: graph_entry)
next
  case (Inspect f)
  have entry: "f v # r \<in> (\<Union>w. graph (f w) r)" by (rule UN_I[where a=v]) (simp_all add: graph_entry)
  show ?case
  proof (cases "q = Inspect f # r")
    case True then show ?thesis using entry by simp
  next
    case False
    with Inspect.prems obtain w where h: "q \<in> graph (f w) r" by auto
    have "next_pc (dispatch q v) \<subseteq> insert r (graph (f w) r)"
      by (rule Inspect.IH[OF _ h]) simp
    then show ?thesis by (simp only: graph.simps) blast
  qed
next
  case (Loop g a)
  then show ?case by (auto intro: graph_entry split: if_splits)
qed simp_all

definition addresses :: "('i,'a) script \<Rightarrow> ('i,'a) pc set" where
  "addresses a = insert [] (graph a [])"

lemma addresses_finite:
  fixes a :: "('i::finite,'a::finite) script"
  shows "finite (addresses a)"
  by (simp add: addresses_def graph_finite)

lemma dispatch_closed:
  "q \<in> addresses a \<Longrightarrow> next_pc (dispatch q v) \<subseteq> addresses a"
  unfolding addresses_def using graph_next[of q a "[]" v] by auto
subsection \<open>The finite states of the compiled sweep\<close>

definition lift_states :: "'q set \<Rightarrow> ('q,'i,'a) sweep_state set" where
  "lift_states Q = insert Accept
     (Start ` Q \<union> Ready ` Q \<union> Reset ` Q \<union> (\<Union>q\<in>Q. range (Seeking q)) \<union>
      (\<Union>q\<in>Q. \<Union>i. range (Pushing q i)) \<union> (\<Union>q\<in>Q. \<Union>i. range (Pulling q i)))"

lemma lift_finite:
  "finite Q \<Longrightarrow> finite (lift_states Q :: ('q,'i::finite,'a::finite) sweep_state set)"
  by (simp add: lift_states_def)

lemma lift_states_simps [simp]:
  "Start q \<in> lift_states Q \<longleftrightarrow> q \<in> Q"
  "Ready q \<in> lift_states Q \<longleftrightarrow> q \<in> Q"
  "Pushing q i x \<in> lift_states Q \<longleftrightarrow> q \<in> Q"
  "Seeking q i \<in> lift_states Q \<longleftrightarrow> q \<in> Q"
  "Pulling q i x \<in> lift_states Q \<longleftrightarrow> q \<in> Q"
  "Reset q \<in> lift_states Q \<longleftrightarrow> q \<in> Q"
  "Accept \<in> lift_states Q"
  by (auto simp: lift_states_def image_iff)

lemma lift_closed:
  assumes closed: "\<And>q v. q \<in> Q \<Longrightarrow> next_pc (p q v) \<subseteq> Q"
    and h: "q \<in> lift_states Q" "sweep p q a = Some (Write r b m z)"
  shows "r \<in> lift_states Q"
proof (cases q)
  case (Ready k)
  have ck: "next_pc (p k v) \<subseteq> Q" for v using h(1) Ready by (intro closed) simp
  show ?thesis
  proof (cases a)
    case (Column v)
    from h(2) ck[of v] show ?thesis unfolding Ready Column
      by (cases "p k v") (auto split: option.splits)
  qed (use Ready h in auto)
next
  case (Pushing k i x)
  with h show ?thesis by (cases a; cases x) auto
qed (use h in \<open>cases a; auto\<close>)+

theorem compiled_finite_control:
  fixes p :: "('q,'i::finite,'a::finite) program"
  assumes "finite Q" "\<And>q v. q \<in> Q \<Longrightarrow> next_pc (p q v) \<subseteq> Q"
  shows "finite_control (lift_states Q) UNIV UNIV (sweep p)"
  unfolding finite_control_def using lift_finite[OF assms(1)] lift_closed[OF assms(2)]
  by (auto split: option.splits)

subsection \<open>Joining the raw input scanner to a script\<close>

type_synonym ('i,'a) location = "norm_state + ('i,'a) pc"

definition locations :: "('i,'a) script \<Rightarrow> ('i,'a) location set" where
  "locations a = range Inl \<union> Inr ` addresses a"

lemma locations_finite:
  fixes a :: "('i::finite,'a::finite) script"
  shows "finite (locations a)"
  by (simp add: locations_def addresses_finite)

lemma next_map_action:
  "next_pc (map_action g x) = g ` next_pc x" by (cases x) auto

lemma normalized_closed:
  assumes "q \<in> locations a"
  shows "next_pc (norm_pass src dst raw dec tok [a] dispatch q v) \<subseteq> locations a"
proof (cases q)
  case (Inr r)
  with assms have "r \<in> addresses a" by (auto simp: locations_def)
  then have sub: "next_pc (dispatch r v) \<subseteq> addresses a" by (rule dispatch_closed)
  then show ?thesis by (auto simp: Inr norm_pass_def next_map_action locations_def)
next
  case (Inl q0)
  have entry: "[a] \<in> addresses a" by (simp add: addresses_def graph_entry)
  show ?thesis by (cases q0) (auto simp: Inl norm_pass_def locations_def entry split: option.splits)
qed

end
