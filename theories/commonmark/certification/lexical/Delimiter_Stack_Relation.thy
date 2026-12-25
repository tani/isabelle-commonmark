theory Delimiter_Stack_Relation
  imports CommonMark_Grammar.Delimiter_Stack Inline_Ink
begin

section \<open>Piece sequences and live delimiter stacks\<close>

inductive pieces_on :: "references \<Rightarrow> piece list \<Rightarrow> piece_cell list \<Rightarrow> bool" for rs where
  nil: "pieces_on rs [] []"
| node: "paints rs w [i] \<Longrightarrow> pieces_on rs ps xs \<Longrightarrow> pieces_on rs (Node i#ps) (finished w @ xs)"
| run: "pieces_on rs ps xs \<Longrightarrow> pieces_on rs (Delims d n co cc#ps) (run_cells d n co cc @ xs)"

inductive stack_on :: "references \<Rightarrow> ec_entry list \<Rightarrow> piece_cell list \<Rightarrow> bool" for rs where
  nil: "stack_on rs [] []"
| node: "paints rs w [i] \<Longrightarrow> stack_on rs stk s \<Longrightarrow> stack_on rs (EcDone i#stk) (rev (finished w) @ s)"
| run: "0 < m \<Longrightarrow> stack_on rs stk s \<Longrightarrow> stack_on rs (EcOpen d orig m cc#stk) (open_cells d orig m cc @ s)"

lemma pieces_append: "pieces_on rs ps xs \<Longrightarrow> pieces_on rs qs ys \<Longrightarrow> pieces_on rs (ps@qs) (xs@ys)"
  by (induction rule: pieces_on.induct; simp add: pieces_on.node pieces_on.run)

lemma pieces_head: "pieces_on rs ps xs \<Longrightarrow> xs = [] \<or> hd xs \<noteq> RunUnit"
  proof (induction rule: pieces_on.induct)
  case (node w i ps xs) then show ?case by (cases w; simp)
qed (simp_all add: run_cells_def)

lemma cells_done [simp]: "settled (finished w) = finished w"
  by (induction w; simp_all)

lemma cells_rev [simp]: "settled (rev (finished w)) = rev (finished w)"
  by (induction w; simp_all)

lemma cells_open [simp]: "settled (open_cells d orig m cc) = rev (finished (replicate m (literal d)))"
  unfolding open_cells_def by (induction m; simp_all add: replicate_append_same)

lemma stack_collect:
  assumes "stack_on rs stk s"
  shows "\<exists>w. settled s = rev (finished w) \<and> paints rs w (ec_collect stk [])"
proof -
  have h: "paints rs v acc \<Longrightarrow> \<exists>w. settled s = rev (finished w) \<and> paints rs (w@v) (ec_collect stk acc)" for v acc
    using assms
  proof (induction arbitrary: v acc rule: stack_on.induct)
    case nil then show ?case by (intro exI[of _ "[]"]) simp
  next
    case (node w i stk s)
    have p: "paints rs (w@v) (i#acc)" using paints_append[OF node.hyps(1) node.prems] by simp
    obtain u where a: "settled s = rev (finished u)" "paints rs (u@w@v) (ec_collect stk (i#acc))"
      using node.IH[OF p] by blast
    show ?case using a by (intro exI[of _ "u@w"]) (simp add: ec_inline_def)
  next
    case (run m stk s d orig cc)
    let ?w = "replicate m (literal d)"
    have p: "paints rs (?w@v) (Text (replicate m d)#acc)" using paints_append[OF paints_replicate run.prems] by simp
    obtain u where a: "settled s = rev (finished u)" "paints rs (u@?w@v) (ec_collect stk (Text (replicate m d)#acc))"
      using run.IH[OF p] by blast
    show ?case using a by (intro exI[of _ "u@?w"]) (simp add: ec_inline_def)
  qed
  show ?thesis using h[OF paints_nil] by simp
qed

lemma admissible_iff:
  assumes "0 < m"
  shows "admissible d (residue_of orig) co (OpenUnit c (residue_of lo) cc) = ec_fits d orig co c lo m cc"
proof -
  have r: "(residue_of lo = R0) = (lo mod 3 = 0)" using residue_nat_of[of lo] by (cases "residue_of lo"; simp)
  have e: "(lo mod 3 + orig mod 3) mod 3 = (lo + orig) mod 3" by (simp only: mod_add_left_eq mod_add_right_eq)
  show ?thesis by (simp only: ec_fits_def admissible.simps residue_nat_of r e; use assms in auto)
qed

abbreviation skipped where "skipped d orig co \<equiv> list_all (\<lambda>a. \<not> admissible d (residue_of orig) co a)"

fun seek_view :: "references \<Rightarrow> scalar \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> piece_cell list \<Rightarrow> ink list \<Rightarrow> ec_hit option \<Rightarrow> bool" where
  "seek_view rs d orig co s v None = skipped d orig co s"
| "seek_view rs d orig co s v (Some (EcHit inner lo m cc stk)) =
    (\<exists>pre z w. s = pre @ open_cells d lo m cc @ z \<and> skipped d orig co pre \<and> 0 < m \<and>
        ec_fits d orig co d lo m cc \<and> settled pre = rev (finished w) \<and> paints rs (w@v) inner \<and> stack_on rs stk z)"

lemma seek_extend:
  assumes p: "skipped d orig co pre" and e: "settled pre = rev (finished w)"
    and h: "seek_view rs d orig co s (w@v) hit"
  shows "seek_view rs d orig co (pre@s) v hit"
proof (cases hit)
  case None then show ?thesis using p h by simp
next
  case (Some a)
  obtain inner lo m cc stk where hit: "hit = Some (EcHit inner lo m cc stk)" using Some by (cases a) simp
  obtain prefix z u where k: "s = prefix @ open_cells d lo m cc @ z" "skipped d orig co prefix" "0 < m"
    "ec_fits d orig co d lo m cc" "settled prefix = rev (finished u)" "paints rs (u@w@v) inner" "stack_on rs stk z"
    using h by (simp only: hit seek_view.simps; blast)
  show ?thesis unfolding hit seek_view.simps
    by (intro exI[of _ "pre@prefix"] exI[of _ z] exI[of _ "u@w"]) (simp add: p e k rev_map)
qed
lemma skip_done: "skipped d orig co (rev (finished w))"
  by (simp add: list_all_iff)

lemma skip_open:
  "0 < m \<Longrightarrow> \<not> ec_fits d orig co c lo m cc \<Longrightarrow> skipped d orig co (open_cells c lo m cc)"
proof -
  assume p: "0 < m" and e: "\<not> ec_fits d orig co c lo m cc"
  have a: "\<not> admissible d (residue_of orig) co (OpenUnit c (residue_of lo) cc)"
    by (simp only: admissible_iff[OF p] e not_False_eq_True)
  show ?thesis by (simp add: open_cells_def list_all_iff set_replicate_conv_if p a del: admissible.simps(1))
qed

lemma stack_seek:
  "stack_on rs stk s \<Longrightarrow> paints rs v acc \<Longrightarrow> seek_view rs d orig co s v (ec_seek d orig co stk acc)"
proof (induction arbitrary: acc v rule: stack_on.induct)
  case nil then show ?case by simp
next
  case (node w i stk s)
  have p: "paints rs (w@v) (i#acc)" using paints_append[OF node.hyps(1) node.prems] by simp
  show ?case unfolding ec_seek.simps by (rule seek_extend[OF skip_done cells_rev node.IH[OF p]])
next
  case (run m stk s c lo cc)
  show ?case
  proof (cases "ec_fits d orig co c lo m cc")
    case False
    let ?w = "replicate m (literal c)"
    have p: "paints rs (?w@v) (Text (replicate m c)#acc)" using paints_append[OF paints_replicate run.prems] by simp
    show ?thesis by (simp only: ec_seek.simps False if_False,
      rule seek_extend[OF skip_open[OF run.hyps(1) False] cells_open run.IH[OF p]])
  next
    case True
    have eq: "c=d" using True by (simp add: ec_fits_def)
    show ?thesis by (simp only: ec_seek.simps True if_True seek_view.simps,
       intro exI[of _ "[]"] exI[of _ s] exI[of _ "[]"])
       (use True run.prems run.hyps in \<open>simp add: eq\<close>)
  qed
qed

end
