theory Resolve_Agreement
  imports CommonMark_Tape.Tape_Resolve EStack_Agreement
begin

section \<open>Replay of delimiter resolution\<close>

fun e_live :: "ec_cursor \<Rightarrow> bool" where
  "e_live EcIdle = True" | "e_live (EcPending d orig m co) = (0<m)"

fun e_config :: "ec_cursor \<Rightarrow> piece_cell list \<Rightarrow> piece_cell list \<Rightarrow> e_store" where
  "e_config EcIdle xs s = e_idle xs s"
| "e_config (EcPending d orig m co) xs s = e_pending xs s d (residue_of orig) m co"

definition delivers :: "references \<Rightarrow> nat \<Rightarrow> e_store \<Rightarrow> inline list \<Rightarrow> bool" where
  "delivers rs n u ids \<longleftrightarrow> (\<exists>w. paints rs w ids \<and> runs n e_resolve u [] (e_idle (finished w) []))"

definition replay :: "references \<Rightarrow> nat \<Rightarrow> ec_entry list \<Rightarrow> ec_cursor \<Rightarrow> piece list \<Rightarrow> bool" where
  "replay rs n stk cur ps \<longleftrightarrow> (\<forall>s xs. stack_on rs stk s \<longrightarrow> pieces_on rs ps xs \<longrightarrow> e_live cur \<longrightarrow>
      length xs + length s + ec_size cur \<le> n \<longrightarrow> delivers rs n (e_config cur xs s) (ec_loop stk cur ps))"

lemma replayD:
  "replay rs n stk cur ps \<Longrightarrow> stack_on rs stk s \<Longrightarrow> pieces_on rs ps xs \<Longrightarrow> e_live cur \<Longrightarrow>
    length xs + length s + ec_size cur \<le> n \<Longrightarrow> delivers rs n (e_config cur xs s) (ec_loop stk cur ps)"
  unfolding replay_def by blast

lemma replay_idle:
  "replay rs n stk EcIdle ps \<Longrightarrow> stack_on rs stk s \<Longrightarrow> pieces_on rs ps xs \<Longrightarrow> length xs + length s \<le> n \<Longrightarrow>
    delivers rs n (e_idle xs s) (ec_loop stk EcIdle ps)"
  by (simp only: replay_def e_live.simps ec_size.simps e_config.simps add_0; blast)

lemma deliver_shift:
  "xs \<noteq> [] \<Longrightarrow> runs n e_shift (e_idle xs s) [] u \<Longrightarrow>
    length (u EInput) + length (u EPending) < length xs \<Longrightarrow> delivers rs n u ys \<Longrightarrow>
    delivers rs n (e_idle xs s) ys"
  unfolding delivers_def by (auto intro: e_loop_shift)

lemma deliver_seek:
  "runs n (e_seek d r co) (e_pending xs s d r m co) [] u \<Longrightarrow>
    length (u EInput) + length (u EPending) < length xs + m \<Longrightarrow> delivers rs n u ys \<Longrightarrow>
    delivers rs n (e_pending xs s d r m co) ys"
  unfolding delivers_def by (auto intro: e_loop_seek)

lemma shelve_stack:
  assumes h: "stack_on rs stk s" and pos: "0<m"
  shows "stack_on rs ((if co then EcOpen d orig m cc else EcDone (Text (replicate m d))) # stk)
    (e_shelve d (residue_of orig) m co cc @ s)"
proof (cases co)
  case True then show ?thesis using stack_on.run[OF pos h, where d=d and orig=orig and cc=cc] by (simp add: open_cells_def)
next
  case False then show ?thesis using stack_on.node[OF paints_replicate[of rs m d] h] by simp
qed

lemma replay_empty: "replay rs n stk EcIdle []"
proof (unfold replay_def, intro allI impI)
  fix s xs assume st: "stack_on rs stk s" and cells: "pieces_on rs [] xs" and "e_live EcIdle"
    and cap: "length xs + length s + ec_size EcIdle \<le> n"
  have xs: "xs=[]" using cells by (cases rule: pieces_on.cases) simp_all
  obtain w where w: "settled s = rev (finished w)" "paints rs w (ec_collect stk [])" using stack_collect[OF st] by blast
  have a: "runs n e_resolve (e_idle [] s) [] (e_idle (finished w) [])"
    using e_loop_finish[where n=n and s=s] w(1) cap by simp
  show "delivers rs n (e_config EcIdle xs s) (ec_loop stk EcIdle [])"
    by (simp only: delivers_def xs e_config.simps ec_loop.simps, intro exI[of _ w] conjI w(2) a)
qed

lemma replay_node:
  assumes ih: "replay rs n (EcDone i # stk) EcIdle ps"
  shows "replay rs n stk EcIdle (Node i#ps)"
proof (unfold replay_def, intro allI impI)
  fix s xs assume st: "stack_on rs stk s" and cells: "pieces_on rs (Node i#ps) xs" and "e_live EcIdle"
    and cap: "length xs + length s + ec_size EcIdle \<le> n"
  obtain w ys where x: "xs = finished w @ ys" "paints rs w [i]" "pieces_on rs ps ys"
    using cells by (cases rule: pieces_on.cases) auto
  have room: "length ys + length (rev (finished w) @ s) \<le> n" using cap x(1) by (simp; arith)
  have b: "delivers rs n (e_idle ys (rev (finished w) @ s)) (ec_loop (EcDone i#stk) EcIdle ps)"
    by (rule replay_idle[OF ih stack_on.node[OF x(2) st] x(3) room])
  obtain u where paint: "paints rs u (ec_loop (EcDone i#stk) EcIdle ps)"
    and tail: "runs n e_resolve (e_idle ys (rev (finished w) @ s)) [] (e_idle (finished u) [])"
    using b unfolding delivers_def by blast
  have len: "length (finished w @ ys) + length s \<le> n" using cap x(1) by simp
  show "delivers rs n (e_config EcIdle xs s) (ec_loop stk EcIdle (Node i#ps))"
    unfolding x(1) delivers_def e_config.simps ec_loop.simps
    by (intro exI[of _ u] conjI paint e_loop_word[OF len tail])
qed
lemma replay_delimiters:
  assumes zero: "m=0 \<Longrightarrow> replay rs n stk EcIdle ps"
    and pending: "m\<noteq>0 \<Longrightarrow> cc \<Longrightarrow> replay rs n stk (EcPending d m m co) ps"
    and opened: "m\<noteq>0 \<Longrightarrow> \<not>cc \<Longrightarrow> co \<Longrightarrow> replay rs n (EcOpen d m m False#stk) EcIdle ps"
    and literal_case: "m\<noteq>0 \<Longrightarrow> \<not>cc \<Longrightarrow> \<not>co \<Longrightarrow> replay rs n (EcDone (Text (replicate m d))#stk) EcIdle ps"
  shows "replay rs n stk EcIdle (Delims d m co cc # ps)"
proof (unfold replay_def, intro allI impI)
  fix s xs assume st: "stack_on rs stk s" and cells: "pieces_on rs (Delims d m co cc # ps) xs" and "e_live EcIdle"
    and cap: "length xs + length s + ec_size EcIdle \<le> n"
  obtain ys where x: "xs = run_cells d m co cc @ ys" "pieces_on rs ps ys"
    using cells by (cases rule: pieces_on.cases) auto
  have space: "length (run_cells d m co cc @ ys) + length s \<le> n" using cap x(1) by simp
  note step = e_shift_run[OF pieces_head[OF x(2)] space]
  let ?u = "if m = 0 then e_idle ys s else if cc then e_pending ys s d (residue_of m) m co
    else e_idle ys (e_shelve d (residue_of m) m co False @ s)"
  have prog: "length (?u EInput) + length (?u EPending) < length (run_cells d m co cc @ ys)"
    by (cases "m = 0"; cases cc; simp add: run_cells_def)
  show "delivers rs n (e_config EcIdle xs s) (ec_loop stk EcIdle (Delims d m co cc # ps))"
    unfolding e_config.simps x(1)
    apply (rule deliver_shift[OF _ step prog], simp add: run_cells_def)
    subgoal
  proof (cases "m=0")
    case True
    have b: "length ys + length s \<le> n" using space by (simp add: run_cells_def)
    show ?thesis by (simp only: True if_True ec_loop.simps HOL.refl replay_idle[OF zero[OF True] st x(2) b])
  next
    case nz: False
    have pos: "0<m" using nz by simp
    show ?thesis
    proof (cases cc)
      case True
      have b: "length ys + length s + ec_size (EcPending d m m co) \<le> n" using space by (simp add: run_cells_def; arith)
      have g: "e_live (EcPending d m m co)" by (simp add: pos)
      show ?thesis using replayD[OF pending[OF nz True] st x(2) g b] by (simp only: nz True if_False if_True ec_loop.simps e_config.simps)
    next
      case False
      let ?entry = "if co then EcOpen d m m False else EcDone (Text (replicate m d))"
      have h: "replay rs n (?entry#stk) EcIdle ps" using opened[OF nz False] literal_case[OF nz False] by (cases co; simp)
      have b: "length ys + length (e_shelve d (residue_of m) m co False @ s) \<le> n"
        using e_shift_workspace[where xs=ys and s=s and d=d and r="residue_of m" and m=m and co=co and cc=False] space False by simp
      show ?thesis using replay_idle[OF h shelve_stack[OF st pos] x(2) b]
        by (cases co; simp add: nz False)
    qed
  qed
  done
qed

lemma replay_miss:
  assumes st: "stack_on rs stk s" and cells: "pieces_on rs ps xs" and pos: "0<m"
    and cap: "length xs + length s + (m+1) \<le> n"
    and miss: "ec_seek d orig co stk [] = None"
    and tail: "replay rs n (if co then EcOpen d orig m True # stk else EcDone (Text (replicate m d)) # stk) EcIdle ps"
  shows "delivers rs n (e_pending xs s d (residue_of orig) m co) (ec_loop stk (EcPending d orig m co) ps)"
proof -
  have pre: "skipped d orig co s" using stack_seek[OF st paints_nil, where d=d and orig=orig and co=co] by (simp only: miss seek_view.simps)
  have t: "replay rs n ((if co then EcOpen d orig m True else EcDone (Text (replicate m d))) # stk) EcIdle ps"
    using tail by (cases co; simp)
  have b: "length xs + length (e_shelve d (residue_of orig) m co True @ s) \<le> n"
    by (rule order_trans[OF e_miss_workspace cap])
  have prog: "length (e_idle xs (e_shelve d (residue_of orig) m co True @ s) EInput) +
      length (e_idle xs (e_shelve d (residue_of orig) m co True @ s) EPending) < length xs + m" using pos by simp
  show ?thesis by (rule deliver_seek[OF e_seek_none[OF pre pos cap] prog])
    (use replay_idle[OF t shelve_stack[OF st pos] cells b] in \<open>subst ec_loop.simps, simp only: miss option.case, cases co; simp\<close>)
qed
definition reduced_stack :: "bool \<Rightarrow> inline list \<Rightarrow> scalar \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> ec_entry list \<Rightarrow> nat \<Rightarrow> ec_entry list" where
  "reduced_stack strong inner d lo k cc stk u = EcDone (if strong then Strong inner else Emphasis inner) #
     (if u < k then EcOpen d lo (k-u) cc # stk else stk)"

definition residual_cur :: "scalar \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> ec_cursor" where
  "residual_cur d orig m co u = (if u<m then EcPending d orig (m-u) co else EcIdle)"

lemma reduction_rep:
  assumes st: "stack_on rs stk s" and prefix: "settled pre = rev (finished w)" and body: "paints rs w inner"
    and u: "u = (if strong then 2 else 1)"
  shows "stack_on rs (reduced_stack strong inner d lo k cc stk u) (e_reduce strong pre d (residue_of lo) k cc s)"
proof -
  let ?tail = "if u<k then open_cells d lo (k-u) cc @ s else s"
  have tail: "stack_on rs (if u<k then EcOpen d lo (k-u) cc # stk else stk) ?tail"
    by (cases "u<k"; simp only: if_True if_False; intro st stack_on.run; simp)
  show ?thesis
  proof (cases strong)
    case True then show ?thesis using stack_on.node[OF paints_strong[OF body] tail]
      by (simp add: reduced_stack_def e_reduce_def Let_def open_cells_def prefix u cong: if_cong split del: if_split)
  next
    case False then show ?thesis using stack_on.node[OF paints_emphasis[OF body] tail]
      by (simp add: reduced_stack_def e_reduce_def Let_def open_cells_def prefix u cong: if_cong split del: if_split)
  qed
qed

lemma replay_hit:
  assumes st: "stack_on rs stk s" and cells: "pieces_on rs ps xs" and pos: "0<m"
    and cap: "length xs + length s + (m+1) \<le> n"
    and hit: "ec_seek d orig co stk [] = Some (EcHit inner lo k cc below)"
    and strong: "strong = (2\<le>k \<and> 2\<le>m)" and u: "u = (if strong then 2 else 1)"
    and ih: "replay rs n (reduced_stack strong inner d lo k cc below u) (residual_cur d orig m co u) ps"
  shows "delivers rs n (e_pending xs s d (residue_of orig) m co) (ec_loop stk (EcPending d orig m co) ps)"
proof -
  obtain pre z w where cut: "s = pre @ open_cells d lo k cc @ z" and skip: "skipped d orig co pre"
    and k: "0<k" and fits: "ec_fits d orig co d lo k cc" and prefix: "settled pre = rev (finished w)"
    and paint: "paints rs w inner" and below: "stack_on rs below z"
    using stack_seek[OF st paints_nil, where d=d and orig=orig and co=co]
    by (simp only: hit seek_view.simps append_Nil2; blast)
  have first: "admissible d (residue_of orig) co (OpenUnit d (residue_of lo) cc)"
    by (simp only: admissible_iff[OF k] fits)
  have b: "length xs + (length pre + (k + 1 + length z)) + (m+1) \<le> n" using cap cut by (simp add: open_cells_def)
  let ?t = "e_reduce strong pre d (residue_of lo) k cc z"
  let ?c = "residual_cur d orig m co u"
  let ?ss = "reduced_stack strong inner d lo k cc below u"
  have step: "runs n (e_seek d (residue_of orig) co) (e_pending xs s d (residue_of orig) m co) [] (e_config ?c xs ?t)"
    using e_seek_some[OF skip first k pos b] by (simp add: cut open_cells_def strong u residual_cur_def e_recheck_def split: if_splits)
  have lim: "length xs + length ?t + ec_size ?c \<le> n" using reduce_budget[OF k pos b strong u, where d=d and a="residue_of lo" and cc=cc]
    by (simp add: residual_cur_def split: if_splits)
  have um: "0 < u \<and> u \<le> m"
  proof (cases strong)
    case True then show ?thesis using strong u by simp
  next
    case False then show ?thesis using pos u by simp
  qed
  have prog: "length (e_config ?c xs ?t EInput) + length (e_config ?c xs ?t EPending) < length xs + m"
    using um by (cases "u < m") (simp_all add: residual_cur_def)
  have live: "e_live ?c" by (simp add: residual_cur_def)
  have eq: "ec_loop stk (EcPending d orig m co) ps = ec_loop ?ss ?c ps"
    by (subst ec_loop.simps, simp only: hit option.case ec_hit.case, cases strong;
        use strong in \<open>simp only: reduced_stack_def residual_cur_def u if_True if_False; simp del: ec_loop.simps\<close>)
  show ?thesis unfolding eq by (rule deliver_seek[OF step prog replayD[OF ih reduction_rep[OF below prefix paint u] cells live lim]])
qed
theorem replay_all: "replay rs n stk cur ps"
proof (induction stk cur ps rule: ec_loop.induct)
  case 1 then show ?case by (rule replay_empty)
next
  case 2 then show ?case by (rule replay_node)
next
  case 3 show ?case by (rule replay_delimiters[OF 3])
next
  case (4 stk d orig m co ps)
  show ?case
  proof (unfold replay_def, intro allI impI)
    fix s xs assume st: "stack_on rs stk s" and cells: "pieces_on rs ps xs" and live: "e_live (EcPending d orig m co)"
      and cap: "length xs + length s + ec_size (EcPending d orig m co) \<le> n"
    have pos: "0<m" and room: "length xs + length s + (m+1) \<le> n" using cap live by simp_all
    show "delivers rs n (e_config (EcPending d orig m co) xs s) (ec_loop stk (EcPending d orig m co) ps)"
    proof (cases "ec_seek d orig co stk []")
      case None then show ?thesis unfolding e_config.simps by (intro replay_miss[OF st cells pos room None 4(1)[OF None]])
    next
      case (Some h)
      obtain inner lo k cc below where hit: "h = EcHit inner lo k cc below" by (cases h)
      note eq = Some[unfolded hit]
      show ?thesis
      proof (cases "2 \<le> k \<and> 2 \<le> m")
        case True
        show ?thesis unfolding e_config.simps
          by (rule replay_hit[where strong=True and u=2, OF st cells pos room eq])
             (use True 4(2)[OF Some hit True] in \<open>simp_all add: reduced_stack_def residual_cur_def\<close>)
      next
        case False
        show ?thesis unfolding e_config.simps
          by (rule replay_hit[where strong=False and u=1, OF st cells pos room eq])
             (use False 4(3)[OF Some hit False] in \<open>simp_all add: reduced_stack_def residual_cur_def cong: if_cong\<close>)
      qed
    qed
  qed
qed

theorem resolve_runs_tape:
  assumes cells: "pieces_on rs ps xs" and cap: "length xs \<le> n"
  obtains w where "paints rs w (resolve_runs ps)" "runs n e_resolve (e_idle xs []) [] (e_idle (finished w) [])"
proof -
  have h: "delivers rs n (e_idle xs []) (ec_loop [] EcIdle ps)"
    by (rule replay_idle[OF replay_all stack_on.nil cells]) (use cap in simp)
  show thesis using that h unfolding delivers_def resolve_runs_def by blast
qed
lemma raise_capacity:
  "runs m a s ys t \<Longrightarrow> m \<le> n \<Longrightarrow> runs n a s ys t"
  by (induction rule: runs.induct) (auto intro: runs.intros)

theorem resolve_in_place:
  assumes pieces: "pieces_on rs ps xs" and cap: "length xs \<le> n"
  obtains w where "paints rs w (resolve_runs ps)" "length w \<le> length xs"
    "runs n e_resolve (e_idle xs []) [] (e_idle (finished w) [])"
proof -
  obtain w where p: "paints rs w (resolve_runs ps)"
    and r: "runs (length xs) e_resolve (e_idle xs []) [] (e_idle (finished w) [])"
    by (rule resolve_runs_tape[OF pieces order_refl])
  have initial: "fits (length xs) (e_idle xs [])" unfolding fits_def by (intro allI; case_tac i; simp)
  have size: "length w \<le> length xs"
    using effects_fits[OF script_effects[OF r] initial, unfolded fits_def, rule_format, of EInput] by simp
  show thesis by (rule that[OF p size raise_capacity[OF r cap]])
qed

end
