theory Match_Emphasis
  imports CommonMark_Spec.Spec_Emphasis CommonMark_Convert.Convert_Emphasis
begin

section \<open>Correspondence of the emphasis converter to the relational rules\<close>

subsection \<open>Flanking\<close>

lemma make_delims_spec_flank:
  assumes "emph_delim d"
  shows "(make_delims p d len n = Delims d len co cc) \<longleftrightarrow> spec_flank p d n co cc"
proof -
  have "d = emph_star \<or> d = emph_under" using assms by (simp add: emph_delim_def)
  moreover have "emph_under = scalar_of 95" by (simp add: emph_under_def)
  moreover have "emph_star \<noteq> scalar_of 95"
    by (simp add: emph_star_def point_inject[symmetric] point_scalar_of scalar_valid_def)
  ultimately show ?thesis
    using assms
    by (cases p; cases n)
       (auto simp: make_delims_def spec_flank_def emph_can_open_def emph_can_close_def
          emph_left_flanking_def emph_right_flanking_def nb_class_def emph_space_def
          emph_punct_def Let_def split: if_splits)
qed

lemma make_delims_exists:
  assumes "emph_delim d"
  shows "\<exists>co cc. make_delims p d len n = Delims d len co cc \<and> spec_flank p d n co cc"
proof -
  have "\<exists>co cc. make_delims p d len n = Delims d len co cc"
    by (simp add: make_delims_def Let_def)
  then show ?thesis using assms make_delims_spec_flank by blast
qed

declare ec_loop.simps[simp del]

subsection \<open>Abstraction from converter states to relational states\<close>

fun ec_spec :: "piece \<Rightarrow> spec_piece" where
  "ec_spec (Node a) = Atom a"
| "ec_spec (Delims d n co cc) = Run d n co cc"

fun ec_positive :: "piece \<Rightarrow> bool" where
  "ec_positive (Node _) = True"
| "ec_positive (Delims _ n _ _) = (0 < n)"

definition ec_item :: "ec_entry \<Rightarrow> emph_item" where
  "ec_item e = (case e of EcDone i \<Rightarrow> EDone [i] | EcOpen d lo n cc \<Rightarrow> ELive d lo n cc)"

definition ec_abs :: "ec_entry list \<Rightarrow> emph_item list" where
  "ec_abs stk = rev (map ec_item stk)"

fun ec_cur_abs :: "ec_cursor \<Rightarrow> emph_cur option" where
  "ec_cur_abs EcIdle = None"
| "ec_cur_abs (EcPending d orig m co) = Some (ECur d orig m co)"

lemma ec_abs_Nil [simp]: "ec_abs [] = []"
  by (simp add: ec_abs_def)

lemma ec_abs_Cons [simp]: "ec_abs (e # es) = ec_abs es @ [ec_item e]"
  by (simp add: ec_abs_def)

lemma ec_abs_append [simp]: "ec_abs (xs @ ys) = ec_abs ys @ ec_abs xs"
  by (simp add: ec_abs_def)

lemma ec_item_simps [simp]:
  "ec_item (EcDone i) = EDone [i]"
  "ec_item (EcOpen d lo n cc) = ELive d lo n cc"
  by (simp_all add: ec_item_def)

lemma emph_flatten_append [simp]:
  "emph_flatten (xs @ ys) = emph_flatten xs @ emph_flatten ys"
  by (induction xs rule: emph_flatten.induct) auto

lemma ec_collect_flatten:
  "ec_collect es acc = emph_flatten (ec_abs es) @ acc"
proof (induction es arbitrary: acc)
  case Nil then show ?case by simp
next
  case (Cons e es) then show ?case by (cases e) (auto simp: ec_inline_def)
qed

definition ec_fit_entry :: "scalar \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> ec_entry \<Rightarrow> bool" where
  "ec_fit_entry d orig co e =
     (case e of EcOpen d' lo n cc \<Rightarrow> ec_fits d orig co d' lo n cc | EcDone _ \<Rightarrow> False)"

lemma ec_item_admissible:
  "emph_admissible d orig co (ec_item e) \<longleftrightarrow> ec_fit_entry d orig co e"
  by (cases e; auto simp: emph_admissible_def ec_fit_entry_def ec_fits_def emph_sum_ok_def; arith)

subsection \<open>Searching the stack\<close>

lemma ec_seek_Some:
  "ec_seek d orig co stk acc = Some (EcHit inner lo n cc below) \<Longrightarrow>
   \<exists>skipped. stk = skipped @ EcOpen d lo n cc # below \<and> inner = ec_collect skipped acc \<and>
             (\<forall>e \<in> set skipped. \<not> ec_fit_entry d orig co e) \<and> ec_fits d orig co d lo n cc"
proof (induction d orig co stk acc arbitrary: inner lo n cc below rule: ec_seek.induct)
  case (1 d orig co acc) then show ?case by simp
next
  case (2 d orig co i es acc)
  from 2(2) have "ec_seek d orig co es (i # acc) = Some (EcHit inner lo n cc below)" by simp
  from 2(1)[OF this] obtain skipped where
    "es = skipped @ EcOpen d lo n cc # below" "inner = ec_collect skipped (i # acc)"
    "\<forall>e \<in> set skipped. \<not> ec_fit_entry d orig co e" "ec_fits d orig co d lo n cc"
    by blast
  then show ?case
    by (intro exI[of _ "EcDone i # skipped"]) (simp add: ec_fit_entry_def ec_inline_def)
next
  case (3 d orig co d' lo' n' cc' es acc)
  show ?case
  proof (cases "ec_fits d orig co d' lo' n' cc'")
    case True
    with 3(2) show ?thesis by (intro exI[of _ "[]"]) (auto simp: ec_fits_def)
  next
    case False
    with 3(2) have "ec_seek d orig co es (Text (replicate n' d') # acc) =
        Some (EcHit inner lo n cc below)" by simp
    from 3(1)[OF False this] obtain skipped where
      "es = skipped @ EcOpen d lo n cc # below"
      "inner = ec_collect skipped (Text (replicate n' d') # acc)"
      "\<forall>e \<in> set skipped. \<not> ec_fit_entry d orig co e" "ec_fits d orig co d lo n cc"
      by blast
    with False show ?thesis
      by (intro exI[of _ "EcOpen d' lo' n' cc' # skipped"])
         (simp add: ec_fit_entry_def ec_inline_def)
  qed
qed

lemma ec_seek_None:
  "ec_seek d orig co stk acc = None \<Longrightarrow> \<forall>e \<in> set stk. \<not> ec_fit_entry d orig co e"
  by (induction d orig co stk acc rule: ec_seek.induct)
     (auto simp: ec_fit_entry_def split: if_splits)

lemma ec_seek_latest:
  assumes "ec_seek d orig co stk [] = Some (EcHit inner lo n cc below)"
  shows "\<exists>skipped.
           emph_latest (ec_abs stk) d orig co (ec_abs below) (ELive d lo n cc) (ec_abs skipped) \<and>
           inner = emph_flatten (ec_abs skipped) \<and> stk = skipped @ EcOpen d lo n cc # below"
proof -
  from ec_seek_Some[OF assms] obtain skipped where
    sk: "stk = skipped @ EcOpen d lo n cc # below" "inner = ec_collect skipped []"
        "\<forall>e \<in> set skipped. \<not> ec_fit_entry d orig co e" "ec_fits d orig co d lo n cc"
    by blast
  have adm: "emph_admissible d orig co (ELive d lo n cc)"
    using sk(4) ec_item_admissible[of d orig co "EcOpen d lo n cc"]
    by (simp add: ec_fit_entry_def)
  have nadm: "\<forall>y \<in> set (ec_abs skipped). \<not> emph_admissible d orig co y"
    using sk(3) by (auto simp: ec_abs_def ec_item_admissible)
  have "emph_latest (ec_abs stk) d orig co (ec_abs below) (ELive d lo n cc) (ec_abs skipped)"
    using sk(1) adm nadm by (simp add: emph_latest_def)
  with sk show ?thesis by (auto simp: ec_collect_flatten)
qed

lemma ec_latest_unique_rev:
  assumes "m @ x # a = m' @ x' # a'" "P x" "P x'"
    "\<forall>y \<in> set m. \<not> P y" "\<forall>y \<in> set m'. \<not> P y"
  shows "m = m' \<and> x = x' \<and> a = a'"
  using assms
proof (induction m arbitrary: m')
  case Nil
  then show ?case by (cases m') auto
next
  case (Cons y m)
  then show ?case by (cases m') auto
qed

lemma ec_latest_unique:
  assumes "pre @ x # mid = pre' @ x' # mid'" "P x" "P x'"
    "\<forall>y \<in> set mid. \<not> P y" "\<forall>y \<in> set mid'. \<not> P y"
  shows "pre = pre' \<and> x = x' \<and> mid = mid'"
proof -
  have "rev mid @ x # rev pre = rev mid' @ x' # rev pre'"
    using arg_cong[OF assms(1), of rev] by simp
  from ec_latest_unique_rev[OF this assms(2,3)] assms(4,5) show ?thesis by simp
qed

subsection \<open>One matching step\<close>

definition ec_k :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "ec_k n m = (if 2 \<le> n \<and> 2 \<le> m then 2 else 1)"

definition ec_merge :: "scalar \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> ec_entry list \<Rightarrow> inline list \<Rightarrow>
                       ec_entry list" where
  "ec_merge d lo n cc k below inner =
     EcDone (emph_wrap k inner) # (if k < n then EcOpen d lo (n - k) cc # below else below)"

definition ec_rest :: "scalar \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> ec_cursor" where
  "ec_rest d orig m co k = (if k < m then EcPending d orig (m - k) co else EcIdle)"

lemma ec_uses_k: "emph_uses n m (ec_k n m)"
  by (auto simp: emph_uses_def ec_k_def)

lemma ec_uses_unique: "emph_uses n m k \<Longrightarrow> k = ec_k n m"
  by (auto simp: emph_uses_def ec_k_def)

lemma ec_loop_pending:
  "ec_loop stk (EcPending d orig m co) ps =
     (case ec_seek d orig co stk [] of
        None \<Rightarrow> ec_loop (if co then EcOpen d orig m True # stk
                         else EcDone (Text (replicate m d)) # stk) EcIdle ps
      | Some (EcHit inner lo n cc below) \<Rightarrow>
          ec_loop (ec_merge d lo n cc (ec_k n m) below inner)
                  (ec_rest d orig m co (ec_k n m)) ps)"
proof -
  have unf: "ec_loop stk (EcPending d orig m co) ps =
     (case ec_seek d orig co stk [] of
        None \<Rightarrow> ec_loop (if co then EcOpen d orig m True # stk
                         else EcDone (Text (replicate m d)) # stk) EcIdle ps
      | Some (EcHit inner lo n cc below) \<Rightarrow>
          if 2 \<le> n \<and> 2 \<le> m
          then ec_loop (EcDone (Strong inner) #
                          (if 2 < n then EcOpen d lo (n - 2) cc # below else below))
                 (if 2 < m then EcPending d orig (m - 2) co else EcIdle) ps
          else ec_loop (EcDone (Emphasis inner) #
                          (if 1 < n then EcOpen d lo (n - 1) cc # below else below))
                 (if 1 < m then EcPending d orig (m - 1) co else EcIdle) ps)"
    by (rule ec_loop.simps(4))
  show ?thesis
    unfolding unf
    by (cases "ec_seek d orig co stk []")
       (auto
          simp: ec_merge_def ec_rest_def ec_k_def emph_wrap_def split: ec_hit.splits)
qed

lemma ec_merge_abs:
  "ec_abs (ec_merge d lo n cc k below inner) =
     emph_after (ec_abs below) d lo n cc k (ec_abs skipped)"
  if "inner = emph_flatten (ec_abs skipped)"
  using that by (auto simp: ec_merge_def emph_after_def emph_residue_def)

lemma ec_rest_abs:
  "ec_cur_abs (ec_rest d orig m co k) = (if k < m then Some (ECur d orig (m - k) co) else None)"
  by (simp add: ec_rest_def)

fun ec_ok :: "ec_cursor \<Rightarrow> bool" where
  "ec_ok EcIdle = True"
| "ec_ok (EcPending _ _ m _) = (0 < m)"

lemma ec_rest_ok: "ec_ok (ec_rest d orig m co k)"
  by (simp add: ec_rest_def)

lemma ec_step_emph_go:
  assumes lat: "emph_latest (ec_abs stk) d orig co (ec_abs below) (ELive d lo n cc) (ec_abs skipped)"
    and inn: "inner = emph_flatten (ec_abs skipped)" and m: "0 < m"
    and go: "emph_go (ec_abs (ec_merge d lo n cc (ec_k n m) below inner))
               (ec_cur_abs (ec_rest d orig m co (ec_k n m))) ps r"
  shows "emph_go (ec_abs stk) (Some (ECur d orig m co)) ps r"
proof -
  have k: "emph_uses n m (ec_k n m)" by (rule ec_uses_k)
  have kle: "ec_k n m \<le> m" using m by (auto simp: ec_k_def)
  have af: "emph_after (ec_abs below) d lo n cc (ec_k n m) (ec_abs skipped) =
            ec_abs (ec_merge d lo n cc (ec_k n m) below inner)"
    using ec_merge_abs[OF inn] by simp
  show ?thesis
  proof (cases "ec_k n m < m")
    case True
    then show ?thesis
      using go af by (auto intro!: emph_more[OF lat k True] simp: ec_rest_def)
  next
    case False
    with kle have "ec_k n m = m" by simp
    then show ?thesis
      using go af False by (auto intro!: emph_last[OF lat k] simp: ec_rest_def)
  qed
qed

subsection \<open>Soundness\<close>

lemma ec_loop_pending_raw:
  "ec_loop stk (EcPending d orig m co) ps =
     (case ec_seek d orig co stk [] of
        None \<Rightarrow> ec_loop (if co then EcOpen d orig m True # stk
                         else EcDone (Text (replicate m d)) # stk) EcIdle ps
      | Some (EcHit inner lo n cc below) \<Rightarrow>
          if 2 \<le> n \<and> 2 \<le> m
          then ec_loop (EcDone (Strong inner) #
                          (if 2 < n then EcOpen d lo (n - 2) cc # below else below))
                 (if 2 < m then EcPending d orig (m - 2) co else EcIdle) ps
          else ec_loop (EcDone (Emphasis inner) #
                          (if 1 < n then EcOpen d lo (n - 1) cc # below else below))
                 (if 1 < m then EcPending d orig (m - 1) co else EcIdle) ps)"
  by (rule ec_loop.simps(4))

lemma ec_loop_sound:
  "\<lbrakk> list_all ec_positive ps; ec_ok cur \<rbrakk> \<Longrightarrow>
   emph_go (ec_abs stk) (ec_cur_abs cur) (map ec_spec ps) (ec_loop stk cur ps)"
proof (induction stk cur ps rule: ec_loop.induct)
  case (1 stk)
  then show ?case by (simp add: ec_loop.simps(1) emph_eof ec_collect_flatten)
next
  case (2 stk a ps)
  then show ?case by (auto simp: ec_loop.simps(2) intro: emph_atom)
next
  case (3 stk d n co cc ps)
  have n0: "n \<noteq> 0" and ps: "list_all ec_positive ps" using 3(5) by auto
  have u: "ec_loop stk EcIdle (Delims d n co cc # ps) =
     (if n = 0 then ec_loop stk EcIdle ps
      else if cc then ec_loop stk (EcPending d n n co) ps
      else if co then ec_loop (EcOpen d n n False # stk) EcIdle ps
      else ec_loop (EcDone (Text (replicate n d)) # stk) EcIdle ps)"
    by (rule ec_loop.simps(3))
  show ?case
  proof (cases cc)
    case True
    have "emph_go (ec_abs stk) (ec_cur_abs (EcPending d n n co)) (map ec_spec ps)
            (ec_loop stk (EcPending d n n co) ps)"
      using 3(2) n0 True ps by simp
    then show ?thesis
      unfolding u using n0 True by (auto intro: emph_closer)
  next
    case cc: False
    show ?thesis
    proof (cases co)
      case True
      have "emph_go (ec_abs (EcOpen d n n False # stk)) None (map ec_spec ps)
              (ec_loop (EcOpen d n n False # stk) EcIdle ps)"
        using 3(3) n0 cc True ps by simp
      then show ?thesis
        unfolding u using n0 cc True by (auto intro: emph_opener)
    next
      case co: False
      have "emph_go (ec_abs (EcDone (Text (replicate n d)) # stk)) None (map ec_spec ps)
              (ec_loop (EcDone (Text (replicate n d)) # stk) EcIdle ps)"
        using 3(4) n0 cc co ps by simp
      then show ?thesis
        unfolding u using n0 cc co by (auto intro: emph_inert)
    qed
  qed
next
  case (4 stk d orig m co ps)
  have m: "0 < m" and ps: "list_all ec_positive ps" using 4(4,5) by auto
  show ?case
  proof (cases "ec_seek d orig co stk []")
    case None
    from ec_seek_None[OF None] have na:
      "\<forall>x \<in> set (ec_abs stk). \<not> emph_admissible d orig co x"
      by (auto simp: ec_abs_def ec_item_admissible)
    have IH: "emph_go (ec_abs (if co then EcOpen d orig m True # stk
                              else EcDone (Text (replicate m d)) # stk)) None (map ec_spec ps)
        (ec_loop (if co then EcOpen d orig m True # stk
                  else EcDone (Text (replicate m d)) # stk) EcIdle ps)"
      using 4(1)[OF None ps] by simp
    show ?thesis
      unfolding ec_loop_pending_raw None
      using IH na m by (cases co) (auto intro: emph_fail_open emph_fail_text)
  next
    case (Some h)
    then obtain inner lo n cc below where h: "h = EcHit inner lo n cc below" by (cases h)
    from ec_seek_latest[of d orig co stk inner lo n cc below] Some h obtain skipped where
      lat: "emph_latest (ec_abs stk) d orig co (ec_abs below) (ELive d lo n cc) (ec_abs skipped)"
      and inn: "inner = emph_flatten (ec_abs skipped)" by blast
    have sm: "ec_seek d orig co stk [] = Some (EcHit inner lo n cc below)" using Some h by simp
    have IH: "emph_go (ec_abs (ec_merge d lo n cc (ec_k n m) below inner))
        (ec_cur_abs (ec_rest d orig m co (ec_k n m))) (map ec_spec ps)
        (ec_loop (ec_merge d lo n cc (ec_k n m) below inner)
                 (ec_rest d orig m co (ec_k n m)) ps)"
    proof (cases "2 \<le> n \<and> 2 \<le> m")
      case True
      have "emph_go (ec_abs (EcDone (Strong inner) #
              (if 2 < n then EcOpen d lo (n - 2) cc # below else below)))
           (ec_cur_abs (if 2 < m then EcPending d orig (m - 2) co else EcIdle)) (map ec_spec ps)
           (ec_loop (EcDone (Strong inner) #
              (if 2 < n then EcOpen d lo (n - 2) cc # below else below))
              (if 2 < m then EcPending d orig (m - 2) co else EcIdle) ps)"
        using 4(2)[OF Some h True ps] by simp
      note * = this
      have k2: "ec_k n m = 2" using True by (simp add: ec_k_def)
      have e1: "ec_merge d lo n cc (ec_k n m) below inner = EcDone (Strong inner) #
          (if 2 < n then EcOpen d lo (n - 2) cc # below else below)"
        by (simp add: k2 ec_merge_def emph_wrap_def)
      have e2: "ec_rest d orig m co (ec_k n m) =
          (if 2 < m then EcPending d orig (m - 2) co else EcIdle)"
        by (simp add: k2 ec_rest_def)
      show ?thesis unfolding e1 e2 by (rule *)
    next
      case False
      have "emph_go (ec_abs (EcDone (Emphasis inner) #
              (if 1 < n then EcOpen d lo (n - 1) cc # below else below)))
           (ec_cur_abs (if 1 < m then EcPending d orig (m - 1) co else EcIdle)) (map ec_spec ps)
           (ec_loop (EcDone (Emphasis inner) #
              (if 1 < n then EcOpen d lo (n - 1) cc # below else below))
              (if 1 < m then EcPending d orig (m - 1) co else EcIdle) ps)"
        using 4(3)[OF Some h False ps] by simp
      note * = this
      have k1: "ec_k n m = 1" using False by (simp add: ec_k_def)
      have e1: "ec_merge d lo n cc (ec_k n m) below inner = EcDone (Emphasis inner) #
          (if 1 < n then EcOpen d lo (n - 1) cc # below else below)"
        by (simp add: k1 ec_merge_def emph_wrap_def)
      have e2: "ec_rest d orig m co (ec_k n m) =
          (if 1 < m then EcPending d orig (m - 1) co else EcIdle)"
        by (simp add: k1 ec_rest_def)
      show ?thesis unfolding e1 e2 by (rule *)
    qed
    have eq: "ec_loop stk (EcPending d orig m co) ps =
        ec_loop (ec_merge d lo n cc (ec_k n m) below inner)
                (ec_rest d orig m co (ec_k n m)) ps"
      by (simp add: ec_loop_pending sm)
    show ?thesis
      unfolding eq using ec_step_emph_go[OF lat inn m IH] by simp
  qed
qed

subsection \<open>Completeness\<close>

lemma ec_seek_skipped:
  "\<lbrakk> \<forall>e \<in> set sk. \<not> ec_fit_entry d orig co e; ec_fits d orig co d lo n cc \<rbrakk> \<Longrightarrow>
   ec_seek d orig co (sk @ EcOpen d lo n cc # below) acc =
     Some (EcHit (ec_collect sk acc) lo n cc below)"
proof (induction sk arbitrary: acc)
  case Nil then show ?case by simp
next
  case (Cons e sk)
  then show ?case by (cases e) (auto simp: ec_fit_entry_def ec_inline_def)
qed

lemma ec_seek_none_if:
  "\<forall>e \<in> set stk. \<not> ec_fit_entry d orig co e \<Longrightarrow> ec_seek d orig co stk acc = None"
proof (induction stk arbitrary: acc)
  case Nil then show ?case by simp
next
  case (Cons e stk) then show ?case by (cases e) (auto simp: ec_fit_entry_def)
qed

lemma ec_abs_split:
  assumes "ec_abs stk = pre @ x # mid"
  shows "\<exists>skipped e below. stk = skipped @ e # below \<and> ec_abs below = pre \<and>
           ec_abs skipped = mid \<and> ec_item e = x"
proof -
  have "map ec_item stk = rev mid @ x # rev pre"
    using arg_cong[OF assms, of rev] by (simp add: ec_abs_def)
  then obtain sk rest where
    "stk = sk @ rest" "map ec_item sk = rev mid" "map ec_item rest = x # rev pre"
    by (auto simp: map_eq_append_conv)
  moreover then obtain e below where "rest = e # below" "ec_item e = x" "map ec_item below = rev pre"
    by (cases rest) auto
  ultimately show ?thesis
    by (intro exI[of _ sk] exI[of _ e] exI[of _ below])
       (auto simp: ec_abs_def rev_map[symmetric] dest: arg_cong[where f=rev])
qed

lemma ec_latest_seek:
  assumes "emph_latest (ec_abs stk) d orig co pre (ELive d lo n cc) mid"
  shows "\<exists>skipped below. ec_seek d orig co stk [] = Some (EcHit (emph_flatten mid) lo n cc below) \<and>
           ec_abs below = pre \<and> ec_abs skipped = mid \<and>
           stk = skipped @ EcOpen d lo n cc # below"
proof -
  from assms have st: "ec_abs stk = pre @ ELive d lo n cc # mid"
    and adm: "emph_admissible d orig co (ELive d lo n cc)"
    and nadm: "\<forall>y \<in> set mid. \<not> emph_admissible d orig co y"
    by (simp_all add: emph_latest_def)
  from ec_abs_split[OF st] obtain skipped e below where
    s: "stk = skipped @ e # below" "ec_abs below = pre" "ec_abs skipped = mid"
       "ec_item e = ELive d lo n cc" by blast
  from s(4) have e: "e = EcOpen d lo n cc" by (cases e) auto
  have fits: "ec_fits d orig co d lo n cc"
    using adm ec_item_admissible[of d orig co "EcOpen d lo n cc"]
    by (simp add: ec_fit_entry_def)
  have "\<forall>e' \<in> set skipped. \<not> ec_fit_entry d orig co e'"
  proof
    fix e' assume "e' \<in> set skipped"
    then have "ec_item e' \<in> set mid" using s(3) by (auto simp: ec_abs_def)
    with nadm show "\<not> ec_fit_entry d orig co e'" by (auto simp: ec_item_admissible)
  qed
  from ec_seek_skipped[OF this fits, of below "[]"] s e show ?thesis
    by (auto simp: ec_collect_flatten)
qed

lemma ec_spec_Atom:
  assumes "Atom a # ps = map ec_spec qs"
  shows "\<exists>qs'. qs = Node a # qs' \<and> ps = map ec_spec qs'"
proof (cases qs)
  case Nil then show ?thesis using assms by simp
next
  case (Cons q qs') then show ?thesis using assms by (cases q) auto
qed

lemma ec_spec_Run:
  assumes "Run d n co cc # ps = map ec_spec qs"
  shows "\<exists>qs'. qs = Delims d n co cc # qs' \<and> ps = map ec_spec qs'"
proof (cases qs)
  case Nil then show ?thesis using assms by simp
next
  case (Cons q qs') then show ?thesis using assms by (cases q) auto
qed

lemma ec_spec_Nil: "[] = map ec_spec qs \<Longrightarrow> qs = []"
  by simp

lemma ec_cur_None: "None = ec_cur_abs cur \<Longrightarrow> cur = EcIdle"
  by (cases cur) auto

lemma ec_cur_Some: "Some (ECur d orig m co) = ec_cur_abs cur \<Longrightarrow> cur = EcPending d orig m co"
  by (cases cur) auto

lemma ec_complete:
  "emph_go st c qs r \<Longrightarrow> \<forall>stk cur ps. st = ec_abs stk \<longrightarrow> c = ec_cur_abs cur \<longrightarrow>
     qs = map ec_spec ps \<longrightarrow> list_all ec_positive ps \<longrightarrow> ec_ok cur \<longrightarrow>
     r = ec_loop stk cur ps"
proof (induction rule: emph_go.induct)
  case (emph_eof st)
  show ?case
  proof (intro allI impI)
    fix stk cur ps
    assume "st = ec_abs stk" "None = ec_cur_abs cur" "[] = map ec_spec ps"
    then show "emph_flatten st = ec_loop stk cur ps"
      by (cases ps) (simp_all add: ec_cur_None[of cur] ec_loop.simps(1) ec_collect_flatten)
  qed
next
  case (emph_atom st a ps r)
  show ?case
  proof (intro allI impI)
    fix stk cur qs
    assume a: "st = ec_abs stk" "None = ec_cur_abs cur" "Atom a # ps = map ec_spec qs"
      "list_all ec_positive qs" "ec_ok cur"
    from a(2) have cur: "cur = EcIdle" by (rule ec_cur_None)
    from ec_spec_Atom[OF a(3)] obtain qs' where qs: "qs = Node a # qs'" "ps = map ec_spec qs'"
      by blast
    have "r = ec_loop (EcDone a # stk) EcIdle qs'"
      using emph_atom.IH[rule_format, of "EcDone a # stk" EcIdle qs'] a qs by simp
    then show "r = ec_loop stk cur qs" by (simp add: cur qs ec_loop.simps(2))
  qed
next
  case (emph_inert n co cc st d ps r)
  show ?case
  proof (intro allI impI)
    fix stk cur qs
    assume a: "st = ec_abs stk" "None = ec_cur_abs cur" "Run d n co cc # ps = map ec_spec qs"
      "list_all ec_positive qs" "ec_ok cur"
    from a(2) have cur: "cur = EcIdle" by (rule ec_cur_None)
    from ec_spec_Run[OF a(3)] obtain qs' where qs: "qs = Delims d n co cc # qs'" "ps = map ec_spec qs'"
      by blast
    have "r = ec_loop (EcDone (Text (replicate n d)) # stk) EcIdle qs'"
      using emph_inert.IH[rule_format, of "EcDone (Text (replicate n d)) # stk" EcIdle qs'] a qs
      by simp
    then show "r = ec_loop stk cur qs"
      using emph_inert.hyps by (simp add: cur qs ec_loop.simps(3))
  qed
next
  case (emph_opener n co cc st d ps r)
  show ?case
  proof (intro allI impI)
    fix stk cur qs
    assume a: "st = ec_abs stk" "None = ec_cur_abs cur" "Run d n co cc # ps = map ec_spec qs"
      "list_all ec_positive qs" "ec_ok cur"
    from a(2) have cur: "cur = EcIdle" by (rule ec_cur_None)
    from ec_spec_Run[OF a(3)] obtain qs' where qs: "qs = Delims d n co cc # qs'" "ps = map ec_spec qs'"
      by blast
    have "r = ec_loop (EcOpen d n n False # stk) EcIdle qs'"
      using emph_opener.IH[rule_format, of "EcOpen d n n False # stk" EcIdle qs'] a qs by simp
    then show "r = ec_loop stk cur qs"
      using emph_opener.hyps by (simp add: cur qs ec_loop.simps(3))
  qed
next
  case (emph_closer n cc st d co ps r)
  show ?case
  proof (intro allI impI)
    fix stk cur qs
    assume a: "st = ec_abs stk" "None = ec_cur_abs cur" "Run d n co cc # ps = map ec_spec qs"
      "list_all ec_positive qs" "ec_ok cur"
    from a(2) have cur: "cur = EcIdle" by (rule ec_cur_None)
    from ec_spec_Run[OF a(3)] obtain qs' where qs: "qs = Delims d n co cc # qs'" "ps = map ec_spec qs'"
      by blast
    have "r = ec_loop stk (EcPending d n n co) qs'"
      using emph_closer.IH[rule_format, of stk "EcPending d n n co" qs'] a qs emph_closer.hyps
      by simp
    then show "r = ec_loop stk cur qs"
      using emph_closer.hyps by (simp add: cur qs ec_loop.simps(3))
  qed
next
  case (emph_more st d orig co pre lo n opcc mid m k ps r)
  show ?case
  proof (intro allI impI)
    fix stk cur qs
    assume a: "st = ec_abs stk" "Some (ECur d orig m co) = ec_cur_abs cur" "ps = map ec_spec qs"
      "list_all ec_positive qs" "ec_ok cur"
    from a(2) have cur: "cur = EcPending d orig m co" by (rule ec_cur_Some)
    from ec_latest_seek[OF emph_more.hyps(1)[unfolded a(1)]] obtain skipped below where
      sk: "ec_seek d orig co stk [] = Some (EcHit (emph_flatten mid) lo n opcc below)"
          "ec_abs below = pre" "ec_abs skipped = mid" by blast
    have kk: "k = ec_k n m" using ec_uses_unique emph_more.hyps(2) by blast
    have af: "ec_abs (ec_merge d lo n opcc k below (emph_flatten mid)) =
        emph_after pre d lo n opcc k mid"
      using ec_merge_abs[of "emph_flatten mid" skipped d lo n opcc k below] sk(2,3) by simp
    have rest: "ec_cur_abs (ec_rest d orig m co k) = Some (ECur d orig (m - k) co)"
      using emph_more.hyps(3) by (simp add: ec_rest_def)
    have "r = ec_loop (ec_merge d lo n opcc k below (emph_flatten mid)) (ec_rest d orig m co k) qs"
      using emph_more.IH[rule_format, of "ec_merge d lo n opcc k below (emph_flatten mid)"
          "ec_rest d orig m co k" qs] a af rest ec_rest_ok by simp
    then show "r = ec_loop stk cur qs"
      by (simp add: cur ec_loop_pending sk kk)
  qed
next
  case (emph_last st d orig co pre lo n opcc mid m k ps r)
  show ?case
  proof (intro allI impI)
    fix stk cur qs
    assume a: "st = ec_abs stk" "Some (ECur d orig m co) = ec_cur_abs cur" "ps = map ec_spec qs"
      "list_all ec_positive qs" "ec_ok cur"
    from a(2) have cur: "cur = EcPending d orig m co" by (rule ec_cur_Some)
    from ec_latest_seek[OF emph_last.hyps(1)[unfolded a(1)]] obtain skipped below where
      sk: "ec_seek d orig co stk [] = Some (EcHit (emph_flatten mid) lo n opcc below)"
          "ec_abs below = pre" "ec_abs skipped = mid" by blast
    have kk: "k = ec_k n m" using ec_uses_unique emph_last.hyps(2) by blast
    have af: "ec_abs (ec_merge d lo n opcc k below (emph_flatten mid)) =
        emph_after pre d lo n opcc k mid"
      using ec_merge_abs[of "emph_flatten mid" skipped d lo n opcc k below] sk(2,3) by simp
    have rest: "ec_rest d orig m co k = EcIdle"
      using emph_last.hyps(3) by (simp add: ec_rest_def)
    have "r = ec_loop (ec_merge d lo n opcc k below (emph_flatten mid)) EcIdle qs"
      using emph_last.IH[rule_format, of "ec_merge d lo n opcc k below (emph_flatten mid)"
          EcIdle qs] a af by simp
    then show "r = ec_loop stk cur qs"
      using rest by (simp add: cur ec_loop_pending sk kk)
  qed
next
  case (emph_fail_open m co st d orig ps r)
  show ?case
  proof (intro allI impI)
    fix stk cur qs
    assume a: "st = ec_abs stk" "Some (ECur d orig m co) = ec_cur_abs cur" "ps = map ec_spec qs"
      "list_all ec_positive qs" "ec_ok cur"
    from a(2) have cur: "cur = EcPending d orig m co" by (rule ec_cur_Some)
    have none: "ec_seek d orig co stk [] = None"
    proof (rule ec_seek_none_if, intro ballI)
      fix e assume "e \<in> set stk"
      then have "ec_item e \<in> set st" by (simp add: a(1) ec_abs_def)
      with emph_fail_open.hyps(3) show "\<not> ec_fit_entry d orig co e"
        by (auto simp: ec_item_admissible)
    qed
    have e0: "ec_loop stk cur qs = ec_loop (if co then EcOpen d orig m True # stk
                     else EcDone (Text (replicate m d)) # stk) EcIdle qs"
      by (simp add: cur ec_loop_pending none)
    have e: "ec_loop stk cur qs = ec_loop (EcOpen d orig m True # stk) EcIdle qs"
      using emph_fail_open.hyps(2) by (simp add: e0)
    have "r = ec_loop (EcOpen d orig m True # stk) EcIdle qs"
      using emph_fail_open.IH[rule_format, of "EcOpen d orig m True # stk" EcIdle qs] a by simp
    then show "r = ec_loop stk cur qs" by (simp add: e)
  qed
next
  case (emph_fail_text m co st d orig ps r)
  show ?case
  proof (intro allI impI)
    fix stk cur qs
    assume a: "st = ec_abs stk" "Some (ECur d orig m co) = ec_cur_abs cur" "ps = map ec_spec qs"
      "list_all ec_positive qs" "ec_ok cur"
    from a(2) have cur: "cur = EcPending d orig m co" by (rule ec_cur_Some)
    have none: "ec_seek d orig co stk [] = None"
    proof (rule ec_seek_none_if, intro ballI)
      fix e assume "e \<in> set stk"
      then have "ec_item e \<in> set st" by (simp add: a(1) ec_abs_def)
      with emph_fail_text.hyps(3) show "\<not> ec_fit_entry d orig co e"
        by (auto simp: ec_item_admissible)
    qed
    have e0: "ec_loop stk cur qs = ec_loop (if co then EcOpen d orig m True # stk
                     else EcDone (Text (replicate m d)) # stk) EcIdle qs"
      by (simp add: cur ec_loop_pending none)
    have e: "ec_loop stk cur qs = ec_loop (EcDone (Text (replicate m d)) # stk) EcIdle qs"
      using emph_fail_text.hyps(2) by (simp add: e0)
    have "r = ec_loop (EcDone (Text (replicate m d)) # stk) EcIdle qs"
      using emph_fail_text.IH[rule_format, of "EcDone (Text (replicate m d)) # stk" EcIdle qs] a
      by simp
    then show "r = ec_loop stk cur qs" by (simp add: e)
  qed
qed

subsection \<open>Agreement\<close>

text \<open>The converter's @{text Delims} piece corresponds to the relational
  @{text Run} piece, and @{text Node} to @{text Atom}. Positive lengths are
  the only ones the scanner produces (a run has at least one delimiter).\<close>

theorem resolve_runs_sound:
  "list_all ec_positive ps \<Longrightarrow> spec_emphasis (map ec_spec ps) (resolve_runs ps)"
  using ec_loop_sound[of ps EcIdle "[]"] by (simp add: spec_emphasis_def resolve_runs_def)

theorem resolve_runs_complete:
  "\<lbrakk> list_all ec_positive ps; spec_emphasis (map ec_spec ps) r \<rbrakk> \<Longrightarrow>
   r = resolve_runs ps"
  using ec_complete[of "[]" None "map ec_spec ps" r, rule_format, of "[]" EcIdle ps]
  by (simp add: spec_emphasis_def resolve_runs_def)

theorem resolve_runs_spec_emphasis:
  "list_all ec_positive ps \<Longrightarrow>
   spec_emphasis (map ec_spec ps) r \<longleftrightarrow> r = resolve_runs ps"
  using resolve_runs_sound resolve_runs_complete by blast

theorem resolve_runs_unique:
  "\<lbrakk> list_all ec_positive ps; spec_emphasis (map ec_spec ps) r;
     spec_emphasis (map ec_spec ps) r' \<rbrakk> \<Longrightarrow> r = r'"
  using resolve_runs_complete by blast

end
