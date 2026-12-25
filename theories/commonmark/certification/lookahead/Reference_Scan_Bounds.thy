theory Reference_Scan_Bounds
  imports Link_Label_Correct Decode_Budget CommonMark_Attributes.Reference_Attributes
begin

section \<open>Consumed extents and sizes of the reference scanners\<close>

text \<open>Every scanner returns a suffix of its input; the scanned piece, with the
  scalars the key and decoded fields can occupy, fits in the consumed text.\<close>

subsection \<open>Suffixes\<close>

lemma sfx_trans: "(\<exists>p. s = p @ u) \<Longrightarrow> (\<exists>q. u = q @ r) \<Longrightarrow> \<exists>p. s = p @ r"
  by (metis append_assoc)

lemma sfx_cons: "(\<exists>p. s = p @ r) \<Longrightarrow> \<exists>p. c # s = p @ r"
  by (metis append_Cons)

lemma sfx_dropWhile: "\<exists>p. xs = p @ dropWhile P xs"
  by (metis takeWhile_dropWhile_id)

lemma rd_gap_b_sfx: "\<exists>p. s = p @ rd_gap_b s"
proof (induction s)
  case Nil then show ?case by simp
next
  case (Cons c cs) then show ?case by (cases "horizontal c") (auto intro: sfx_cons)
qed

lemma rd_gap_a_sfx: "\<exists>p. s = p @ rd_gap_a s"
proof (induction s)
  case Nil then show ?case by simp
next
  case (Cons c cs)
  show ?case
  proof (cases "horizontal c")
    case True with Cons show ?thesis by (auto intro: sfx_cons)
  next
    case False
    show ?thesis
    proof (cases "point c = 10")
      case True
      then show ?thesis using False sfx_cons[OF rd_gap_b_sfx[of cs], of c] by simp
    next
      case False' : False
      then show ?thesis using False by (auto intro: exI[of _ "[]"])
    qed
  qed
qed

lemma rd_eol_sfx: "rd_eol s = Some r \<Longrightarrow> \<exists>p. s = p @ r"
  by (induction s arbitrary: r) (auto split: if_splits intro: sfx_cons exI[of _ "[_]"])

lemma rd_label_sfx: "rd_label acc s = Some (l, r) \<Longrightarrow> \<exists>p. s = p @ scalar_of 93 # r"
  by (auto simp: rd_label_body dest!: label_body_extent)

lemma rd_angle_sfx: "rd_angle acc s = Some (l, r) \<Longrightarrow> \<exists>p. s = p @ r"
proof (induction acc s arbitrary: l r rule: rd_angle.induct)
  case 1 then show ?case by (simp split: if_splits)
next
  case (2 acc c cs)
  from "2.prems" show ?case
    unfolding rd_angle.simps(2)[of acc c cs]
    using "2.IH"
    by (auto simp del: rd_angle.simps(2) split: if_splits list.splits; metis append_Cons)
qed

lemma rd_bare_sfx: "rd_bare n acc s = Some (l, r) \<Longrightarrow> \<exists>p. s = p @ r"
proof (induction n acc s arbitrary: l r rule: rd_bare.induct)
  case 1 then show ?case by (simp split: if_splits)
next
  case (2 n acc c cs)
  from "2.prems" show ?case
    unfolding rd_bare.simps(2)[of n acc c cs]
    using "2.IH"
    by (auto simp del: rd_bare.simps(2) split: if_splits list.splits nat.splits; metis append_Cons)
qed

lemma rd_title_body_sfx: "rd_title_body p q acc s = Some (l, r) \<Longrightarrow> \<exists>u. s = u @ r"
proof (induction p q acc s arbitrary: l r rule: rd_title_body.induct)
  case 1 then show ?case by (simp split: if_splits)
next
  case (2 p q acc c cs)
  from "2.prems" show ?case
    unfolding rd_title_body.simps(2)[of p q acc c cs]
    using "2.IH"
    by (auto simp del: rd_title_body.simps(2) split: if_splits list.splits; metis append_Cons)
qed

lemma rd_title_sfx: "rd_title s = Some (t, r) \<Longrightarrow> \<exists>p. s = p @ r"
  by (auto simp: rd_title_def split: list.splits if_splits option.splits prod.splits
       dest!: rd_title_body_sfx; metis append_Cons)

lemma rd_dest_sfx: "rd_dest s = Some (d, r) \<Longrightarrow> \<exists>p. s = p @ r"
proof (cases s)
  case Nil then show "rd_dest s = Some (d, r) \<Longrightarrow> ?thesis" by (simp add: rd_dest_def)
next
  case (Cons c cs)
  assume h: "rd_dest s = Some (d, r)"
  show ?thesis
  proof (cases "point c = 60")
    case True
    then have "rd_angle [] cs = Some (d, r)" using h Cons by (simp add: rd_dest_def)
    from rd_angle_sfx[OF this] show ?thesis using Cons by (auto intro: sfx_cons)
  next
    case False
    then have "rd_bare 0 [] s = Some (d, r)" using h Cons by (simp add: rd_dest_def)
    from rd_bare_sfx[OF this] show ?thesis .
  qed
qed

lemma rd_label_scan_sfx: "rd_label_scan s = Some (lab, r) \<Longrightarrow> \<exists>p. s = p @ scalar_of 93 # r"
  by (auto simp: rd_label_scan_def split: list.splits if_splits option.splits prod.splits
       dest!: rd_label_sfx; metis append_Cons)

lemma rd_inline_tail_sfx: "rd_inline_tail s = Some (d, t, r) \<Longrightarrow> \<exists>p. s = p @ r"
proof -
  assume h: "rd_inline_tail s = Some (d, t, r)"
  have gap: "\<And>x. \<exists>p. x = p @ rd_gap_a x" by (rule rd_gap_a_sfx)
  have close: "rd_inline_close d r2 = Some (d', t', r') \<Longrightarrow> \<exists>p. r2 = p @ r'" for d d' t' r2 r'
  proof -
    assume c: "rd_inline_close d r2 = Some (d', t', r')"
    show ?thesis
    proof (cases "rd_gap_a r2")
      case Nil then show ?thesis using c by (simp add: rd_inline_close_def)
    next
      case (Cons e r4)
      have g: "\<exists>p. r2 = p @ e # r4" using rd_gap_a_sfx[of r2] Cons by simp
      show ?thesis
      proof (cases "point e = 41")
        case True then show ?thesis using c Cons g by (auto simp: rd_inline_close_def)
      next
        case False
        with c Cons obtain a b f r6 where t: "rd_title (e # r4) = Some (a, b)"
          and g2: "rd_gap_a b = f # r6" "r' = r6"
          by (auto simp: rd_inline_close_def split: if_splits option.splits list.splits)
        from g obtain p0 where a1: "r2 = p0 @ e # r4" by blast
        from rd_title_sfx[OF t] obtain p1 where a2: "e # r4 = p1 @ b" by blast
        from rd_gap_a_sfx[of b] g2(1) obtain p2 where a3: "b = p2 @ f # r6" by auto
        have "r2 = (p0 @ p1 @ p2 @ [f]) @ r6" by (simp add: a1 a2 a3)
        then show ?thesis using g2 by blast
      qed
    qed
  qed
  from h obtain c u d0 r2 where s: "s = c # u" and dd: "rd_dest (rd_gap_a u) = Some (d0, r2)"
    and cl: "rd_inline_close d0 r2 = Some (d, t, r)"
    by (auto simp: rd_inline_tail_def split: list.splits if_splits option.splits)
  have "\<exists>p. u = p @ r2" by (rule sfx_trans[OF rd_gap_a_sfx rd_dest_sfx[OF dd]])
  with close[OF cl] have "\<exists>p. u = p @ r" by (blast intro: sfx_trans)
  then show ?thesis using s by (auto intro: sfx_cons)
qed

lemma rd_reference_sfx: "rd_reference refs raw after = Some (t, rest) \<Longrightarrow> \<exists>u. after = u @ rest"
proof -
  have lab: "rd_label_scan x = Some (l, r) \<Longrightarrow> \<exists>u. x = u @ r" for x l r
  proof -
    assume h: "rd_label_scan x = Some (l, r)"
    from rd_label_scan_sfx[OF h] obtain p where "x = p @ scalar_of 93 # r" by blast
    then show "\<exists>u. x = u @ r" by (intro exI[of _ "p @ [scalar_of 93]"]) simp
  qed
  assume h: "rd_reference refs raw after = Some (t, rest)"
  show ?thesis
  proof (cases after)
    case Nil then show ?thesis using h by (auto simp: rd_reference_def rd_lookup_def split: option.splits if_splits dest: lab)
  next
    case (Cons c r1)
    show ?thesis
    proof (cases r1)
      case Nil then show ?thesis using h Cons by (auto simp: rd_reference_def rd_lookup_def split: option.splits if_splits dest: lab)
    next
      case (Cons d r)
      show ?thesis using h \<open>after = c # r1\<close> Cons
        by (auto simp: rd_reference_def rd_lookup_def split: option.splits if_splits dest: lab
            intro: exI[of _ "[c, d]"])
    qed
  qed
qed

theorem read_tail_extent:
  "read_tail refs raw after = Some (t, rest) \<Longrightarrow> \<exists>u. after = u @ rest"
  by (auto simp: read_tail_def split: option.splits dest: rd_inline_tail_sfx rd_reference_sfx)

subsection \<open>Sizes\<close>

definition title_cost :: "source option \<Rightarrow> nat" where
  "title_cost t = (case t of None \<Rightarrow> 0 | Some v \<Rightarrow> length v)"

lemma rd_label_scan_space:
  "rd_label_scan s = Some (x, r) \<Longrightarrow> length x + length r < length s"
  by (auto simp: rd_label_scan_def rd_label_body split: list.splits option.splits if_splits prod.splits
      dest!: label_body_extent)

lemma rd_label_scan_bound: "rd_label_scan s = Some (lab, r) \<Longrightarrow> length lab \<le> 999"
  by (auto simp: rd_label_scan_def rd_label_ok_def split: list.splits option.splits if_splits)

lemma rd_raw_label_bound: "rd_raw_ok lab \<Longrightarrow> length lab \<le> 999"
  by (simp add: rd_raw_ok_def rd_label_ok_def)

lemma rd_title_body_space:
  "rd_title_body p q acc s = Some (l, r) \<Longrightarrow> length l + length r < length acc + length s"
proof (induction p q acc s arbitrary: l r rule: rd_title_body.induct)
  case 1 then show ?case by (simp split: if_splits)
next
  case (2 p q acc c cs)
  from "2.prems" show ?case
    unfolding rd_title_body.simps(2)[of p q acc c cs]
    using "2.IH"
    by (auto simp del: rd_title_body.simps(2) split: if_splits list.splits; fastforce)
qed

lemma rd_title_space: "rd_title s = Some (x, r) \<Longrightarrow> length x + length r < length s"
  by (auto simp: rd_title_def split: list.splits if_splits option.splits prod.splits
      dest!: rd_title_body_space)

lemma rd_angle_space_gen:
  "rd_angle acc s = Some (l, r) \<Longrightarrow> length l + length r < length acc + length s"
proof (induction acc s arbitrary: l r rule: rd_angle.induct)
  case 1 then show ?case by (simp split: if_splits)
next
  case (2 acc c cs)
  from "2.prems" show ?case
    unfolding rd_angle.simps(2)[of acc c cs]
    using "2.IH"
    by (auto simp del: rd_angle.simps(2) split: if_splits list.splits; fastforce)
qed

lemma rd_bare_space_gen:
  "rd_bare n acc s = Some (l, r) \<Longrightarrow> length l + length r \<le> length acc + length s"
proof (induction n acc s arbitrary: l r rule: rd_bare.induct)
  case 1 then show ?case by (auto split: if_splits)
next
  case (2 n acc c cs)
  from "2.prems" show ?case
    unfolding rd_bare.simps(2)[of n acc c cs]
    using "2.IH"
    by (auto simp del: rd_bare.simps(2) split: if_splits list.splits nat.splits; fastforce)
qed

lemma rd_dest_space: "rd_dest s = Some (d, r) \<Longrightarrow> length d + length r \<le> length s"
  by (cases s) (auto simp: rd_dest_def simp del: rd_bare.simps(2) split: if_splits
      dest: rd_angle_space_gen rd_bare_space_gen)

lemma rd_def_dest_space: "rd_def_dest s = Some (d, r) \<Longrightarrow> Suc (length d + length r) \<le> length s \<or> (length d + length r \<le> length s \<and> d \<noteq> [])"
  unfolding rd_def_dest_def
  by (auto simp del: rd_bare.simps(2) split: list.splits if_splits option.splits
      dest!: rd_angle_space_gen rd_bare_space_gen)

lemma rd_def_dest_le_sum: "rd_def_dest s = Some (d, r) \<Longrightarrow> length d + length r \<le> length s"
  using rd_def_dest_space by fastforce

lemma rd_inline_space:
  assumes "rd_inline_tail s = Some (d, t, r)"
  shows "length d + title_cost t + length r \<le> length s"
proof -
  have dest: "rd_dest (rd_gap_a x) = Some (a, b) \<Longrightarrow> length a + length b \<le> length x" for x a b
    by (drule rd_dest_space) (rule order_trans[OF _ rd_gap_a_le])
  have title: "rd_title (rd_gap_a x) = Some (a, b) \<Longrightarrow> length a + length b \<le> length x" for x a b
    by (drule rd_title_space) (meson less_le_trans less_imp_le_nat rd_gap_a_le)
  have ws: "rd_gap_a x = c # cs \<Longrightarrow> length cs \<le> length x" for x c cs
    using rd_gap_a_le[of x] by auto
  from assms show ?thesis
    unfolding rd_inline_tail_def rd_inline_close_def Let_def
    by (auto simp: title_cost_def split: list.splits option.splits if_splits
        dest!: dest title ws rd_title_space; linarith)
qed

lemma rd_def_rest_space:
  assumes "rd_def_rest lab d r4 = Some (lab', d', t', r')"
  shows "title_cost t' + length r' \<le> length r4"
proof -
  have title: "rd_title (rd_gap_a x) = Some (a, b) \<Longrightarrow> length a + length b < length x" for x a b
    by (drule rd_title_space) (rule less_le_trans[OF _ rd_gap_a_le])
  have eol: "rd_eol y = Some z \<Longrightarrow> length z \<le> length y" for y z :: "scalar list"
    by (rule rd_eol_le)
  from assms show ?thesis
    unfolding rd_def_rest_def
    by (auto simp: title_cost_def split: option.splits if_splits prod.splits
        dest!: rd_eol_le title; linarith)
qed

lemma rd_scan_space:
  assumes "rd_def s = Some (lab, d, t, r)"
  shows "Suc (length lab + length d + title_cost t + length r) \<le> length s"
proof -
  from assms obtain lab0 c r2 d4 r4 where lab: "rd_label_scan s = Some (lab0, c # r2)"
    and dd: "rd_def_dest (rd_gap_a r2) = Some (d4, r4)" and rest: "rd_def_rest lab0 d4 r4 = Some (lab, d, t, r)"
    by (auto simp: rd_def_def split: option.splits list.splits if_splits prod.splits)
  have l0: "lab = lab0" using rest by (auto simp: rd_def_rest_def split: option.splits if_splits prod.splits)
  have a: "length lab + length (c # r2) < length s" using rd_label_scan_space[OF lab] l0 by simp
  have b: "length d4 + length r4 \<le> length (rd_gap_a r2)" by (rule rd_def_dest_le_sum[OF dd])
  have g: "length (rd_gap_a r2) \<le> length r2" by (rule rd_gap_a_le)
  have c: "title_cost t + length r \<le> length r4" by (rule rd_def_rest_space[OF rest])
  have dd': "d = d4" using rest by (auto simp: rd_def_rest_def split: option.splits if_splits prod.splits)
  show ?thesis using a b g c dd' by simp
qed

lemma title_decode_space: "title_cost (map_option decode_markup t) \<le> 2 * title_cost t"
  by (cases t) (auto simp: title_cost_def decode_markup_bound)

subsection \<open>Partitioning the input among definitions\<close>

definition def_cost :: "source \<times> target \<Rightarrow> nat" where
  "def_cost = (\<lambda>(k,t). Suc (length k + length (destination t) + (case link_title t of None \<Rightarrow> 0 | Some v \<Rightarrow> length v)))"

lemma rd_entry_cost:
  assumes "rd_def s = Some (lab, d, t, r)"
  shows "4 * length r + def_cost (rd_entry lab d t) \<le> 4 * length s"
proof -
  have key: "length (label_key lab) \<le> 3 * length lab" by (rule label_key_bound)
  have dest: "length (decode_markup d) \<le> 2 * length d" by (rule decode_markup_bound)
  have title: "title_cost (map_option decode_markup t) \<le> 2 * title_cost t" by (rule title_decode_space)
  have "Suc (length lab + length d + title_cost t + length r) \<le> length s" by (rule rd_scan_space[OF assms])
  then show ?thesis using key dest title
    by (simp add: def_cost_def rd_entry_def title_cost_def[symmetric] split: option.splits; linarith)
qed

lemma rd_defs_partition:
  "rd_defs acc s = (ds, rest) \<Longrightarrow>
     4 * length rest + sum_list (map def_cost ds) \<le> 4 * length s + sum_list (map def_cost acc)"
proof (induction s arbitrary: acc ds rest rule: length_induct)
  case (1 s)
  show ?case
  proof (cases "rd_def s")
    case None
    have "(rev acc, s) = (ds, rest)" using 1(2) None by (simp add: rd_defs.simps[of acc s])
    then show ?thesis by (auto simp: rev_map[symmetric] sum_list_rev)
  next
    case (Some v)
    obtain lab d t r where v: "v = (lab, d, t, r)" by (cases v) auto
    have def: "rd_def s = Some (lab, d, t, r)" using Some v by simp
    have step: "rd_defs (rd_entry lab d t # acc) r = (ds, rest)"
      using 1(2) by (simp add: rd_defs.simps[of acc s] def)
    have lt: "length r < length s" by (rule rd_def_lt[OF def])
    show ?thesis using 1(1)[rule_format, OF lt step] rd_entry_cost[OF def] by simp
  qed
qed

theorem read_defs_partition:
  "read_defs s = (ds, rest) \<Longrightarrow> 4 * length rest + sum_list (map def_cost ds) \<le> 4 * length s"
  using rd_defs_partition[of "[]" s ds rest] by (simp add: read_defs_def)

theorem read_defs_bound:
  "read_defs s = (ds, rest) \<Longrightarrow> length rest + sum_list (map def_cost ds) \<le> 4 * length s"
  by (drule read_defs_partition) linarith

end
