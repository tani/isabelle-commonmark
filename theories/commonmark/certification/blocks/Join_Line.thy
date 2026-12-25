theory Join_Line
  imports Block_Step_Stores
begin

lemma split_join_frames:
  assumes "j \<le> length fs"
  shows "rev (bk_sums (drop j (rev fs))) @ bk_sums (drop (length fs - j) fs) = bk_sums fs"
  by (simp only: fr_sums_def rev_map map_append [symmetric] rev_drop rev_rev_ident length_rev; simp)

lemma bk_join_derives:
  assumes free: "bk_free s" and j: "j \<le> length (bfs c)" and cap: "length (bfs c) \<le> n"
  shows "derives n bk_join (bk_split s c j) [] (bk_debt s c j)"
proof -
  let ?q = "bk_split s c j"
  have rows: "?q BkOuter = bk_sums (drop j (rev (bfs c)))"
    "?q BkFrames = bk_sums (drop (length (bfs c)-j) (bfs c))" "?q BkDebt = []"
    using free by (simp_all add: bk_split_def bk_cfg_def bk_leaf_def bk_base_def bk_free_def)
  have lengths: "length (?q BkOuter) + length (?q BkFrames) \<le> n"
    "length (?q BkOuter) + length (?q BkDebt) \<le> n"
    using j cap free by (simp_all add: bk_split_def bk_cfg_def bk_leaf_def bk_base_def bk_free_def fr_sums_def)
  have run: "derives n bk_join ?q [] (?q(BkOuter := [], BkFrames := rev (?q BkOuter) @ ?q BkFrames,
      BkDebt := replicate (length (?q BkOuter)) bk_tick @ ?q BkDebt))"
    unfolding bk_join_def by (rule join_frames_derives) (use lengths in simp_all)
  have eq: "?q(BkOuter := [], BkFrames := rev (?q BkOuter) @ ?q BkFrames,
      BkDebt := replicate (length (?q BkOuter)) bk_tick @ ?q BkDebt) = bk_debt s c j"
    by (rule ext; use free j in \<open>simp add: rows bk_split_def bk_debt_def bk_cfg_def bk_leaf_def bk_base_def bk_free_def split_join_frames[unfolded fr_sums_def, simplified] fr_sums_def\<close>)
  show ?thesis using run by (simp only: eq)
qed

lemma bk_forget_cut_derives:
  assumes free: "bk_free s" and j: "j \<le> length (bfs c)" and cap: "length (bfs c) \<le> n"
  shows "derives n bk_forget_cut ((bk_split s c j)(BkLine:=xs)) [] ((bk_cfg s c)(BkLine:=xs))"
proof -
  let ?q = "(bk_split s c j)(BkLine:=xs)"
  have rows: "?q BkOuter = bk_sums (drop j (rev (bfs c)))"
    "?q BkFrames = bk_sums (drop (length (bfs c)-j) (bfs c))"
    by (simp_all add: bk_split_def)
  have len: "length (?q BkOuter) + length (?q BkFrames) \<le> n"
    using j cap by (simp only: rows length_map fr_sums_def length_drop length_rev diff_diff_cancel; simp)
  have run: "derives n bk_forget_cut ?q [] (?q(BkOuter := [], BkFrames := rev (?q BkOuter) @ ?q BkFrames))"
    unfolding bk_forget_cut_def by (rule drain_derives) (use len in simp_all)
  have eq: "?q(BkOuter := [], BkFrames := rev (?q BkOuter) @ ?q BkFrames) = (bk_cfg s c)(BkLine:=xs)"
    by (rule ext; use free j in \<open>simp add: rows bk_split_def bk_cfg_def bk_leaf_def bk_base_def bk_free_def split_join_frames\<close>)
  show ?thesis using run by (simp only: eq)
qed

lemma bk_join_new_derives:
  assumes free: "bk_free s" and j: "j \<le> length (bfs c)" and cap: "length (bfs c) \<le> n"
    and extra: "b \<Longrightarrow> 0 < j"
  shows "derives n bk_join ((bk_new (bk_split s c j) os t l)(BkDebt := (if b then [bk_tick] else []))) []
    ((bk_new (bk_debt s c j) os t l)(BkDebt := replicate (length (bfs c)-j + (if b then 1 else 0)) bk_tick))"
proof -
  let ?q = "(bk_new (bk_split s c j) os t l)(BkDebt := (if b then [bk_tick] else []))"
  have rows: "?q BkOuter = bk_sums (drop j (rev (bfs c)))"
    "?q BkFrames = bk_sums (drop (length (bfs c)-j) (bfs c))"
    "?q BkDebt = (if b then [bk_tick] else [])"
    by (simp_all add: bk_new_def bk_split_def)
  have len1: "length (?q BkOuter) + length (?q BkFrames) \<le> n"
    using j cap by (simp add: bk_new_def bk_split_def fr_sums_def)
  have len2: "length (?q BkOuter) + length (?q BkDebt) \<le> n"
    using j cap extra by (cases b; simp add: bk_new_def bk_split_def fr_sums_def; linarith)
  note lens = len1 len2
  have run: "derives n bk_join ?q [] (?q(BkOuter := [], BkFrames := rev (?q BkOuter) @ ?q BkFrames,
      BkDebt := replicate (length (?q BkOuter)) bk_tick @ ?q BkDebt))"
    unfolding bk_join_def by (rule join_frames_derives) (use lens in simp_all)
  have eq: "?q(BkOuter := [], BkFrames := rev (?q BkOuter) @ ?q BkFrames,
      BkDebt := replicate (length (?q BkOuter)) bk_tick @ ?q BkDebt) =
    (bk_new (bk_debt s c j) os t l)(BkDebt := replicate (length (bfs c)-j + (if b then 1 else 0)) bk_tick)"
    by (rule ext; use free j in \<open>simp add: rows bk_new_def bk_split_def bk_debt_def bk_cfg_def bk_leaf_def bk_base_def bk_free_def split_join_frames[unfolded fr_sums_def, simplified] fr_sums_def replicate_add Suc_diff_le replicate_append_same\<close>)
  show ?thesis using run by (simp only: eq)
qed

lemma bk_join_keep_derives:
  assumes free: "bk_free s" and wf: "bc_wf (bfs c)" and pos: "0 < j"
    and j: "j \<le> length (bfs c)" and cap: "length (bfs c) \<le> n"
  shows "derives n bk_join_keep (bk_new (bk_split s c j) os t l) []
    (bk_new (bk_debt s c (bc_keep (bfs c) j os)) os t l)"
proof -
  let ?q = "bk_new (bk_split s c j) os t l"
  let ?k = "bc_keep (bfs c) j os"
  let ?b = "?k < j"
  have bounds: "1 \<le> ?k \<and> ?k \<le> length (bfs c)" using bc_keep_bounds[OF wf _ j, of os] pos by simp
  have probe: "observes n (bk.keep_probe BkFrames BkOpens) ?q ?b"
    by (rule push_codec.keep_probe_bc[OF bk.push_codec_axioms pos j])
       (simp_all add: bk_new_def bk_split_def)
  have debt: "?q BkDebt = []" using free
    by (simp add: bk_new_def bk_split_def bk_cfg_def bk_leaf_def bk_base_def bk_free_def)
  have npos: "0 < n" using pos j cap by simp
  have delta: "length (bfs c) - ?k = length (bfs c) - j + (if ?b then 1 else 0)"
    using push_codec.bc_keep_drops[OF bk.push_codec_axioms pos j, of os] pos j by (auto; presburger)
  have extra: "?b \<Longrightarrow> 0 < j" using pos .
  have eq: "(bk_new (bk_debt s c j) os t l)(BkDebt :=
        replicate (length (bfs c)-j + (if ?b then 1 else 0)) bk_tick) =
      bk_new (bk_debt s c ?k) os t l"
    by (rule ext; simp add: bk_new_def bk_debt_def delta)
  have joined: "derives n bk_join (?q(BkDebt := (if ?b then [bk_tick] else []))) []
    (bk_new (bk_debt s c ?k) os t l)"
    using bk_join_new_derives[where b="?b" and os=os and t=t and l=l, OF free j cap extra] by (simp only: eq)
  have branch: "derives n ((if ?b then Store BkDebt bk_tick else Silent) ;; bk_join) ?q []
    (bk_new (bk_debt s c ?k) os t l)"
  proof (cases ?b)
    case True
    have put: "derives n (Store BkDebt bk_tick) ?q [] (?q(BkDebt := [bk_tick]))"
      using scalar_put[where s="?q" and i=BkDebt and a=bk_tick and n=n] debt npos by simp
    show ?thesis using derives_seq0[OF put] joined True by simp
  next
    case False
    have unchanged: "?q(BkDebt := []) = ?q" by (rule ext; simp add: debt)
    have join: "derives n bk_join ?q [] (bk_new (bk_debt s c ?k) os t l)"
      using joined False by (simp only: if_False unchanged)
    show ?thesis using derives_seq0[OF derives.skip join] False by simp
  qed
  show ?thesis unfolding bk_join_keep_def
    by (rule observes_derives[where x="?b", OF probe]) (rule branch)
qed

end
