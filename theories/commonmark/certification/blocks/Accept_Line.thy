theory Accept_Line
  imports Block_Step_Stores
begin

lemma bk_accept_line_derives:
  assumes free: "bk_free s" and pos: "0<n" and depth: "length (bfs c) \<le> n"
    and valid: "list_all bc_frame_ok (bfs c)" and cap: "indent_weight line \<le> n"
    and parse: "bc_matchl (rev (bfs c)) (blf c) (0,line) = (j,(col,xs))"
    and bound: "j \<le> length (bfs c)"
    and tail: "derives n (k (bk_col col xs) (j=length (bfs c)))
       ((bk_split s c j)(BkLine:=bk_ink xs)) [] u"
  shows "derives n (bk_accept_line k) ((bk_cfg s c)(BkLine:=bk_ink line)) [] u"
proof -
  let ?r = "(bk_cfg s c)(BkLine:=bk_ink line)"
  let ?a = "?r(BkFrames:=[], BkOuter:=rev (bk_sums (bfs c)))"
  let ?b = "(bk_split s c j)(BkLine:=bk_ink xs, BkCursor:=[BkMat (pointer False (col,xs))])"
  have drain: "derives n (drain BkFrames BkOuter) ?r [] ?a"
    using drain_derives[where src=BkFrames and dst=BkOuter and s="?r" and n=n] depth free
    by (simp add: bk_cfg_def bk_leaf_def bk_base_def bk_free_def fr_sums_def)
  have mat: "derives n (match_containers (blf c \<noteq> BLNone))
      (mat (rev (bfs c)) [] line []) []
      (mat (drop j (rev (bfs c))) (rev (take j (rev (bfs c)))) xs [pointer False (col,xs)])"
    using match_containers_derives[OF pos _ cap _ parse] depth valid by simp
  have relocated: "derives n (relocate bk_m_lane bk_m bk_get_m (match_containers (blf c \<noteq> BLNone))) ?a [] ?b"
  proof (rule relocate_shared[where s="mat (rev (bfs c)) [] line []" and t="mat (drop j (rev (bfs c))) (rev (take j (rev (bfs c)))) xs [pointer False (col,xs)]", OF bk_m_inj _ mat])
    show "\<And>x. bk_get_m (bk_m x) = x" by simp
    fix i show "?a (bk_m_lane i) = map bk_m (mat (rev (bfs c)) [] line [] i)"
      using free by (cases i; simp add: bk_free_def bk_clean_def bk_cfg_def bk_leaf_def bk_base_def fr_sums_def o_def rev_map)
  next
    fix i show "?b (bk_m_lane i) = map bk_m (mat (drop j (rev (bfs c))) (rev (take j (rev (bfs c)))) xs [pointer False (col,xs)] i)"
      using free bound by (cases i; simp add: bk_free_def bk_clean_def bk_split_def bk_cfg_def bk_leaf_def bk_base_def fr_sums_def o_def rev_take pointer_def position_def)
  next
    fix x assume a: "\<And>i. x \<noteq> bk_m_lane i"
    show "?b x = ?a x" using a[of MLine] a[of MWork] a[of MOuter] a[of MInner] a[of MCursor]
      by (simp add: bk_split_def)
  qed
  have kind: "(peek ?a BkKind \<noteq> None) = (blf c \<noteq> BLNone)"
    by (cases "blf c"; simp add: peek_def bk_cfg_def bk_leaf_def bk_base_def)
  have empty: "((bk_split s c j)(BkLine:=bk_ink xs)) BkCursor = []"
    using free by (simp add: bk_split_def bk_cfg_def bk_leaf_def bk_base_def bk_free_def)
  have eq: "?b(BkCursor:=[]) = (bk_split s c j)(BkLine:=bk_ink xs)"
    by (rule ext; simp add: empty[simplified])
  have toss: "derives n (Discard BkCursor) ?b [] ((bk_split s c j)(BkLine:=bk_ink xs))"
    using scalar_toss[where s="?b" and i=BkCursor and xs="[]" and a="BkMat (pointer False (col,xs))" and n=n]
    by (simp only: fun_upd_same eq)
  have pointer: "pointer False (col,xs) = MPos False (scalar_of (bk_col col xs))"
    by (simp add: pointer_def position_def)
  have small: "bk_col col xs < 55296" by (cases "xs=[]"; simp)
  have outer: "(peek ?b BkOuter = None) = (j=length (bfs c))"
    using bound by (auto simp add: peek_def bk_split_def bk_cfg_def bk_leaf_def bk_base_def fr_sums_def split: list.splits)
  have endrun: "derives n (Predict (\<lambda>v. case v BkCursor of Some (BkMat (MPos _ c)) \<Rightarrow>
        Discard BkCursor ;; k (point c) (v BkOuter = None) | _ \<Rightarrow> Silent)) ?b [] u"
    apply (rule derives.inspect)
    using derives_seq0[OF toss tail] outer
    by (simp only: peek_def fun_upd_same list.simps option.simps bk_cell.simps match_sym.simps pointer point_scalar_of_small[OF small])
  have middle: "derives n (Predict (\<lambda>v. relocate bk_m_lane bk_m bk_get_m (match_containers (v BkKind \<noteq> None)))) ?a [] ?b"
    by (rule derives.inspect) (simp only: kind relocated)
  show ?thesis unfolding bk_accept_line_def
    by (rule derives_seq0[OF drain derives_seq0[OF middle endrun]])
qed

end
