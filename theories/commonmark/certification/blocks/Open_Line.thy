theory Open_Line
  imports Block_Step_Stores
begin

lemma bk_opening_derives:
  assumes free: "bk_free s" and pos: "0 < n" and cap: "indent_weight xs \<le> n"
    and parse: "bc_chain [] ip it (col,xs) = (os,t,l)"
    and cont: "derives n (k (leaf_view t)) (bk_new (bk_split s c j) (rev os) t l) [] u"
  shows "derives n (bk_opening (bk_col col xs) ip it k)
    ((bk_split s c j)(BkLine:=bk_ink xs)) [] u"
proof -
  let ?b = "bk_split s c j"
  let ?r = "?b(BkLine:=bk_ink xs)"
  let ?q = "?b(BkLine:=bk_ink (leaf_payload t l), BkTag:=bk_ink (rev (leaf_run t)),
    BkStarts:=bk_starts os, BkCursor:=[BkCh (CReg (decided (fst l) (leaf_view t)))])"
  have bound: "length os \<le> n"
  proof -
    have a: "length os \<le> bc_weight xs" using bc_chain_markers[OF parse] by simp
    have b: "bc_weight xs \<le> length xs" unfolding bc_weight_def by (rule length_filter_le)
    show ?thesis using a b indent_weight_length[of xs] cap by linarith
  qed
  have source: "derives n (read_opening (bk_col col xs) ip it)
    (chain_at xs [] None) [] (opening_store os t l)"
  proof (cases "xs = []")
    case True
    have eq: "os = [] \<and> t = BTNone \<and> l = (col,[])"
      using parse by (simp only: True chain_empty prod.inject)
    have p: "bc_chain [] ip it (0,[]) = ([],BTNone,(0,[]))" by (rule chain_empty)
    have run: "derives n (read_opening 0 ip it) (chain_at [] [] None) []
      (opening_store [] BTNone (0,[]))" by (rule read_opening_derives[OF pos _ p]) (use cap True in simp)
    show ?thesis using run eq True by (simp add: opening_store_def decided_def)
  next
    case False
    have phrase: "read_opening (col mod 4) ip it = read_opening col ip it"
      by (simp only: read_opening_def scan_chain_def seek_def mod_mod_trivial)
    show ?thesis using read_opening_derives[OF pos cap parse] False by (simp only: if_False phrase)
  qed
  have pre: "?r (bk_ch_lane i) = map bk_ch (chain_at xs [] None i)" for i
    using free by (cases i; simp add: bk_free_def bk_clean_def bk_split_def bk_cfg_def bk_leaf_def bk_base_def)
  have post: "?q (bk_ch_lane i) = map bk_ch (opening_store os t l i)" for i
    using free by (cases i; simp add: opening_store_def chain_at_def bk_free_def bk_clean_def
      bk_split_def bk_cfg_def bk_leaf_def bk_base_def rev_map comp_def)
  have frame: "?q z = ?r z" if "\<And>i. z \<noteq> bk_ch_lane i" for z
    using that[of ChLine] that[of ChTag] that[of ChStarts] that[of ChControl]
    by simp
  have opened: "derives n (relocate bk_ch_lane bk_ch bk_get_ch (read_opening (bk_col col xs) ip it)) ?r [] ?q"
    by (rule relocate_shared[OF bk_ch_inj bk_ch_inverse source pre post frame])
  have drained: "derives n (drain BkStarts BkOpens) ?q []
    (?q(BkStarts:=[], BkOpens:=bk_starts (rev os)))"
    using drain_derives[of BkStarts BkOpens ?q n] bound free
    by (simp add: bk_free_def bk_split_def bk_cfg_def bk_leaf_def bk_base_def rev_map)
  let ?d = "?q(BkStarts:=[], BkOpens:=bk_starts (rev os))"
  have eq: "?d(BkCursor:=[]) = bk_new ?b (rev os) t l"
    by (rule ext) (use free in \<open>simp add: bk_new_def bk_free_def bk_split_def bk_cfg_def bk_leaf_def bk_base_def\<close>)
  have toss: "derives n (Discard BkCursor) ?d [] (bk_new ?b (rev os) t l)"
    unfolding eq[symmetric] by (rule scalar_toss[where xs="[]" and a="BkCh (CReg (decided (fst l) (leaf_view t)))"]) simp
  have view: "peek ?d BkCursor = Some (BkCh (CReg (Decided
    (scalar_of (if leaf_view t = IndentLine then fst l mod 4 else 0)) (leaf_view t))))"
    by (simp add: peek_def decided_def)
  have tail: "derives n (Predict (\<lambda>v. case v BkCursor of
    Some (BkCh (CReg (Decided _ tag))) \<Rightarrow> Discard BkCursor ;; k tag | _ \<Rightarrow> Silent)) ?d [] u"
    by (rule derives.inspect) (simp only: view option.case bk_cell.case chain_sym.case chain_reg.case derives_seq0[OF toss cont])
  show ?thesis unfolding bk_opening_def by (rule derives_seq0[OF opened derives_seq0[OF drained tail]])
qed

end
