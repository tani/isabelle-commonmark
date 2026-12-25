theory Line_Opening_Correct
  imports CommonMark_Grammar.Line_Opening Opening_Chain_Correct Leaf_Extract_Correct Line_Extraction_Correct
begin

lemma chain_terminal:
  assumes "bc_chain acc ip it l = (os,t,z)"
  shows "\<exists>b. final_leaf b z = t"
  using assms
proof (induction acc ip it l rule: bc_chain.induct)
  case (1 acc ip it l)
  show ?case
  proof (cases "bc_quote l")
    case (Some q)
    have "bc_chain (BOQuote # acc) False False q = (os,t,z)"
      using "1.prems" by (subst (asm) bc_chain.simps) (simp add: Some)
    then show ?thesis by (rule "1.IH"(2)[OF Some])
  next
    case q: None
    show ?thesis
    proof (cases "bc_item ip l")
      case (Some m)
      obtain k v d y where m: "m = (k,v,d,y)" by (cases m)
      have rec: "bc_chain (BOItem k v d # acc) False False y = (os,t,z)"
        using "1.prems" by (subst (asm) bc_chain.simps) (simp add: q Some m)
      show ?thesis using "1.IH"(1)[OF q Some _ _ _ rec] m by simp
    next
      case None
      show ?thesis using "1.prems" q None by (subst (asm) bc_chain.simps)
        (intro exI[of _ it]; auto simp: final_leaf_def split: option.splits)
    qed
  qed
qed

lemma extract_column:
  "extract_leaf i j u enc dec (point (scalar_of (if tag = IndentLine then col mod 4 else 0))) tag =
   extract_leaf i j u enc dec col tag"
proof -
  have r: "col mod 4 < 55296" by (rule less_trans[of _ 4]) simp_all
  show ?thesis by (cases tag) (simp_all add: extract_leaf_def point_scalar_of_small[OF r])
qed

definition opening_store :: "bc_open list \<Rightarrow> bc_term \<Rightarrow> bc_ln \<Rightarrow> chain_store" where
  "opening_store os t l = (chain_at (leaf_payload t l) (map open_view os)
    (Some (decided (fst l) (leaf_view t))))(ChTag := rev (map CChar (leaf_run t)))"

lemma gather_leaf_derives:
  assumes final: "final_leaf ip (c,ys) = t" and room: "indent_weight ys \<le> n"
  shows "derives n gather_leaf (chain_at ys (map open_view os) (Some (decided c (leaf_view t)))) []
      (opening_store os t (c,ys))"
proof -
  let ?s = "chain_at ys (map open_view os) (Some (decided c (leaf_view t)))"
  have a: "derives n (extract_leaf ChLine ChAux ChTag CChar chain_char c (leaf_view t)) ?s []
      (opening_store os t (c,ys))"
    using extract_leaf_derives[where i=ChLine and j=ChAux and u=ChTag and enc=CChar and dec=chain_char
        and s="?s" and col=c and ip=ip and xs=ys and n=n, OF _ _ _ _ _ room]
    by (simp add: final chain_change opening_store_def)
  have v: "peek ?s ChControl = Some (CReg (Decided (scalar_of (if leaf_view t = IndentLine then c mod 4 else 0)) (leaf_view t)))"
    by (simp add: peek_def decided_def)
  show ?thesis unfolding gather_leaf_def by (rule derives.inspect)
    (simp only: v option.case chain_sym.case chain_reg.case extract_column a)
qed

theorem read_opening_derives:
  assumes pos: "0 < n" and cap: "indent_weight xs \<le> n" and parse: "bc_chain [] ip it (col,xs) = (os,t,l)"
  shows "derives n (read_opening col ip it) (chain_at xs [] None) [] (opening_store os t l)"
proof -
  obtain c ys where l: "l = (c,ys)" by (cases l)
  note chain = scan_chain_derives[OF pos cap parse[unfolded l]]
  have bound: "indent_weight ys \<le> n" using bc_chain_capacity[OF parse] cap
    by (simp only: l snd_conv source_capacity_def indent_weight_def; simp)
  obtain b where final: "final_leaf b (c,ys) = t" using chain_terminal[OF parse] by (simp only: l; blast)
  show ?thesis unfolding read_opening_def l by (rule derives_seq0[OF chain gather_leaf_derives[OF final bound]])
qed

lemma pull_opening_derives:
  fixes embed :: "line_token \<Rightarrow> 'a"
  assumes tok: "\<And>x. token (embed x) = x" and inv: "\<And>x. dec (enc x) = x"
    and dis: "inp \<noteq> scr" and empty: "s scr = []" and src: "s inp = map embed (tokens_of_lines (l # ls))"
    and pos: "0 < n" and cap: "indent_weight l \<le> n" and parse: "bc_chain [] False False (0,l) = (os,t,z)"
  shows "derives n (pull_opening inp scr token enc dec) (mount enc s (chain_at [] [] None)) []
       (mount enc (s(inp := map embed (tokens_of_lines ls))) (opening_store os t z))"
proof -
  let ?s = "mount enc s (chain_at [] [] None)"
  let ?r = "s(inp := map embed (tokens_of_lines ls))"
  have size: "length l \<le> n" by (rule order_trans[OF indent_weight_length cap])
  have line: "derives n (read_line (Inr inp) (Inr scr) (Inl ChLine) token (enc \<circ> CChar)) ?s []
      (?s(Inr inp := map embed (tokens_of_lines ls), Inl ChLine := map (enc \<circ> CChar) l @ ?s (Inl ChLine)))"
    by (rule read_line_derives_lines[where tok=embed]) (use tok dis src empty size in \<open>simp_all add: mount_def\<close>)
  have eq: "?s(Inr inp := map embed (tokens_of_lines ls), Inl ChLine := map (enc \<circ> CChar) l @ ?s (Inl ChLine)) =
      mount enc ?r (chain_at l [] None)"
    by (rule ext) (auto simp: mount_def chain_at_def split: sum.splits chain_lane.splits)
  show ?thesis unfolding pull_opening_def by (rule derives_seq0[OF line[unfolded eq]], rule mount_derives)
    (rule inv, rule read_opening_derives[OF pos cap parse])
qed

lemma normalized_opening_budget:
  assumes "normalize xs = l # ls"
  shows "indent_weight l \<le> 4 * length xs" "length (tokens_of_lines (l # ls)) \<le> length xs + 1"
proof -
  have len: "length l \<le> length xs" by (rule normalize_line_length) (simp add: assms)
  show "indent_weight l \<le> 4 * length xs" using len indent_weight_linear[of l] by simp
  show "length (tokens_of_lines (l # ls)) \<le> length xs + 1" using normalize_tokens_length[of xs] assms
    by (simp add: line_tokens_normalize)
qed

end
