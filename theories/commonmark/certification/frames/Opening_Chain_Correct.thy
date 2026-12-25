theory Opening_Chain_Correct
  imports CommonMark_Grammar.Opening_Chain Chain_Columns CommonMark_Cuts.Block_Budget
begin

section \<open>One chain iteration\<close>

fun open_view :: "bc_open \<Rightarrow> open_symbol" where
  "open_view BOQuote = QuoteOpen"
| "open_view (BOItem (BKBullet m) _ a) = numbered False m 0 a"
| "open_view (BOItem (BKOrdered m) s a) = numbered True m (case s of None \<Rightarrow> 0 | Some v \<Rightarrow> v) a"

lemma open_digits:
  assumes "v < 10 ^ 9" "a \<le> 17"
  shows "point (scalar_of (v div 32768)) * 32768 + point (scalar_of (v mod 32768)) = v"
    "point (scalar_of a) = a"
proof -
  have small: "v div 32768 < 55296" "v mod 32768 < 55296" "a < 55296"
    using assms(1) apply (simp add: div_less_iff_less_mult; linarith)
     apply (rule less_trans[of _ 32768], simp, simp)
    using assms(2) by linarith
  show "point (scalar_of (v div 32768)) * 32768 + point (scalar_of (v mod 32768)) = v"
    "point (scalar_of a) = a" by (simp_all only: point_scalar_of_small[OF small(1)]
      point_scalar_of_small[OF small(2)] point_scalar_of_small[OF small(3)] div_mult_mod_eq)
qed

lemma chain_quote_step:
  assumes cap: "indent_weight xs \<le> n" "length os < n"
    and q: "bc_quote (col,xs) = Some (c,ys)"
  shows "derives n (chain_turn (col mod 4) ip it) (chain_at xs os None) []
    (chain_at ys (QuoteOpen # os) (Some (seeking c False False ys)))"
proof -
  let ?s = "chain_at xs os None"
  have size: "length (?s ChLine) \<le> n" using cap indent_weight_length[of xs] by simp
  obtain a sp where info: "quote_info col xs = Some (a,sp)" and ind: "a = bc_ind (col,xs)"
    using quote_info_bc[of col xs] q by simp
  have obs: "observes n (quote_probe ChLine chain_char col) ?s (Some (a,sp))"
    using quote_probe_observes[where s="?s" and i=ChLine and dec=chain_char and enc=CChar and xs=xs and col=col,
      OF size chain_char.simps(1) chain_at_simps(1)] by (simp only: info)
  have entry: "derives n (enter_quote ChLine CChar chain_char col a) ?s [] (chain_at ys os None)"
    using enter_quote_bc_derives[where s="?s" and i=ChLine and dec=chain_char and enc=CChar,
      OF chain_char.simps(1) chain_at_simps(1) cap(1) q] by (simp only: chain_change snd_conv ind)
  show ?thesis unfolding chain_turn_def quote_probe_mod
    apply (rule observes_derives[OF obs])
    apply (simp only: option.case quote_turn_def fst_conv snd_conv enter_quote_mod)
    apply (rule derives_seq0[OF entry], rule record_open_derives[OF cap(2)])
    by (simp only: quote_col[OF info q] add.assoc mod_add_left_eq)
qed

lemma chain_item_step:
  assumes cap: "indent_weight xs \<le> n" "length os < n"
    and q: "bc_quote (col,xs) = None" and item: "bc_item ip (col,xs) = Some (key,st,need,c,ys)"
  shows "derives n (chain_turn (col mod 4) ip it) (chain_at xs os None) []
    (chain_at ys (open_view (BOItem key st need) # os) (Some (seeking c False False ys)))"
proof -
  let ?s = "chain_at xs os None"
  have size: "length (?s ChLine) \<le> n" using cap indent_weight_length[of xs] by simp
  obtain ord m v w a b where h: "item_decision col ip xs = Some (ord,m,v,w,a,b)"
    and view: "inflate_item col xs (ord,m,v,w,a,b) = (key,st,need,c,ys)"
    using item_agrees[of col xs ip] item by (cases "item_decision col ip xs"; auto split: prod.splits)
  have name: "open_view (BOItem key st need) = numbered ord m v (a + (w+b))"
  proof (cases ord)
    case True then show ?thesis using view by auto
  next
    case False
    have zero: "v = 0" using h False unfolding item_decision_def marker_decision_def pad_view_def
      by (auto simp: marker_result_agrees marker_view_def split: if_splits option.splits prod.splits bc_key.splits)
    with False view show ?thesis by auto
  qed
  have obs: "observes n (item_probe ChLine ChAux ChBlanks chain_char col ip) ?s (Some (ord,m,v,w,a,b))"
    unfolding h[symmetric] by (rule item_observes[where enc=CChar]) (simp_all add: size cap indent_weight_length[of xs] order_trans[OF indent_weight_length cap(1)])
  have rest: "snd (bc_skip b (col+a+w,drop w (dropWhile horizontal xs))) = ys" using view by simp
  have entry: "derives n (enter_item ChLine CChar chain_char col (ord,m,v,w,a,b)) ?s [] (chain_at ys os None)"
    using enter_item_derives[where s="?s" and i=ChLine and dec=chain_char and enc=CChar,
      OF chain_char.simps(1) chain_at_simps(1) cap(1) h] by (simp only: chain_change rest)
  show ?thesis unfolding chain_turn_def quote_probe_mod name
    apply (rule quote_probe_bc_rejected[where enc=CChar and xs=xs, OF _ _ _ q])
       apply (rule size)
      apply simp
     apply simp
    apply (simp only: option.case try_list_def item_probe_mod)
    apply (rule observes_derives[OF obs])
    apply (simp only: option.case item_turn_def prod.case enter_item_mod)
    apply (rule derives_seq0[OF entry], rule record_open_derives[OF cap(2)])
    by (simp add: item_col[OF h item] mod_add_left_eq)
qed

lemma chain_decide_step:
  assumes cap: "indent_weight xs \<le> n" and pos: "0 < n"
    and q: "bc_quote (col,xs) = None" and item: "bc_item ip (col,xs) = None"
  shows "derives n (chain_turn (col mod 4) ip it) (chain_at xs os None) []
    (chain_at xs os (Some (decided col (leaf_view (final_leaf it (col,xs))))))"
proof -
  let ?s = "chain_at xs os None"
  have size: "length (?s ChLine) \<le> n" using cap indent_weight_length[of xs] by simp
  have no: "item_decision col ip xs = None" using item_agrees[of col xs ip] item by simp
  have obs: "observes n (item_probe ChLine ChAux ChBlanks chain_char col ip) ?s None"
    using item_observes[where i=ChLine and j=ChAux and b=ChBlanks and dec=chain_char and enc=CChar and s="?s"
      and n=n and xs=xs and col=col and ip=ip] by (simp only: no; simp add: order_trans[OF indent_weight_length cap])
  have final: "observes n (leaf_probe ChLine ChAux ChTag ChBlanks CTag chain_tag chain_char col it) ?s
      (leaf_view (final_leaf it (col,xs)))"
    by (rule leaf_observes[where enc=CChar]) (simp_all add: pos order_trans[OF indent_weight_length cap])
  show ?thesis unfolding chain_turn_def quote_probe_mod
    apply (rule quote_probe_bc_rejected[where enc=CChar and xs=xs, OF _ _ _ q])
       apply (rule size)
      apply simp
     apply simp
    apply (simp only: option.case try_list_def item_probe_mod)
    apply (rule observes_derives[OF obs])
    apply (simp only: option.case decide_leaf_def leaf_probe_mod)
    by (rule observes_derives[OF final], simp only: decided_mod set_reg_derives[OF pos])
qed
section \<open>Whole-chain simulation\<close>

text \<open>The stack grows only on the two branches that consume a nonblank
  marker. The sum of its height and the number of nonblank scalars left
  never grows. Indentation expansion has its own invariant on the line
  track. The leaf marker and the current source are returned separately.\<close>

lemma chain_without_start:
  assumes "bc_quote (col,xs) = None" "bc_item ip (col,xs) = None"
  shows "bc_chain acc ip it (col,xs) = (acc,final_leaf it (col,xs),(col,xs))"
  by (subst bc_chain.simps) (simp add: assms final_leaf_def split: option.splits)

lemma chain_empty:
  "bc_chain acc ip it (col,[]) = (acc,BTNone,(col,[]))"
proof -
  have q: "bc_quote (col,[]) = None" by (simp add: bc_quote_def bc_rest_def)
  have m: "bc_item ip (col,[]) = None" by (simp add: bc_item_def bc_marker_def bc_rest_def)
  have a: "html_start [] = None" by (simp add: html_start_def hx_c1_def hx_c2_def hx_c3_def
    hx_c4_def hx_c5_def hx_c6_def hx_c7_def hx_open_def hx_close_def hx_prefix_def ascii_def)
  show ?thesis by (simp only: chain_without_start[OF q m])
    (simp add: final_leaf_def bc_term_def bc_ind_def bc_rest_def bc_blank_def bc_atx_def bc_fence_open_def a bc_thematic_def)
qed

lemma chain_loop_agrees:
  assumes pos: "0 < n" and cap: "indent_weight xs \<le> n" and bound: "length acc + bc_weight xs \<le> n"
      and found: "bc_chain acc ip it (col,xs) = (os,t,c',ys)"
  shows "derives n chain_loop (chain_at xs (map open_view acc) (Some (seeking col ip it xs))) []
      (chain_at ys (map open_view os) (Some (decided c' (leaf_view t))))"
  using cap bound found
proof (induction "bc_weight xs" arbitrary: xs acc ip it col rule: less_induct)
  case less
  show ?case
  proof (cases "xs = []")
    case True
    have e: "acc = os \<and> t = BTNone \<and> col = c' \<and> ys = []"
      using less.prems(3) by (simp only: True chain_empty prod.inject; auto)
    with True show ?thesis by (simp add: seeking_def chain_finished[where tag=EmptyLine, unfolded decided_empty])
  next
    case ne: False
    show ?thesis
    proof (cases "bc_quote (col,xs)")
      case (Some l)
      obtain c zs where l: "l = (c,zs)" by (cases l)
      note q = Some[unfolded l]
      have dec: "bc_weight zs < bc_weight xs" using bc_quote_len[OF q] by simp
      have weigh: "indent_weight zs \<le> n" using bc_quote_capacity[OF q] less.prems(1)
        by (simp only: source_capacity_def indent_weight_def snd_conv; simp)
      have room: "length (map open_view acc) < n" using dec less.prems(2) by simp
      have next_cap: "length (BOQuote # acc) + bc_weight zs \<le> n" using dec less.prems(2) by simp
      have rec: "bc_chain (BOQuote # acc) False False (c,zs) = (os,t,c',ys)"
        using less.prems(3) by (subst (asm) bc_chain.simps) (simp add: q)
      show ?thesis by (rule chain_more[OF ne chain_quote_step[OF less.prems(1) room q] _
          less.hyps[OF dec weigh next_cap rec, unfolded list.map open_view.simps]]) simp
    next
      case q: None
      show ?thesis
      proof (cases "bc_item ip (col,xs)")
        case (Some m)
        obtain key st need c zs where m: "m = (key,st,need,c,zs)" by (cases m)
        note h = Some[unfolded m]
        let ?a = "BOItem key st need # acc"
        have dec: "bc_weight zs < bc_weight xs" using bc_item_len[OF h] by simp
        have weigh: "indent_weight zs \<le> n" using bc_item_capacity[OF h] less.prems(1)
          by (simp only: source_capacity_def indent_weight_def snd_conv; simp)
        have room: "length (map open_view acc) < n" using dec less.prems(2) by simp
        have next_cap: "length ?a + bc_weight zs \<le> n" using dec less.prems(2) by simp
        have rec: "bc_chain ?a False False (c,zs) = (os,t,c',ys)"
          using less.prems(3) by (subst (asm) bc_chain.simps) (simp add: q h)
        show ?thesis by (rule chain_more[OF ne chain_item_step[OF less.prems(1) room q h] _
          less.hyps[OF dec weigh next_cap rec, unfolded list.map]]) simp
      next
        case None
        have eq: "(acc,final_leaf it (col,xs),(col,xs)) = (os,t,c',ys)"
          using less.prems(3) by (simp only: chain_without_start[OF q None])
        have rest: "derives n chain_loop (chain_at xs (map open_view acc) (Some (decided col (leaf_view (final_leaf it (col,xs)))))) []
            (chain_at ys (map open_view os) (Some (decided c' (leaf_view t))))"
          using eq by (auto intro: chain_finished)
        show ?thesis by (rule chain_more[OF ne chain_decide_step[OF less.prems(1) pos q None] _ rest])
          (simp add: peek_def decided_def)
      qed
    qed
  qed
qed

theorem scan_chain_derives:
  assumes pos: "0 < n" and cap: "indent_weight xs \<le> n"
      and parse: "bc_chain [] ip it (col,xs) = (os,t,c',ys)"
  shows "derives n (scan_chain col ip it) (chain_at xs [] None) []
    (chain_at ys (map open_view os) (Some (decided c' (leaf_view t))))"
proof -
  have bound: "length ([] :: bc_open list) + bc_weight xs \<le> n"
    by (simp only: list.size add_0 bc_weight_def,
        rule order_trans[OF length_filter_le order_trans[OF indent_weight_length cap]])
  show ?thesis unfolding scan_chain_def by (rule derives_seq0[OF seek_derives[OF pos]])
    (rule chain_loop_agrees[OF pos cap bound parse, unfolded list.map])
qed

end
