theory Dispatch
  imports Invariant
begin

context inline_room
begin

lemma right_empty:
  assumes inv: "held (cvi_rbr # xs) acc [] ws zs"
  shows "arrives i_right (i_live (cvi_rbr # xs) q archive ws zs)
    (cvi_step rs q (cvi_rbr # xs) acc [])"
proof -
  obtain w where z: "zs = b_word w"
    using inv unfolding held_def by (auto elim: grouped.cases)
  have cap: "length w \<le> n" using held_sizes(3)[OF inv] z by simp
  have split: "derives n (use_b b_split) (i_live (cvi_rbr # xs) q archive ws zs) []
      (i_at (cvi_rbr # xs) q archive ws [] w)"
    using use_b_derives[OF b_split_derives[of "[]" w n]] cap z by simp
  have join: "derives n (use_b b_join) (i_at (cvi_rbr # xs) q archive ws [] w) []
      (i_live (cvi_rbr # xs) q archive ws zs)"
    using use_b_derives[OF b_join_derives[of "[]" w n]] cap z by simp
  obtain ps p rest where lex: "cvi_lex q (cvi_rbr # xs) = (ps,p,rest)"
    by (cases "cvi_lex q (cvi_rbr # xs)") auto
  have ord: "arrives i_ordinary (i_live (cvi_rbr # xs) q archive ws zs)
      (cvi_step rs q (cvi_rbr # xs) acc [])"
    using ordinary_step[OF inv lex] by (simp add: cvi_step_def cvi_defs lex[simplified cvi_defs])
  have joined: "arrives (use_b b_join ;; i_ordinary) (i_at (cvi_rbr # xs) q archive ws [] w)
      (cvi_step rs q (cvi_rbr # xs) acc [])"
    by (rule before_arrival[OF join ord])
  show ?thesis unfolding i_right_def
  proof (rule before_arrival[OF split], rule observe_arrival)
    show "arrives ((\<lambda>v. case v i_acc of Some (IStack (BO img act)) \<Rightarrow> i_close img act
        | _ \<Rightarrow> use_b b_join ;; i_ordinary) (peek (i_at (cvi_rbr # xs) q archive ws [] w)))
        (i_at (cvi_rbr # xs) q archive ws [] w) (cvi_step rs q (cvi_rbr # xs) acc [])"
      using joined by (simp add: peek_def i_full_def)
  qed
qed

lemma dispatch_step:
  assumes matched: "\<And>after acc b st ws zs q. held (cvi_rbr # after) acc (b # st) ws zs \<Longrightarrow>
    arrives i_right (i_live (cvi_rbr # after) q archive ws zs) (cvi_close rs after b acc st)"
    and inv: "held (c # xs) acc st ws zs"
  shows "arrives i_step (i_live (c # xs) q archive ws zs) (cvi_step rs q (c # xs) acc st)"
proof -
  let ?s = "i_live (c # xs) q archive ws zs"
  let ?cfg = "cvi_step rs q (c # xs) acc st"
  have cap: "length (?s i_src) \<le> n" using held_sizes(1)[OF inv] by simp
  have pick: "arrives (i_pick (take 2 (?s i_src))) ?s ?cfg"
  proof (cases "c = cvi_lbr")
    case True
    have r: "arrives (i_begin False) ?s (Some cvi_lbr,xs,[],Bracket False True xs acc#st)"
      using begin_step[of "[c]" xs acc st ws zs False q] inv by simp
    show ?thesis using r True by (simp add: cvi_step_def cvi_lbr_def)
  next
    case False
    show ?thesis
    proof (cases "c = cvi_bang \<and> cvi_head xs = Some cvi_lbr")
      case True
      then obtain ys where xs: "xs = cvi_lbr # ys" by (cases xs) (auto simp: cvi_head_def)
      have r: "arrives (i_begin True) ?s (Some cvi_lbr,ys,[],Bracket True True ys acc#st)"
        using begin_step[of "[c,cvi_lbr]" ys acc st ws zs True q] inv xs by simp
      show ?thesis using r True False xs by (simp add: cvi_step_def cvi_defs cvi_head_def)
    next
      case False2: False
      show ?thesis
      proof (cases "c = cvi_rbr")
        case True
        show ?thesis
        proof (cases st)
          case Nil
          show ?thesis using right_empty[of xs acc ws zs q] inv True Nil False False2
            by (simp add: cvi_rbr_def)
        next
          case (Cons b bs)
          show ?thesis using matched[of xs acc b bs ws zs q] inv True Cons False False2
            by (simp add: cvi_step_def cvi_defs cvi_head_def)
        qed
      next
        case False3: False
        obtain ps p rest where lex: "cvi_lex q (c # xs) = (ps,p,rest)"
          by (cases "cvi_lex q (c # xs)") auto
        have r: "arrives i_ordinary ?s (p,rest,rev ps @ acc,st)" by (rule ordinary_step[OF inv lex])
        show ?thesis using r False False2 False3 lex
          by (cases xs) (auto simp: cvi_step_def cvi_head_def cvi_defs)
      qed
    qed
  qed
  show ?thesis unfolding i_step_def arrives_def
    using pick cap unfolding arrives_def by (blast intro: window_derives)
qed

end
end