theory Inline_Dispatch
  imports Inline_Invariant Inline_Moves
begin

context inline_room
begin

lemma right_empty:
  assumes inv: "held (cvi_rbr # xs) acc [] ws zs"
  shows "arrives i_right (i_live (cvi_rbr # xs) q archive ws zs)
    (cvi_plain q (cvi_rbr # xs) acc [])"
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
      (cvi_plain q (cvi_rbr # xs) acc [])"
    using ordinary_step[OF inv lex] by (simp add: cvi_plain_def lex)
  have joined: "arrives (use_b b_join ;; i_ordinary) (i_at (cvi_rbr # xs) q archive ws [] w)
      (cvi_plain q (cvi_rbr # xs) acc [])"
    by (rule before_arrival[OF join ord])
  show ?thesis unfolding i_right_def
  proof (rule before_arrival[OF split], rule observe_arrival)
    show "arrives ((\<lambda>v. case v i_acc of Some (IStack (BO img act)) \<Rightarrow> i_close img act
        | _ \<Rightarrow> use_b b_join ;; i_ordinary) (peek (i_at (cvi_rbr # xs) q archive ws [] w)))
        (i_at (cvi_rbr # xs) q archive ws [] w) (cvi_plain q (cvi_rbr # xs) acc [])"
      using joined by (simp add: peek_def i_full_def)
  qed
qed

lemma dispatch_step:
  assumes matched: "\<And>after acc b st ws zs q. held (cvi_rbr # after) acc (b # st) ws zs \<Longrightarrow>
    arrives i_right (i_live (cvi_rbr # after) q archive ws zs) (cvi_close rs after b acc st)"
    and inv: "held (c # xs) acc st ws zs"
  shows "\<exists>cfg. cvi_move rs q (c # xs) acc st cfg \<and>
    arrives i_step (i_live (c # xs) q archive ws zs) cfg"
proof -
  let ?s = "i_live (c # xs) q archive ws zs"
  have cap: "length (?s i_src) \<le> n" using held_sizes(1)[OF inv] by simp
  have src: "take 2 (?s i_src) = map ISrc (take 2 (c # xs))" by (simp add: i_full_def take_map)
  have alt: "i_pick (take 2 (?s i_src)) = i_alt (cvi_tag (c # xs))"
    by (simp only: src i_pick_def cvi_tag_def)
  have pick: "\<exists>cfg. cvi_move rs q (c # xs) acc st cfg \<and>
      arrives (i_pick (take 2 (?s i_src))) ?s cfg"
  proof (cases "cvi_tag (c # xs)")
    case TagNone
    then show ?thesis by (simp add: cvi_tag_Cons split: if_splits)
  next
    case (TagOpen img)
    show ?thesis
    proof (cases img)
      case False
      have e: "i_pick (take 2 (?s i_src)) = i_begin False"
        by (simp only: alt TagOpen False i_alt_def i_tag.case)
      from TagOpen False have c: "c = cvi_lbr" by (auto simp: cvi_tag_Cons split: if_splits)
      have r: "arrives (i_begin False) ?s (Some cvi_lbr,xs,[],Bracket False True xs acc#st)"
        using begin_step[of "[c]" xs acc st ws zs False q] inv by simp
      have mv: "cvi_move rs q (c # xs) acc st (Some cvi_lbr,xs,[],Bracket False True xs acc#st)"
        unfolding c by (simp add: cvi_move_lbr)
      show ?thesis unfolding e using mv r by blast
    next
      case True
      have e: "i_pick (take 2 (?s i_src)) = i_begin True"
        by (simp only: alt TagOpen True i_alt_def i_tag.case)
      from TagOpen True have c: "c = cvi_bang" and h: "cvi_head xs = Some cvi_lbr"
        by (auto simp: cvi_tag_Cons split: if_splits)
      then obtain ys where xs: "xs = cvi_lbr # ys" by (cases xs) (auto simp: cvi_head_def)
      have r: "arrives (i_begin True) ?s (Some cvi_lbr,ys,[],Bracket True True ys acc#st)"
        using begin_step[of "[c,cvi_lbr]" ys acc st ws zs True q] inv xs by simp
      have h': "cvi_head (cvi_lbr # ys) = Some cvi_lbr" by (simp add: cvi_head_def)
      have mv: "cvi_move rs q (c # xs) acc st (Some cvi_lbr,ys,[],Bracket True True ys acc#st)"
        unfolding c xs by (rule iffD2[OF cvi_move_bang[OF h']]) simp
      show ?thesis unfolding e using mv r by blast
    qed
  next
    case TagClose
    have e: "i_pick (take 2 (?s i_src)) = i_right" by (simp only: alt TagClose i_alt_def i_tag.case)
    from TagClose have c: "c = cvi_rbr" by (auto simp: cvi_tag_Cons split: if_splits)
    show ?thesis
    proof (cases st)
      case Nil
      have h: "held (cvi_rbr # xs) acc [] ws zs" by (rule inv[unfolded c Nil])
      have r: "arrives i_right (i_live (cvi_rbr # xs) q archive ws zs)
          (cvi_plain q (cvi_rbr # xs) acc [])" by (rule right_empty[OF h])
      have mv: "cvi_move rs q (c # xs) acc st (cvi_plain q (cvi_rbr # xs) acc [])"
        unfolding c Nil by (simp add: cvi_move_rbr_Nil)
      show ?thesis unfolding e using mv r unfolding c by blast
    next
      case (Cons b bs)
      have h: "held (cvi_rbr # xs) acc (b # bs) ws zs" by (rule inv[unfolded c Cons])
      have r: "arrives i_right (i_live (cvi_rbr # xs) q archive ws zs) (cvi_close rs xs b acc bs)"
        by (rule matched[OF h])
      have mv: "cvi_move rs q (c # xs) acc st (cvi_close rs xs b acc bs)"
        unfolding c Cons by (simp add: cvi_move_rbr_Cons)
      show ?thesis unfolding e using mv r unfolding c by blast
    qed
  next
    case TagPlain
    have e: "i_pick (take 2 (?s i_src)) = i_ordinary" by (simp only: alt TagPlain i_alt_def i_tag.case)
    from TagPlain have nl: "c \<noteq> cvi_lbr" and nb: "\<not> (c = cvi_bang \<and> cvi_head xs = Some cvi_lbr)"
      and nr: "c \<noteq> cvi_rbr" by (auto simp: cvi_tag_Cons split: if_splits)
    have nr': "\<not> (c = cvi_rbr \<and> st \<noteq> [])" using nr by simp
    obtain ps p rest where lex: "cvi_lex q (c # xs) = (ps,p,rest)"
      by (cases "cvi_lex q (c # xs)") auto
    have r: "arrives i_ordinary ?s (p,rest,rev ps @ acc,st)" by (rule ordinary_step[OF inv lex])
    have mv: "cvi_move rs q (c # xs) acc st (p,rest,rev ps @ acc,st)"
      by (rule iffD2[OF cvi_move_plain[OF nl nb nr']]) (simp add: cvi_plain_def lex)
    show ?thesis unfolding e using mv r by blast
  qed
  then obtain cfg where mv: "cvi_move rs q (c # xs) acc st cfg"
    and pk: "arrives (i_pick (take 2 (?s i_src))) ?s cfg" by blast
  obtain u where pk': "derives n (i_pick (take 2 (?s i_src))) ?s [] u" and post: "i_post cfg u"
    using pk unfolding arrives_def by blast
  have step: "arrives i_step ?s cfg"
    unfolding i_step_def arrives_def by (rule exI, rule conjI[OF window_derives[where k=i_pick and m=2, OF cap pk'] post])
  show ?thesis by (rule exI, rule conjI[OF mv step])
qed

end

end
