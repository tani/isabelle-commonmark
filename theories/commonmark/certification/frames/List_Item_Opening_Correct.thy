theory List_Item_Opening_Correct
  imports CommonMark_Grammar.List_Item_Opening List_Marker_Correct Thematic_Break_Correct Indentation_Correct
begin

section \<open>List decisions and source remainders\<close>

definition pad_view :: "nat \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> scalar \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> source \<Rightarrow> item_head option" where
  "pad_view col ip ord mark start w a r =
    (if ip \<and> (bc_blank r \<or> (ord \<and> start \<noteq> 1)) then None
     else Some (ord,mark,start,w,a,
         if bc_blank r \<or> 5 \<le> bc_lead (col + a + w) r then 1 else bc_lead (col + a + w) r))"

definition marker_decision :: "nat \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> source \<Rightarrow> item_head option" where
  "marker_decision col ip a r = (case marker_result r of None \<Rightarrow> None
     | Some (ord,mark,start,w,follow) \<Rightarrow>
       if follow then pad_view col ip ord mark start w a (drop w r) else None)"

definition item_decision :: "nat \<Rightarrow> bool \<Rightarrow> source \<Rightarrow> item_head option" where
  "item_decision col ip xs = (if bc_lead col xs \<le> 3 \<and> \<not> bc_thematic (dropWhile horizontal xs)
      then marker_decision col ip (bc_lead col xs) (dropWhile horizontal xs) else None)"

lemma lead_obs:
  assumes "length (s i) \<le> n" "\<And>x. dec (enc x) = x" "s i = map enc xs"
  shows "observes n (indent_probe i dec col m) s (min m (bc_lead col xs))"
  by (rule observesI, rule indent_probe_bc_lead_derives[where i=i and s=s, OF assms], assumption)

lemma blank_obs:
  assumes "i \<noteq> j" "s j = []" "length (s i) \<le> n" "\<And>x. dec (enc x) = x" "s i = map enc xs"
  shows "observes n (all_probe i j (\<lambda>x. horizontal (dec x))) s (bc_blank xs)"
  by (rule observesI, rule all_probe_derives[OF assms(1-3)])
     (simp add: assms(4,5) list_all_iff bc_blank_def)

lemma padding_obs:
  assumes "i \<noteq> j" "s j = []" "length (s i) \<le> n" "\<And>x. dec (enc x) = x" "s i = map enc r"
  shows "observes n (item_padding i j dec col ip ord mark start w a) s (pad_view col ip ord mark start w a r)"
proof -
  have pad: "(if b \<or> 5 \<le> min 5 z then 1 else min 5 z) = (if b \<or> 5 \<le> z then 1 else z)" for b and z :: nat
    by (auto simp: min_def)
  show ?thesis unfolding item_padding_def pad_view_def
    apply (rule ask_then_observes[OF blank_obs[OF assms]])
    apply (cases "ip \<and> (bc_blank r \<or> ord \<and> start \<noteq> 1)")
     apply (simp only: if_True immediate simp_thms)
    apply (simp only: if_False)
    by (rule ask_then_observes[OF lead_obs[where i=i and s=s, OF assms(3-5)]]) (simp only: pad immediate)
qed

lemma marker_obs:
  assumes ij: "i \<noteq> j" and empty: "s j = []" and cap: "length (s i) \<le> n"
    and inv: "\<And>x. dec (enc x) = x" and src: "s i = map enc r"
  shows "observes n (item_marker i j dec col ip a) s (marker_decision col ip a r)"
proof -
  have mark: "observes n (marker_probe i dec) s (marker_result r)"
    by (rule observesI, rule marker_probe_derives[where i=i and s=s, OF cap src inv]) (simp only: marker_result_take)
  have suffix: "observes n (offset_probe i w (item_padding i j dec col ip ord c start w a)) s
      (pad_view col ip ord c start w a (drop w r))" for w ord c start
    apply (rule offset_observes[where i=i and s=s, OF cap])
    apply (rule padding_obs[where enc=enc])
        apply (rule ij)
       using ij empty apply simp
      using cap apply simp
     apply (rule inv)
    by (simp add: src drop_map)
  show ?thesis unfolding item_marker_def marker_decision_def
    by (rule ask_then_observes[OF mark])
       (cases "marker_result r"; simp add: immediate suffix split: prod.splits if_splits)
qed

lemma cap_four_observes:
  fixes a :: nat
  assumes "observes n q s (min 4 a)"
    and "observes n (f a) s (if th then None else d a)"
  shows "observes n (ask_then q (\<lambda>b. if b = 4 then answer None else f b)) s
    (if a \<le> 3 \<and> \<not> th then d a else None)"
  apply (rule ask_then_observes[OF assms(1)])
  using assms(2) by (cases th; auto simp: min_def immediate split: if_splits; linarith)

lemma item_observes:
  assumes dis: "distinct [i,j,b]" and empty: "s j = []" "s b = []" and cap: "length (s i) \<le> n"
    and inv: "\<And>x. dec (enc x) = x" and src: "s i = map enc xs"
  shows "observes n (item_probe i j b dec col ip) s (item_decision col ip xs)"
proof -
  let ?p = "\<lambda>x. horizontal (dec x)"
  let ?r = "dropWhile horizontal xs"
  let ?t = "s(i := dropWhile ?p (s i), b := rev (takeWhile ?p (s i)))"
  have ij: "i \<noteq> j" and ib: "i \<noteq> b" and jb: "?t j = []" using dis empty by auto
  have inp: "?t i = map enc ?r" using ib src by (simp add: dropWhile_map inv comp_def)
  have room: "length (?t i) \<le> n" using cap ib length_dropWhile_le[of ?p "s i"] by simp
  have them: "observes n (thematic_probe i j dec) ?t (bc_thematic ?r)"
    by (rule observesI, rule thematic_probe_agrees[OF ij jb inp room inv], assumption)
  have main: "observes n (ask_then (thematic_probe i j dec)
      (\<lambda>th. if th then answer None else item_marker i j dec col ip a)) ?t
      (if bc_thematic ?r then None else marker_decision col ip a ?r)" for a
    by (rule ask_then_observes[OF them])
       (cases "bc_thematic ?r"; simp only: if_True if_False immediate marker_obs[OF ij jb room inv inp])
  show ?thesis unfolding item_probe_def item_decision_def
    by (rule cap_four_observes[where d="\<lambda>a. marker_decision col ip a ?r"],
        rule lead_obs[where i=i and s=s, OF cap inv src],
        rule past_run_observes[OF ib empty(2) cap main])
qed
lemma marker_exact:
  assumes "bc_marker r = Some (key,st,w,z)"
  shows "z = drop w r \<and> w \<le> length r \<and>
    (case key of BKBullet _ \<Rightarrow> st = None | BKOrdered _ \<Rightarrow> st \<noteq> None)"
proof (cases r)
  case Nil with assms show ?thesis by (simp add: bc_marker_def)
next
  case (Cons c cs)
  show ?thesis
  proof (cases "point c = 45 \<or> point c = 43 \<or> point c = 42")
    case True then show ?thesis using assms Cons by (auto simp: bc_marker_def)
  next
    case False
    let ?m = "length (takeWhile ascii_digit r)"
    obtain d where facts: "drop ?m r = d # z" "w = Suc ?m" "key = BKOrdered d" "st \<noteq> None"
      using False assms Cons by (auto simp: bc_marker_def Let_def split: list.splits if_splits)
    then have short: "?m < length r" by (metis drop_eq_Nil leI list.distinct(1))
    show ?thesis by (simp add: facts drop_Suc tl_drop[symmetric]; use short in linarith)
  qed
qed

fun inflate_item :: "nat \<Rightarrow> source \<Rightarrow> item_head \<Rightarrow> (bc_key \<times> nat option \<times> nat \<times> bc_ln)" where
  "inflate_item col xs (ord,c,v,w,a,b) =
    ((if ord then BKOrdered c else BKBullet c), (if ord then Some v else None), a + (w + b),
      bc_skip b (col + a + w, drop w (dropWhile horizontal xs)))"

lemma item_agrees:
  "map_option (inflate_item col xs) (item_decision col ip xs) = bc_item ip (col,xs)"
proof (cases "bc_lead col xs \<le> 3 \<and> \<not> bc_thematic (dropWhile horizontal xs)")
  case False then show ?thesis by (simp only: item_decision_def bc_item_def bc_ind_def bc_rest_def fst_conv snd_conv if_False option.map)
next
  case True
  let ?r = "dropWhile horizontal xs"
  show ?thesis
  proof (cases "bc_marker ?r")
    case None with True show ?thesis by (simp add: item_decision_def marker_decision_def marker_result_agrees
        marker_view_def bc_item_def bc_ind_def bc_rest_def)
  next
    case (Some m)
    obtain key st w z where m: "m = (key,st,w,z)" by (cases m)
    note h = marker_exact[OF Some[unfolded m]]
    have z: "drop w ?r = z" using h by simp
    have st: "(case key of BKBullet _ \<Rightarrow> st = None | BKOrdered _ \<Rightarrow> st \<noteq> None)" using h by blast
    show ?thesis
      apply (simp only: item_decision_def bc_item_def bc_ind_def bc_rest_def fst_conv snd_conv True if_True
        marker_decision_def marker_result_agrees Some m marker_view_def option.case prod.case Let_def z)
      using st by (cases key; cases st; simp only: bc_key.case option.case option.distinct
        prod.case simp_thms if_True if_False pad_view_def z if_distrib[where f="map_option (inflate_item col xs)"]
        option.map inflate_item.simps; auto simp only: option.inject add_diff_cancel_left' split: if_splits)
  qed
qed

lemma item_finite:
  assumes "item_decision col ip xs = Some (ord,c,v,w,a,b)"
  shows "v < 10 ^ 9 \<and> 0 < w \<and> w \<le> 10 \<and> w \<le> length (dropWhile horizontal xs) \<and>
      a \<le> 3 \<and> b \<le> 4 \<and> a + (w + b) \<le> 17"
proof -
  obtain follow where m: "marker_result (dropWhile horizontal xs) = Some (ord,c,v,w,follow)"
    and ab: "a \<le> 3" "b \<le> 4"
    using assms unfolding item_decision_def marker_decision_def pad_view_def
    by (auto split: option.splits prod.splits if_splits; linarith)
  have len: "w \<le> length (dropWhile horizontal xs)" using m[unfolded marker_result_agrees]
    by (auto simp: marker_view_def split: option.splits prod.splits bc_key.splits dest: marker_exact)
  show ?thesis using ab marker_start_bound[OF m] marker_width[OF m] len by auto
qed
lemma indent_suffix:
  "indent_weight (drop w (dropWhile p xs)) \<le> indent_weight xs"
proof -
  have le: "indent_weight ys \<le> indent_weight (zs @ ys)" for zs ys
    by (simp add: indent_weight_def)
  have "indent_weight (drop w (dropWhile p xs)) \<le> indent_weight (dropWhile p xs)"
    using le[of "drop w (dropWhile p xs)" "take w (dropWhile p xs)"] by simp
  also have "... \<le> indent_weight xs" using le[of "dropWhile p xs" "takeWhile p xs"] by simp
  finally show ?thesis .
qed

lemma enter_item_derives:
  assumes inv: "\<And>x. dec (enc x) = x" and src: "s i = map enc xs" and room: "indent_weight xs \<le> n"
    and dec: "item_decision col ip xs = Some (ord,c,v,w,a,b)"
  shows "derives n (enter_item i enc dec col (ord,c,v,w,a,b)) s []
    (s(i := map enc (snd (bc_skip b (col + a + w, drop w (dropWhile horizontal xs))))))"
proof -
  let ?r = "dropWhile horizontal xs"
  let ?z = "drop w ?r"
  have start: "derives n (toss_while i (\<lambda>x. horizontal (dec x))) s [] (s(i := map enc ?r))"
    using toss_while_derives[of n i "\<lambda>x. horizontal (dec x)" s] by (simp only: src dropWhile_map comp_def inv)
  have len: "w \<le> length ?r" using item_finite[OF dec] by blast
  have size: "w \<le> length ((s(i := map enc ?r)) i)" using len by simp
  have punct: "derives n (discard i w) (s(i := map enc ?r)) [] (s(i := map enc ?z))"
    using discard_take[where s="s(i := map enc ?r)" and i=i and k=w and n=n, OF size]
    by (simp only: fun_upd_same fun_upd_upd drop_map)
  have weight: "indent_weight ?z \<le> n" by (rule order_trans[OF indent_suffix room])
  have pad: "derives n (skip_indent i enc dec ((col + a + w) mod 4) b) (s(i := map enc ?z)) []
    (s(i := map enc (snd (bc_skip b (col + a + w, ?z)))))"
    using skip_indent_bc_mod_derives[where s="s(i := map enc ?z)" and i=i and col="col+a+w"
      and amount=b and dec=dec and enc=enc, OF inv fun_upd_same weight]
    by (simp only: fun_upd_upd)
  show ?thesis by (simp only: enter_item_def prod.case derives_seq0[OF start derives_seq0[OF punct pad]])
qed

text \<open>Successful and failed attempts use the same read-only inspection.
  Commit only on success. The continuation receives the bounded item
  descriptor and the stack holds the remaining source, including any
  residual columns of a partially consumed tab.\<close>

theorem try_item_derives:
  assumes dis: "distinct [i,j,b]" and empty: "s j = []" "s b = []"
    and inv: "\<And>x. dec (enc x) = x" and src: "s i = map enc xs" and room: "indent_weight xs \<le> n"
    and miss: "bc_item ip (col,xs) = None \<Longrightarrow> derives n (k None) s out t"
    and hit: "\<And>h key st wd col' rest. bc_item ip (col,xs) = Some (key,st,wd,col',rest) \<Longrightarrow>
      inflate_item col xs h = (key,st,wd,col',rest) \<Longrightarrow> item_decision col ip xs = Some h \<Longrightarrow>
      derives n (k (Some h)) (s(i := map enc rest)) out t"
  shows "derives n (item_probe i j b dec col ip (\<lambda>r. case r of None \<Rightarrow> k None
             | Some h \<Rightarrow> enter_item i enc dec col h ;; k (Some h))) s out t"
proof -
  have cap: "length (s i) \<le> n" using indent_weight_length[of xs] room by (simp add: src)
  have probe: "observes n (item_probe i j b dec col ip) s (item_decision col ip xs)"
    by (rule item_observes[OF dis empty cap inv src])
  have next_step: "derives n (case item_decision col ip xs of None \<Rightarrow> k None
             | Some h \<Rightarrow> enter_item i enc dec col h ;; k (Some h)) s out t"
  proof (cases "item_decision col ip xs")
    case None
    then have failed: "bc_item ip (col,xs) = None" using item_agrees[of col xs ip] by simp
    show ?thesis by (simp only: None option.case miss[OF failed])
  next
    case (Some h)
    obtain ord c v w a p where h: "h = (ord,c,v,w,a,p)" by (cases h)
    obtain key st wd col' rest where view: "inflate_item col xs h = (key,st,wd,col',rest)"
      by (cases "inflate_item col xs h")
    have ok: "bc_item ip (col,xs) = Some (key,st,wd,col',rest)" using item_agrees[of col xs ip] Some view by simp
    have eq: "rest = snd (bc_skip p (col+a+w, drop w (dropWhile horizontal xs)))"
      using view unfolding h by simp
    have step: "derives n (enter_item i enc dec col h) s [] (s(i := map enc rest))"
      unfolding h eq by (rule enter_item_derives[where i=i and s=s and dec=dec and enc=enc, OF inv src room Some[unfolded h]])
    show ?thesis by (simp only: Some option.case derives_seq0[OF step hit[OF ok view Some]])
  qed
  show ?thesis by (rule observes_derives[OF probe], rule next_step)
qed

end
