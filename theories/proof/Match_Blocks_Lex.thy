theory Match_Blocks_Lex
  imports CommonMark_Convert.Convert_Blocks CommonMark_Spec.Spec_Blocks Match_Reference Match_HTML
begin

section \<open>Agreement of the block scanner with the block judgments\<close>

subsection \<open>Characters\<close>

lemma mb_pt_gt [simp]: "point (blk_chr CHR ''>'') = 62"
  by (simp add: blk_chr_def point_scalar_of scalar_valid_def)
lemma mb_pt_dash [simp]: "point (blk_chr CHR ''-'') = 45"
  by (simp add: blk_chr_def point_scalar_of scalar_valid_def)
lemma mb_pt_plus [simp]: "point (blk_chr CHR ''+'') = 43"
  by (simp add: blk_chr_def point_scalar_of scalar_valid_def)
lemma mb_pt_star [simp]: "point (blk_chr CHR ''*'') = 42"
  by (simp add: blk_chr_def point_scalar_of scalar_valid_def)
lemma mb_pt_us [simp]: "point (blk_chr CHR ''_'') = 95"
  by (simp add: blk_chr_def point_scalar_of scalar_valid_def)
lemma mb_pt_hash [simp]: "point (blk_chr CHR ''#'') = 35"
  by (simp add: blk_chr_def point_scalar_of scalar_valid_def)
lemma mb_pt_eq [simp]: "point (blk_chr CHR ''='') = 61"
  by (simp add: blk_chr_def point_scalar_of scalar_valid_def)
lemma mb_pt_bq [simp]: "point (blk_chr CHR ''`'') = 96"
  by (simp add: blk_chr_def point_scalar_of scalar_valid_def)
lemma mb_pt_tilde [simp]: "point (blk_chr CHR ''~'') = 126"
  by (simp add: blk_chr_def point_scalar_of scalar_valid_def)
lemma mb_pt_dot [simp]: "point (blk_chr CHR ''.'') = 46"
  by (simp add: blk_chr_def point_scalar_of scalar_valid_def)
lemma mb_pt_rp [simp]: "point (blk_chr CHR '')'') = 41"
  by (simp add: blk_chr_def point_scalar_of scalar_valid_def)

lemma mb_eq_pt: "(x = blk_chr ch) = (point x = of_char ch)" if "scalar_valid (of_char ch)"
  using that by (simp add: blk_chr_def point_inject[symmetric] point_scalar_of)

subsection \<open>White space and columns\<close>

lemma mb_skip: "bc_skip n l = blk_skip n l"
  by (induction n arbitrary: l) (auto simp: bc_sp_def blk_sp_def split: prod.splits list.splits)

lemma mb_lead: "bc_lead c xs = blk_ws c xs"
  by (induction c xs rule: bc_lead.induct) simp_all

lemma mb_ind: "bc_ind l = blk_ind l"
  by (simp add: bc_ind_def blk_ind_def mb_lead)

lemma mb_rest: "bc_rest l = blk_rest l"
  by (simp add: bc_rest_def blk_rest_def)

lemma mb_blank: "bc_blank xs = blk_blank xs"
  by (simp add: bc_blank_def blk_blank_def)

lemma mb_trim: "bc_trim xs = blk_trim xs"
  by (simp add: bc_trim_def blk_trim_def)

lemma mb_lf: "bc_lf = blk_lf"
  by (simp add: bc_lf_def blk_lf_def)

lemma mb_lines: "bc_lines (rev ls) = blk_lines ls"
proof -
  have "\<And>acc. foldl (\<lambda>acc l. l @ bc_lf # acc) acc (rev ls) =
      concat (map (\<lambda>l. l @ [blk_lf]) ls) @ acc"
    by (induction ls) (simp_all add: mb_lf)
  from this[of "[]"] show ?thesis by (simp add: bc_lines_def blk_lines_def)
qed

lemma mb_join_snoc2: "blk_join (xs @ [a, b]) = blk_join (xs @ [a @ blk_lf # b])"
  by (induction xs) simp_all

lemma mb_join_fold:
  "foldl (\<lambda>acc x. x @ bc_lf # acc) l rs = blk_join (rev rs @ [l])"
proof (induction rs arbitrary: l)
  case Nil then show ?case by simp
next
  case (Cons x r)
  have "blk_join (rev r @ [x, l]) = blk_join (rev r @ [x @ blk_lf # l])"
    by (rule mb_join_snoc2)
  then show ?case using Cons[of "x @ bc_lf # l"] by (simp add: mb_lf)
qed

lemma mb_ptext: "bc_ptext (rev ls) = blk_para_text ls"
  unfolding bc_ptext_def blk_para_text_def
  by (cases "rev ls") (auto simp: mb_join_fold rev_eq_Cons_iff)

subsection \<open>Leaf starts\<close>

lemma mb_horizontal_ne: "\<not> horizontal c \<Longrightarrow> c \<noteq> x" if "horizontal x"
  using that by auto

lemma mb_thematic_aux:
  assumes "list_all (\<lambda>x. x = ch \<or> horizontal x) xs" "\<not> horizontal ch" "ch \<in> set xs"
  shows "\<exists>ys. dropWhile horizontal xs = ch # ys"
  using assms by (induction xs) auto

lemma mb_thematic: "bc_thematic xs = blk_thematic xs"
proof
  assume h: "bc_thematic xs"
  then obtain c ys where d: "dropWhile horizontal xs = c # ys"
    and c: "point c = 45 \<or> point c = 95 \<or> point c = 42"
    and l: "list_all (\<lambda>x. x = c \<or> horizontal x) xs"
    and n: "3 \<le> length (filter (\<lambda>x. x = c) xs)"
    unfolding bc_thematic_def by (auto split: list.splits)
  have "c \<in> {blk_chr CHR ''-'', blk_chr CHR ''_'', blk_chr CHR ''*''}"
    using c by (auto simp: point_inject[symmetric])
  then show "blk_thematic xs" using l n unfolding blk_thematic_def by blast
next
  assume h: "blk_thematic xs"
  then obtain ch where c: "ch \<in> {blk_chr CHR ''-'', blk_chr CHR ''_'', blk_chr CHR ''*''}"
    and l: "list_all (\<lambda>x. x = ch \<or> horizontal x) xs"
    and n: "3 \<le> length (filter (\<lambda>x. x = ch) xs)"
    unfolding blk_thematic_def by blast
  have nh: "\<not> horizontal ch" using c by (auto simp: horizontal_def)
  have "ch \<in> set xs"
  proof (rule ccontr)
    assume "ch \<notin> set xs"
    then have "filter (\<lambda>x. x = ch) xs = []" by (auto simp: filter_empty_conv)
    with n show False by simp
  qed
  from mb_thematic_aux[OF l nh this] obtain ys where "dropWhile horizontal xs = ch # ys" ..
  with c l n show "bc_thematic xs"
    unfolding bc_thematic_def by (auto simp: point_inject[symmetric])
qed

lemma mb_tw_rep:
  assumes "p a" "r = [] \<or> \<not> p (hd r)"
  shows "takeWhile p (replicate k a @ r) = replicate k a"
proof (induction k)
  case 0
  show ?case using assms by (cases r) auto
next
  case (Suc k) then show ?case using assms by simp
qed

lemma mb_tw_rep_len:
  assumes "p a" "r = [] \<or> \<not> p (hd r)"
  shows "length (takeWhile p (replicate k a @ r)) = k" and "drop (length (takeWhile p (replicate k a @ r))) (replicate k a @ r) = r"
  using mb_tw_rep[OF assms] by simp_all

lemma mb_atx_body: "bc_atx_body r = blk_atx_body r"
proof -
  have e: "(\<lambda>x. point x = 35) = (\<lambda>x. x = blk_chr CHR ''#'')"
    by (auto simp: point_inject[symmetric])
  show ?thesis unfolding bc_atx_body_def blk_atx_body_def by (simp only: mb_trim e)
qed

lemma mb_tw_rep_gen: "takeWhile (\<lambda>x. x = c) xs = replicate (length (takeWhile (\<lambda>x. x = c) xs)) c"
  by (induction xs) auto

lemma mb_tw_split: "xs = replicate (length (takeWhile (\<lambda>x. x = c) xs)) c @ drop (length (takeWhile (\<lambda>x. x = c) xs)) xs"
proof -
  have "takeWhile (\<lambda>x. x = c) xs = take (length (takeWhile (\<lambda>x. x = c) xs)) xs"
    by (rule takeWhile_eq_take)
  then show ?thesis by (metis append_take_drop_id mb_tw_rep_gen)
qed

lemma mb_tw_app:
  "length (takeWhile (\<lambda>x. x = c) (replicate m c @ r)) = m + length (takeWhile (\<lambda>x. x = c) r)"
  by (induction m) auto

lemma mb_atx: "bc_atx xs = Some (k, b) \<longleftrightarrow> blk_atx xs k b"
proof -
  have e: "(\<lambda>x. point x = 35) = (\<lambda>x. x = blk_chr CHR ''#'')"
    by (auto simp: point_inject[symmetric])
  show ?thesis
  proof
    assume h: "bc_atx xs = Some (k, b)"
    define n where "n = length (takeWhile (\<lambda>x. x = blk_chr CHR ''#'') xs)"
    have k: "k = n" and cond: "1 \<le> n" "n \<le> 6" "drop n xs = [] \<or> horizontal (hd (drop n xs))"
      and b: "b = bc_atx_body (drop n xs)"
      using h by (auto simp: bc_atx_def Let_def n_def e split: if_splits)
    show "blk_atx xs k b"
      unfolding blk_atx_def using cond mb_tw_split[of xs "blk_chr CHR ''#''"] k b
      by (auto simp: n_def mb_atx_body)
  next
    assume h: "blk_atx xs k b"
    then obtain r where k: "1 \<le> k" "k \<le> 6" and xs: "xs = replicate k (blk_chr CHR ''#'') @ r"
      and r: "r = [] \<or> horizontal (hd r)" and b: "b = blk_atx_body r"
      unfolding blk_atx_def by blast
    have r': "r = [] \<or> \<not> (hd r = blk_chr CHR ''#'')" using r by (auto simp: horizontal_def)
    have "takeWhile (\<lambda>x. x = blk_chr CHR ''#'') xs = replicate k (blk_chr CHR ''#'')"
      unfolding xs by (rule mb_tw_rep) (use r' in auto)
    then have n: "length (takeWhile (\<lambda>x. x = blk_chr CHR ''#'') xs) = k" by simp
    have dr: "drop k xs = r" unfolding xs by simp
    have rl: "r = [] \<longrightarrow> length xs \<le> k" using dr by (auto simp: drop_eq_Nil)
    show "bc_atx xs = Some (k, b)"
      using k r b n rl by (auto simp: bc_atx_def Let_def e mb_atx_body dr)
  qed
qed

lemma mb_nonh: "point c = 61 \<or> point c = 45 \<or> point c = 96 \<or> point c = 126 \<Longrightarrow> \<not> horizontal c"
  by (auto simp: horizontal_def)

lemma mb_hd_ne:
  "r = [] \<or> horizontal (hd r) \<Longrightarrow> \<not> horizontal c \<Longrightarrow> r = [] \<or> \<not> (hd r = c)"
  by auto

lemma mb_underline: "bc_underline xs = Some lvl \<longleftrightarrow> blk_underline xs lvl"
proof
  assume h: "bc_underline xs = Some lvl"
  then obtain c ys where xs: "xs = c # ys"
    and hz: "list_all horizontal (drop (length (takeWhile (\<lambda>x. x = c) xs)) xs)"
    and pc: "(point c = 61 \<and> lvl = 1) \<or> (point c = 45 \<and> lvl = 2)"
    unfolding bc_underline_def by (auto split: list.splits if_splits)
  define m where "m = length (takeWhile (\<lambda>x. x = c) xs)"
  have "1 \<le> m" using xs by (simp add: m_def)
  moreover have "xs = replicate m c @ drop m xs" unfolding m_def by (rule mb_tw_split)
  moreover have "c = blk_chr CHR ''='' \<or> c = blk_chr CHR ''-''"
    using pc by (auto simp: point_inject[symmetric])
  ultimately show "blk_underline xs lvl"
    using hz pc unfolding blk_underline_def m_def
    by (intro exI[of _ "length (takeWhile (\<lambda>x. x = c) xs)"] exI[of _ "drop (length (takeWhile (\<lambda>x. x = c) xs)) xs"]
        exI[of _ c]) (auto simp: point_inject[symmetric])
next
  assume h: "blk_underline xs lvl"
  then obtain m r ch where m: "1 \<le> m" and r: "list_all horizontal r" and xs: "xs = replicate m ch @ r"
    and c: "(lvl = 1 \<and> ch = blk_chr CHR ''='') \<or> (lvl = 2 \<and> ch = blk_chr CHR ''-'')"
    unfolding blk_underline_def by blast
  have nh: "\<not> horizontal ch" using c by (auto simp: horizontal_def)
  have hr: "r = [] \<or> \<not> (hd r = ch)" using r nh by (cases r) auto
  have tw: "takeWhile (\<lambda>x. x = ch) xs = replicate m ch" unfolding xs by (rule mb_tw_rep) (use hr in auto)
  obtain m' where m': "m = Suc m'" using m by (cases m) auto
  have dr: "drop m xs = r" unfolding xs by simp
  show "bc_underline xs = Some lvl"
    using tw dr r c m' unfolding bc_underline_def xs
    by (auto simp: xs)
qed

lemma mb_fence_open:
  "bc_fence_open xs = Some (c, n, info) \<longleftrightarrow> blk_fence_open xs c n info"
proof
  assume h: "bc_fence_open xs = Some (c, n, info)"
  obtain x ys where xs0: "xs = x # ys" using h unfolding bc_fence_open_def by (cases xs) auto
  have cx: "c = x" and pc: "point c = 96 \<or> point c = 126"
    using h unfolding bc_fence_open_def xs0 by (auto simp: Let_def split: if_splits)
  have xs: "xs = c # ys" using xs0 cx by simp
  define m where "m = length (takeWhile (\<lambda>x. x = c) xs)"
  have nm: "n = m" and n3: "3 \<le> m"
    and bq: "point c = 96 \<longrightarrow> \<not> list_ex (\<lambda>x. point x = 96) (drop m xs)"
    and inf: "info = bc_trim (drop m xs)"
    using h xs pc unfolding bc_fence_open_def m_def by (auto simp: Let_def split: if_splits)
  have sp: "xs = replicate m c @ drop m xs" unfolding m_def by (rule mb_tw_split)
  have hd: "drop m xs = [] \<or> hd (drop m xs) \<noteq> c"
  proof (cases "drop m xs")
    case Nil then show ?thesis by simp
  next
    case (Cons y zs)
    have app: "length (takeWhile (\<lambda>x. x = c) (replicate m c @ drop m xs)) =
        m + length (takeWhile (\<lambda>x. x = c) (drop m xs))" by (rule mb_tw_app)
    have lhs: "length (takeWhile (\<lambda>x. x = c) (replicate m c @ drop m xs)) = m"
      using sp m_def by simp
    from app lhs have z: "length (takeWhile (\<lambda>x. x = c) (drop m xs)) = 0" by simp
    with Cons show ?thesis by auto
  qed
  have pcs: "c = blk_chr CHR ''`'' \<or> c = blk_chr CHR ''~''"
    using pc by (auto simp: point_inject[symmetric])
  show "blk_fence_open xs c n info"
    unfolding blk_fence_open_def
    apply (rule exI[of _ "drop m xs"])
    using nm n3 pcs sp hd bq inf
    by (auto simp: mb_trim list_ex_iff point_inject[symmetric])
next
  assume h: "blk_fence_open xs c n info"
  then obtain r where n3: "3 \<le> n" and pcs: "c = blk_chr CHR ''`'' \<or> c = blk_chr CHR ''~''"
    and xs: "xs = replicate n c @ r" and hd: "r = [] \<or> hd r \<noteq> c"
    and bq: "c = blk_chr CHR ''`'' \<longrightarrow> blk_chr CHR ''`'' \<notin> set r" and inf: "info = blk_trim r"
    unfolding blk_fence_open_def by blast
  have tw: "takeWhile (\<lambda>x. x = c) xs = replicate n c" unfolding xs by (rule mb_tw_rep) (use hd in auto)
  have dr: "drop n xs = r" unfolding xs by simp
  have pc: "point c = 96 \<or> point c = 126" using pcs by auto
  obtain k where n: "n = Suc k" using n3 by (cases n) auto
  have bq': "point c = 96 \<longrightarrow> \<not> list_ex (\<lambda>x. point x = 96) r"
  proof (intro impI notI)
    assume p: "point c = 96" and "list_ex (\<lambda>x. point x = 96) r"
    then obtain x where x: "x \<in> set r" "point x = 96" by (auto simp: list_ex_iff)
    from p pcs have "c = blk_chr CHR ''`''" by (auto simp: point_inject[symmetric])
    with x have "x = blk_chr CHR ''`''" by (simp add: point_inject[symmetric] p)
    with x bq \<open>c = blk_chr CHR ''`''\<close> show False by simp
  qed
  show "bc_fence_open xs = Some (c, n, info)"
    using tw dr pc n3 bq' inf n unfolding bc_fence_open_def xs
    by (auto simp: Let_def mb_trim xs)
qed

lemma mb_fence_close: "bc_fence_close c n xs = blk_fence_close c n xs"
proof
  assume h: "bc_fence_close c n xs"
  define m where "m = length (takeWhile (\<lambda>x. x = c) xs)"
  have "n \<le> m" "list_all horizontal (drop m xs)" using h by (simp_all add: bc_fence_close_def Let_def m_def)
  then show "blk_fence_close c n xs"
    unfolding blk_fence_close_def
    by (intro exI[of _ m] exI[of _ "drop m xs"]) (use mb_tw_split[of xs c] in \<open>auto simp: m_def\<close>)
next
  assume h: "blk_fence_close c n xs"
  then obtain m r where nm: "n \<le> m" and xs: "xs = replicate m c @ r" and r: "list_all horizontal r"
    unfolding blk_fence_close_def by blast
  define k where "k = length (takeWhile (\<lambda>x. x = c) r)"
  have len: "length (takeWhile (\<lambda>x. x = c) xs) = m + k" unfolding xs k_def by (rule mb_tw_app)
  have "drop (m + k) xs = drop k r" unfolding xs by simp
  moreover have "list_all horizontal (drop k r)" using r by (auto simp: list_all_iff dest: in_set_dropD)
  ultimately show "bc_fence_close c n xs"
    using nm len by (simp add: bc_fence_close_def Let_def)
qed

lemma mb_quote: "bc_quote l = blk_quote_next l"
proof -
  have pc: "\<And>c. (point c = 62) = (c = blk_chr CHR ''>'')" by (auto simp: point_inject[symmetric])
  show ?thesis
    unfolding bc_quote_def blk_quote_next_def
    by (simp add: mb_ind mb_rest mb_skip pc Let_def split: list.splits)
qed

subsection \<open>List markers and items\<close>

fun mb_key :: "bc_key \<Rightarrow> blk_key" where
  "mb_key (BKBullet c) = KBullet c"
| "mb_key (BKOrdered c) = KOrdered c"

lemma mb_key_inj [simp]: "mb_key a = mb_key b \<longleftrightarrow> a = b"
  by (cases a; cases b) auto

lemma mb_key_surj: "\<exists>a. mb_key a = k"
  by (cases k) (auto intro: exI[of _ "BKBullet _"] exI[of _ "BKOrdered _"])

lemma mb_val: "bc_val ds = blk_digits_val ds"
  by (simp add: bc_val_def blk_digits_val_def)

lemma mb_tw_digits:
  "list_all P ds \<Longrightarrow> \<not> P y \<Longrightarrow> takeWhile P (ds @ y # r) = ds"
  by (induction ds) auto

lemma mb_marker:
  "bc_marker xs = Some (key, st, w, after) \<longleftrightarrow> blk_marker xs (mb_key key) st w after"
proof
  assume h: "bc_marker xs = Some (key, st, w, after)"
  then obtain c r where xs: "xs = c # r" unfolding bc_marker_def by (cases xs) auto
  show "blk_marker xs (mb_key key) st w after"
  proof (cases "point c = 45 \<or> point c = 43 \<or> point c = 42")
    case True
    with h xs have e: "key = BKBullet c" "st = None" "w = 1" "after = r"
      by (auto simp: bc_marker_def)
    from True have "c \<in> {blk_chr CHR ''-'', blk_chr CHR ''+'', blk_chr CHR ''*''}"
      by (auto simp: point_inject[symmetric])
    with e xs show ?thesis unfolding blk_marker_def by auto
  next
    case False
    define ds where "ds = takeWhile ascii_digit xs"
    from h xs False obtain d where dd: "drop (length ds) xs = d # after"
      and n: "1 \<le> length ds" "length ds \<le> 9" and pd: "point d = 46 \<or> point d = 41"
      and e: "key = BKOrdered d" "st = Some (bc_val ds)" "w = Suc (length ds)"
      unfolding bc_marker_def ds_def by (auto simp: Let_def split: list.splits if_splits)
    have sp: "xs = ds @ d # after"
    proof -
      have "ds = take (length ds) xs" unfolding ds_def by (rule takeWhile_eq_take)
      then show ?thesis using dd by (metis append_take_drop_id)
    qed
    have la: "list_all ascii_digit ds" unfolding ds_def by (auto simp: list_all_iff dest: set_takeWhileD)
    have dne: "ds \<noteq> []" using n by auto
    have dc: "d = blk_chr CHR ''.'' \<or> d = blk_chr CHR '')''" using pd by (auto simp: point_inject[symmetric])
    show ?thesis unfolding blk_marker_def
      using sp la dne n dc e by (auto simp: mb_val)
  qed
next
  assume h: "blk_marker xs (mb_key key) st w after"
  from h consider
      (bul) ch where "xs = ch # after" "ch \<in> {blk_chr CHR ''-'', blk_chr CHR ''+'', blk_chr CHR ''*''}"
        "mb_key key = KBullet ch" "st = None" "w = 1"
    | (ord) ds d where "xs = ds @ d # after" "ds \<noteq> []" "length ds \<le> 9" "list_all ascii_digit ds"
        "d = blk_chr CHR ''.'' \<or> d = blk_chr CHR '')''" "mb_key key = KOrdered d"
        "st = Some (blk_digits_val ds)" "w = length ds + 1"
    unfolding blk_marker_def by blast
  then show "bc_marker xs = Some (key, st, w, after)"
  proof cases
    case bul
    then obtain k0 where "key = BKBullet ch" by (cases key) auto
    with bul show ?thesis by (auto simp: bc_marker_def)
  next
    case ord
    obtain c r where xs: "xs = c # r" using ord(1,2) by (cases ds) auto
    from ord(6) obtain k1 where key: "key = BKOrdered d" by (cases key) auto
    have pd: "point d = 46 \<or> point d = 41" using ord(5) by auto
    have nd: "\<not> ascii_digit d" using pd by (auto simp: ascii_digit_def)
    have tw: "takeWhile ascii_digit xs = ds" using mb_tw_digits[OF ord(4) nd] ord(1) by simp
    have c: "ascii_digit c" using ord(1,2,4) xs by (cases ds) auto
    then have nb: "\<not> (point c = 45 \<or> point c = 43 \<or> point c = 42)" by (auto simp: ascii_digit_def)
    have tw': "takeWhile ascii_digit (c # r) = ds" using tw xs by simp
    have dr': "drop (length ds) (c # r) = d # after" using ord(1) xs by simp
    have n19: "1 \<le> length ds" "length ds \<le> 9"
      using ord(2) ord(3) by (cases ds; simp)+
    have "bc_marker (c # r) = Some (BKOrdered d, Some (bc_val ds), Suc (length ds), after)"
      using nb tw' dr' n19 pd by (simp add: bc_marker_def Let_def)
    then show ?thesis using key ord(7,8) xs by (simp add: mb_val)
  qed
qed

lemma mb_item:
  "bc_item ip l = Some (key, st, need, l') \<longleftrightarrow> blk_item_start ip l (mb_key key) st need l'"
proof
  assume h: "bc_item ip l = Some (key, st, need, l')"
  then obtain w after where m: "bc_marker (bc_rest l) = Some (key, st, w, after)"
    and i3: "bc_ind l \<le> 3" and nt: "\<not> bc_thematic (bc_rest l)"
    and c1: "after = [] \<or> horizontal (hd after)"
    and c2: "ip \<longrightarrow> \<not> bc_blank after \<and> (st = None \<or> st = Some 1)"
    and e1: "need = bc_ind l + (if bc_blank after \<or> 5 \<le> bc_lead (fst l + bc_ind l + w) after then w + 1
                                else w + bc_lead (fst l + bc_ind l + w) after)"
    and e2: "l' = bc_skip ((if bc_blank after \<or> 5 \<le> bc_lead (fst l + bc_ind l + w) after then w + 1
                                else w + bc_lead (fst l + bc_ind l + w) after) - w)
                    (fst l + bc_ind l + w, after)"
    unfolding bc_item_def by (auto simp: Let_def split: if_splits option.splits prod.splits)
  show "blk_item_start ip l (mb_key key) st need l'"
    unfolding blk_item_start_def
    using m i3 nt c1 c2 e1 e2
    by (auto simp: mb_marker mb_thematic mb_rest mb_ind mb_blank mb_lead mb_skip Let_def intro!: exI)
next
  assume h: "blk_item_start ip l (mb_key key) st need l'"
  then obtain w after where m: "blk_marker (blk_rest l) (mb_key key) st w after"
    and i3: "blk_ind l \<le> 3" and nt: "\<not> blk_thematic (blk_rest l)"
    and c1: "after = [] \<or> horizontal (hd after)"
    and c2: "ip \<longrightarrow> \<not> blk_blank after \<and> (st = None \<or> st = Some 1)"
    and e: "(let n = blk_ws (fst l + blk_ind l + w) after;
              pad = (if blk_blank after \<or> 5 \<le> n then w + 1 else w + n)
          in need = blk_ind l + pad \<and> l' = blk_skip (pad - w) (fst l + blk_ind l + w, after))"
    unfolding blk_item_start_def by blast
  from m have m': "bc_marker (bc_rest l) = Some (key, st, w, after)"
    by (simp add: mb_rest mb_marker)
  show "bc_item ip l = Some (key, st, need, l')"
    using m' i3 nt c1 c2 e
    by (simp add: bc_item_def mb_thematic mb_rest mb_ind mb_blank mb_lead mb_skip Let_def)
qed

subsection \<open>HTML interface\<close>

text \<open>Facts about the HTML scanner, from the correspondence proved in Match_HTML.\<close>

lemma mbh_start_iff: "html_start l = Some n \<longleftrightarrow> spec_html_start l n"
  by (rule html_start_iff)

lemma mbh_start_none: "html_start l = None \<longleftrightarrow> (\<forall>n. \<not> spec_html_start l n)"
  by (rule html_start_none)

lemma mbh_start_lt: "spec_html_start l n \<Longrightarrow> \<exists>r. l = ascii ''<'' @ r"
  by (rule html_start_lt)

lemma mbh_end: "html_end n l = spec_html_end n l"
  by (rule html_end_iff)

lemma mbh_type: "blk_html_type xs t \<longleftrightarrow> spec_html_start xs t"
proof
  assume "blk_html_type xs t" then show "spec_html_start xs t" by (simp add: blk_html_type_def)
next
  assume h: "spec_html_start xs t"
  then have "1 \<le> t" "t \<le> 7" "html_cond t xs" "\<And>m. 1 \<le> m \<Longrightarrow> m < t \<Longrightarrow> \<not> html_cond m xs"
    by (simp_all add: spec_html_start_def)
  then show "blk_html_type xs t"
    by (auto simp: blk_html_type_def spec_html_start_def h)
qed

lemma mbh_lt_hd: "html_start (c # r) = Some n \<Longrightarrow> point c = 60"
proof -
  assume "html_start (c # r) = Some n"
  then obtain r' where "c # r = ascii ''<'' @ r'" using mbh_start_iff mbh_start_lt by blast
  then have "c = scalar_of 60" by (simp add: ascii_def)
  then show ?thesis by (simp add: point_scalar_of scalar_valid_def)
qed

subsection \<open>Terminal starts\<close>

fun mb_tm :: "bc_term \<Rightarrow> blk_term" where
  "mb_tm BTNone = TNone"
| "mb_tm BTText = TText"
| "mb_tm (BTAtx n b) = TAtx n b"
| "mb_tm (BTFence c n i info) = TFence c n i info"
| "mb_tm (BTHtml t) = THtml t"
| "mb_tm BTThematic = TThematic"
| "mb_tm BTIndent = TIndent"

fun mb_op :: "bc_open \<Rightarrow> blk_open" where
  "mb_op BOQuote = OQuote"
| "mb_op (BOItem k s n) = OItem (mb_key k) s n"

lemma mb_atx_hd: "point c \<noteq> 35 \<Longrightarrow> bc_atx (c # r) = None"
  by (simp add: bc_atx_def Let_def)

lemma mb_atx_nil [simp]: "bc_atx [] = None"
  by (simp add: bc_atx_def Let_def)

lemma mb_fence_hd: "point c \<noteq> 96 \<Longrightarrow> point c \<noteq> 126 \<Longrightarrow> bc_fence_open (c # r) = None"
  by (simp add: bc_fence_open_def)

lemma mb_fence_nil [simp]: "bc_fence_open [] = None"
  by (simp add: bc_fence_open_def)

lemma mb_thematic_hd:
  "\<not> horizontal c \<Longrightarrow> bc_thematic (c # r) \<Longrightarrow> point c = 45 \<or> point c = 95 \<or> point c = 42"
  by (auto simp: bc_thematic_def split: list.splits)

lemma mb_dw: "dropWhile horizontal xs = c # r \<Longrightarrow> \<not> horizontal c"
  by (induction xs) (auto split: if_splits)

lemma mb_rest_hd: "bc_rest l = c # r \<Longrightarrow> \<not> horizontal c"
  unfolding bc_rest_def by (rule mb_dw)

lemma mb_html_nil [simp]: "html_start [] = None"
proof (rule ccontr)
  assume "html_start [] \<noteq> None"
  then obtain n where "html_start [] = Some n" by auto
  then obtain r where "[] = ascii ''<'' @ r" using mbh_start_iff mbh_start_lt by blast
  then show False by (simp add: ascii_def)
qed

lemma bt1: "bc_ind l \<le> 3 \<Longrightarrow> bc_atx (bc_rest l) = Some (n, b) \<Longrightarrow>
    bc_term ip l = Some (BTAtx n b)"
  by (simp add: bc_term_def Let_def)

lemma bt2: "bc_ind l \<le> 3 \<Longrightarrow> bc_atx (bc_rest l) = None \<Longrightarrow>
    bc_fence_open (bc_rest l) = Some (c, n, info) \<Longrightarrow>
    bc_term ip l = Some (BTFence c n (bc_ind l) info)"
  by (simp add: bc_term_def Let_def)

lemma bt3: "bc_ind l \<le> 3 \<Longrightarrow> bc_atx (bc_rest l) = None \<Longrightarrow> bc_fence_open (bc_rest l) = None \<Longrightarrow>
    html_start (bc_rest l) = Some ty \<Longrightarrow>
    bc_term ip l = (if ip \<and> ty = 7 then None else Some (BTHtml ty))"
  by (simp add: bc_term_def Let_def)

lemma bt4: "bc_ind l \<le> 3 \<Longrightarrow> bc_atx (bc_rest l) = None \<Longrightarrow> bc_fence_open (bc_rest l) = None \<Longrightarrow>
    html_start (bc_rest l) = None \<Longrightarrow>
    bc_term ip l = (if bc_thematic (bc_rest l) then Some BTThematic else None)"
  by (simp add: bc_term_def Let_def)

lemma bt5: "\<not> bc_ind l \<le> 3 \<Longrightarrow>
    bc_term ip l = (if \<not> ip \<and> \<not> bc_blank (snd l) then Some BTIndent else None)"
  by (simp add: bc_term_def)

lemma mb_term_sound:
  "bc_term ip l = Some t \<Longrightarrow> blk_term_start ip l (mb_tm t)"
proof -
  assume h: "bc_term ip l = Some t"
  show ?thesis
  proof (cases "bc_ind l \<le> 3")
    case True
    then have i3: "blk_ind l \<le> 3" by (simp add: mb_ind)
    show ?thesis
    proof (cases "bc_atx (bc_rest l)")
      case (Some p)
      then obtain n b where a: "bc_atx (bc_rest l) = Some (n, b)" by (cases p) auto
      with bt1[OF True a] h have "t = BTAtx n b" by simp
      with a i3 show ?thesis by (simp add: blk_term_start_def mb_atx mb_rest)
    next
      case None
      show ?thesis
      proof (cases "bc_fence_open (bc_rest l)")
        case (Some q)
        then obtain c n info where f: "bc_fence_open (bc_rest l) = Some (c, n, info)" by (cases q) auto
        with bt2[OF True None f] h have "t = BTFence c n (bc_ind l) info" by simp
        with f i3 show ?thesis by (simp add: blk_term_start_def mb_fence_open mb_rest mb_ind)
      next
        case N2: None
        show ?thesis
        proof (cases "html_start (bc_rest l)")
          case (Some ty)
          from bt3[OF True None N2 Some] h have "t = BTHtml ty" "\<not> (ip \<and> ty = 7)"
            by (auto split: if_splits)
          with Some i3 show ?thesis
            by (simp add: blk_term_start_def mbh_start_iff mbh_type mb_rest)
        next
          case N3: None
          from bt4[OF True None N2 N3] h have "t = BTThematic" "bc_thematic (bc_rest l)"
            by (auto split: if_splits)
          with i3 show ?thesis by (simp add: blk_term_start_def mb_rest mb_thematic)
        qed
      qed
    qed
  next
    case False
    from bt5[OF False] h have "t = BTIndent" "\<not> ip" "\<not> bc_blank (snd l)"
      by (auto split: if_splits)
    with False show ?thesis by (simp add: blk_term_start_def mb_ind mb_blank)
  qed
qed

lemma mb_fence_xs:
  "blk_fence_open xs ch n info \<Longrightarrow> (\<exists>r. xs = ch # r) \<and> (point ch = 96 \<or> point ch = 126)"
proof -
  assume "blk_fence_open xs ch n info"
  then obtain r where "3 \<le> n" "ch = blk_chr CHR ''`'' \<or> ch = blk_chr CHR ''~''" "xs = replicate n ch @ r"
    unfolding blk_fence_open_def by blast
  then show ?thesis by (cases n) auto
qed

lemma mb_term_complete:
  "blk_term_start ip l t' \<Longrightarrow> \<exists>t. bc_term ip l = Some t \<and> mb_tm t = t'"
proof (cases t')
  case TNone then show "blk_term_start ip l t' \<Longrightarrow> ?thesis" by (simp add: blk_term_start_def)
next
  case TText then show "blk_term_start ip l t' \<Longrightarrow> ?thesis" by (simp add: blk_term_start_def)
next
  case (TAtx lvl body)
  assume h: "blk_term_start ip l t'"
  then have i3: "bc_ind l \<le> 3" and a: "blk_atx (blk_rest l) lvl body"
    using TAtx by (simp_all add: blk_term_start_def mb_ind)
  from a have "bc_atx (bc_rest l) = Some (lvl, body)" by (simp add: mb_atx mb_rest)
  from bt1[OF i3 this] show ?thesis using TAtx by auto
next
  case (TFence ch n i info)
  assume h: "blk_term_start ip l t'"
  then have i3: "bc_ind l \<le> 3" and ii: "i = blk_ind l" and f: "blk_fence_open (blk_rest l) ch n info"
    using TFence by (simp_all add: blk_term_start_def mb_ind)
  from mb_fence_xs[OF f] obtain r where r: "blk_rest l = ch # r" and pc: "point ch = 96 \<or> point ch = 126"
    by auto
  have a: "bc_atx (bc_rest l) = None" using r pc by (simp add: mb_rest) (rule mb_atx_hd, auto)
  from f have "bc_fence_open (bc_rest l) = Some (ch, n, info)" by (simp add: mb_fence_open mb_rest)
  from bt2[OF i3 a this] show ?thesis using TFence ii by (auto simp: mb_ind)
next
  case (THtml ty)
  assume h: "blk_term_start ip l t'"
  then have i3: "bc_ind l \<le> 3" and ht: "blk_html_type (blk_rest l) ty" and ip: "ip \<longrightarrow> ty \<noteq> 7"
    using THtml by (simp_all add: blk_term_start_def mb_ind)
  from ht have sp: "spec_html_start (blk_rest l) ty" by (simp add: mbh_type)
  then have hs: "html_start (bc_rest l) = Some ty" by (simp add: mbh_start_iff mb_rest)
  from mbh_start_lt[OF sp] obtain r where r: "blk_rest l = ascii ''<'' @ r" by blast
  then obtain r' where r': "bc_rest l = scalar_of 60 # r'" by (simp add: mb_rest ascii_def)
  have p: "point (scalar_of 60) = 60" by (simp add: point_scalar_of scalar_valid_def)
  have a: "bc_atx (bc_rest l) = None" using r' p by (simp add: mb_atx_hd)
  have f: "bc_fence_open (bc_rest l) = None" using r' p by (simp add: mb_fence_hd)
  from bt3[OF i3 a f hs] ip show ?thesis using THtml by auto
next
  case TThematic
  assume h: "blk_term_start ip l t'"
  then have i3: "bc_ind l \<le> 3" and th: "blk_thematic (blk_rest l)"
    using TThematic by (simp_all add: blk_term_start_def mb_ind)
  then have th': "bc_thematic (bc_rest l)" by (simp add: mb_thematic mb_rest)
  then obtain c r where r: "bc_rest l = c # r"
    by (cases "bc_rest l") (auto simp: bc_thematic_def)
  from mb_thematic_hd[OF mb_rest_hd[OF r]] th' r have pc: "point c = 45 \<or> point c = 95 \<or> point c = 42"
    by simp
  have a: "bc_atx (bc_rest l) = None" using r pc by simp (rule mb_atx_hd, auto)
  have f: "bc_fence_open (bc_rest l) = None" using r pc by simp (rule mb_fence_hd, auto)
  have hs: "html_start (bc_rest l) = None"
  proof (cases "html_start (bc_rest l)")
    case None then show ?thesis .
  next
    case (Some n)
    with r have "point c = 60" using mbh_lt_hd by simp
    with pc show ?thesis by simp
  qed
  from bt4[OF i3 a f hs] th' show ?thesis using TThematic by auto
next
  case TIndent
  assume h: "blk_term_start ip l t'"
  then have ni: "\<not> bc_ind l \<le> 3" and ip: "\<not> ip" and nb: "\<not> bc_blank (snd l)"
    using TIndent by (simp_all add: blk_term_start_def mb_ind mb_blank)
  from bt5[OF ni] ip nb show ?thesis using TIndent by auto
qed

lemma mb_term_none:
  "bc_term ip l = None \<Longrightarrow> \<not> blk_term_start ip l t'"
  using mb_term_complete by fastforce

subsection \<open>Chains\<close>

lemma mb_marker_hd:
  "\<not> (point c = 45 \<or> point c = 43 \<or> point c = 42) \<Longrightarrow> \<not> ascii_digit c \<Longrightarrow> bc_marker (c # r) = None"
  by (simp add: bc_marker_def Let_def)

lemma mb_marker_some_hd:
  "bc_marker (c # r) = Some x \<Longrightarrow> point c = 45 \<or> point c = 43 \<or> point c = 42 \<or> ascii_digit c"
  using mb_marker_hd by fastforce

lemma mb_quote_some:
  "bc_quote l = Some l1 \<Longrightarrow> bc_ind l \<le> 3 \<and> (\<exists>c r. bc_rest l = c # r \<and> point c = 62)"
  unfolding bc_quote_def by (auto split: if_splits list.splits)

lemma mb_quote_item: "bc_quote l = Some l1 \<Longrightarrow> bc_item ip l = None"
proof -
  assume q: "bc_quote l = Some l1"
  from mb_quote_some[OF q] obtain c r where r: "bc_rest l = c # r" and p: "point c = 62" by auto
  have "bc_marker (bc_rest l) = None" using r p
    by (simp add: mb_marker_hd ascii_digit_def)
  then show ?thesis by (simp add: bc_item_def)
qed

lemma mb_quote_term: "bc_quote l = Some l1 \<Longrightarrow> bc_term ip l = None"
proof -
  assume q: "bc_quote l = Some l1"
  from mb_quote_some[OF q] obtain c r where i3: "bc_ind l \<le> 3" and r: "bc_rest l = c # r" and p: "point c = 62"
    by auto
  have a: "bc_atx (bc_rest l) = None" using r p by simp (rule mb_atx_hd, simp)
  have f: "bc_fence_open (bc_rest l) = None" using r p by simp (rule mb_fence_hd, auto)
  have hs: "html_start (bc_rest l) = None"
  proof (cases "html_start (bc_rest l)")
    case None then show ?thesis .
  next
    case (Some n) with r p mbh_lt_hd show ?thesis by fastforce
  qed
  have th: "\<not> bc_thematic (bc_rest l)"
    using r p mb_thematic_hd[of c r] mb_rest_hd[OF r] by auto
  from bt4[OF i3 a f hs] th show ?thesis by simp
qed

lemma mb_item_term: "bc_item ip l = Some x \<Longrightarrow> bc_term ip' l = None"
proof -
  assume it: "bc_item ip l = Some x"
  then obtain key st w after where i3: "bc_ind l \<le> 3" and nt: "\<not> bc_thematic (bc_rest l)"
    and m: "bc_marker (bc_rest l) = Some (key, st, w, after)"
    unfolding bc_item_def by (auto split: if_splits option.splits)
  obtain c r where r: "bc_rest l = c # r" using m by (cases "bc_rest l") (auto simp: bc_marker_def)
  from mb_marker_some_hd[OF m[unfolded r]] have p: "point c = 45 \<or> point c = 43 \<or> point c = 42 \<or> ascii_digit c" .
  then have p1: "point c \<noteq> 35" and p2: "point c \<noteq> 96" "point c \<noteq> 126" and p3: "point c \<noteq> 60"
    by (auto simp: ascii_digit_def)
  have a: "bc_atx (bc_rest l) = None" using r p1 by simp (rule mb_atx_hd)
  have f: "bc_fence_open (bc_rest l) = None" using r p2 by simp (rule mb_fence_hd)
  have hs: "html_start (bc_rest l) = None"
  proof (cases "html_start (bc_rest l)")
    case None then show ?thesis .
  next
    case (Some n) with r p3 mbh_lt_hd show ?thesis by fastforce
  qed
  from bt4[OF i3 a f hs] nt show ?thesis by simp
qed

lemma mb_blank_rest: "bc_blank xs \<Longrightarrow> dropWhile horizontal xs = []"
  by (induction xs) (auto simp: bc_blank_def)

lemma mb_blank_none:
  assumes "bc_blank (snd l)"
  shows "bc_quote l = None" "bc_item ip l = None" "bc_term ip l = None"
proof -
  have r: "bc_rest l = []" using mb_blank_rest[OF assms] by (simp add: bc_rest_def)
  show "bc_quote l = None" by (simp add: bc_quote_def r)
  show "bc_item ip l = None" by (simp add: bc_item_def r bc_marker_def)
  show "bc_term ip l = None"
  proof (cases "bc_ind l \<le> 3")
    case True
    from bt4[OF True _ _ _, of ip] r show ?thesis by (simp add: bc_thematic_def)
  next
    case False
    from bt5[OF False] assms show ?thesis by simp
  qed
qed

lemma mb_chain_sound:
  "bc_chain acc ipl ipt l = (racc, t, l2) \<Longrightarrow>
   \<exists>os. racc = rev os @ acc \<and> blk_chain ipl ipt l (map mb_op os) (mb_tm t) l2"
proof (induction acc ipl ipt l arbitrary: racc t l2 rule: bc_chain.induct)
  case (1 acc ipl ipt l)
  show ?case
  proof (cases "bc_quote l")
    case (Some l1)
    with 1(3) have "bc_chain (BOQuote # acc) False False l1 = (racc, t, l2)"
      by (simp add: bc_chain.simps)
    from 1(2)[OF Some this] obtain os where "racc = rev os @ BOQuote # acc"
      "blk_chain False False l1 (map mb_op os) (mb_tm t) l2" by auto
    then show ?thesis using Some
      by (intro exI[of _ "BOQuote # os"]) (auto simp: mb_quote blk_quote_open_def intro: blk_chain.chain_quote)
  next
    case None
    show ?thesis
    proof (cases "bc_item ipl l")
      case (Some z)
      then obtain key st need l1 where z: "z = (key, st, need, l1)" by (cases z) auto
      from 1(3) None Some z have "bc_chain (BOItem key st need # acc) False False l1 = (racc, t, l2)"
        by (simp add: bc_chain.simps)
      from 1(1)[OF None Some[unfolded z] refl refl refl this] obtain os
        where "racc = rev os @ BOItem key st need # acc"
        "blk_chain False False l1 (map mb_op os) (mb_tm t) l2" by auto
      then show ?thesis using Some z
        by (intro exI[of _ "BOItem key st need # os"]) (auto simp: mb_item intro: blk_chain.chain_item)
    next
      case N2: None
      show ?thesis
      proof (cases "bc_term ipt l")
        case (Some t0)
        with 1(3) None N2 have e: "racc = acc" "t = t0" "l2 = l" by (simp_all add: bc_chain.simps)
        from mb_term_sound[OF Some] show ?thesis using e
          by (intro exI[of _ "[]"]) (auto intro: blk_chain.chain_leaf)
      next
        case N3: None
        show ?thesis
        proof (cases "bc_blank (snd l)")
          case True
          with 1(3) None N2 N3 have e: "racc = acc" "t = BTNone" "l2 = l" by (simp_all add: bc_chain.simps)
          show ?thesis using e True
            by (intro exI[of _ "[]"]) (auto simp: mb_blank intro: blk_chain.chain_none)
        next
          case False
          with 1(3) None N2 N3 have e: "racc = acc" "t = BTText" "l2 = l" by (simp_all add: bc_chain.simps)
          have ns: "\<not> blk_start1 ipl ipt l"
          proof
            assume "blk_start1 ipl ipt l"
            then consider (q) l1 where "blk_quote_open l l1"
              | (i) key st need l1 where "blk_item_start ipl l key st need l1"
              | (t) t' where "blk_term_start ipt l t'"
              unfolding blk_start1_def by blast
            then show False
            proof cases
              case q with None show ?thesis by (simp add: blk_quote_open_def mb_quote)
            next
              case i
              obtain kb where "mb_key kb = key" using mb_key_surj by blast
              with i N2 show ?thesis by (auto simp: mb_item[symmetric])
            next
              case t with N3 mb_term_complete show ?thesis by fastforce
            qed
          qed
          show ?thesis using e False ns
            by (intro exI[of _ "[]"]) (auto simp: mb_blank intro: blk_chain.chain_text)
        qed
      qed
    qed
  qed
qed

lemma mb_chain_complete:
  "blk_chain ipl ipt l os t l2 \<Longrightarrow>
   \<exists>bos t0. map mb_op bos = os \<and> mb_tm t0 = t \<and>
     (\<forall>acc. bc_chain acc ipl ipt l = (rev bos @ acc, t0, l2))"
proof (induction rule: blk_chain.induct)
  case (chain_leaf ipt l t ipl)
  from mb_term_complete[OF chain_leaf] obtain t0 where t0: "bc_term ipt l = Some t0" "mb_tm t0 = t" by blast
  have q: "bc_quote l = None" using mb_quote_term t0(1) by (cases "bc_quote l") auto
  have i: "bc_item ipl l = None" using mb_item_term[of ipl l _ ipt] t0(1) by (cases "bc_item ipl l") auto
  show ?case using t0 q i by (intro exI[of _ "[]"] exI[of _ t0]) (auto simp: bc_chain.simps)
next
  case (chain_quote l l1 os t l2 ipl ipt)
  from chain_quote(3) obtain bos t0 where b: "map mb_op bos = os" "mb_tm t0 = t"
    "\<And>acc. bc_chain acc False False l1 = (rev bos @ acc, t0, l2)" by blast
  have q: "bc_quote l = Some l1" using chain_quote(1) by (simp add: blk_quote_open_def mb_quote)
  show ?case using b q
    by (intro exI[of _ "BOQuote # bos"] exI[of _ t0]) (auto simp: bc_chain.simps)
next
  case (chain_item ipl l key st need l1 os t l2 ipt)
  from chain_item(3) obtain bos t0 where b: "map mb_op bos = os" "mb_tm t0 = t"
    "\<And>acc. bc_chain acc False False l1 = (rev bos @ acc, t0, l2)" by blast
  obtain kb where kb: "mb_key kb = key" using mb_key_surj by blast
  have it: "bc_item ipl l = Some (kb, st, need, l1)" using chain_item(1) kb by (simp add: mb_item)
  have q: "bc_quote l = None" using it mb_quote_item by (cases "bc_quote l") auto
  show ?case using b it q kb
    by (intro exI[of _ "BOItem kb st need # bos"] exI[of _ t0]) (auto simp: bc_chain.simps)
next
  case (chain_none l ipl ipt)
  then have bl: "bc_blank (snd l)" by (simp add: mb_blank)
  show ?case using mb_blank_none[OF bl] bl
    by (intro exI[of _ "[]"] exI[of _ BTNone]) (auto simp: bc_chain.simps)
next
  case (chain_text l ipl ipt)
  then have bl: "\<not> bc_blank (snd l)" by (simp add: mb_blank)
  have q: "bc_quote l = None"
    using chain_text(2) mb_quote unfolding blk_start1_def blk_quote_open_def by (cases "bc_quote l") auto
  have i: "bc_item ipl l = None"
  proof (cases "bc_item ipl l")
    case None then show ?thesis .
  next
    case (Some z)
    then obtain key st need l1 where "bc_item ipl l = Some (key, st, need, l1)" by (cases z) auto
    then have "blk_item_start ipl l (mb_key key) st need l1" by (simp add: mb_item)
    with chain_text(2) show ?thesis unfolding blk_start1_def by blast
  qed
  have t: "bc_term ipt l = None"
  proof (cases "bc_term ipt l")
    case None then show ?thesis .
  next
    case (Some t0)
    from mb_term_sound[OF Some] chain_text(2) show ?thesis unfolding blk_start1_def by blast
  qed
  show ?case using q i t bl
    by (intro exI[of _ "[]"] exI[of _ BTText]) (auto simp: bc_chain.simps)
qed

subsection \<open>Setext underlines\<close>

lemma mb_underlined:
  "bc_underlined lf allm l1 = Some (lvl, rest, ds) \<longleftrightarrow>
   (\<exists>ls. lf = BLPara ls \<and> allm \<and> blk_setext (rev ls) l1 lvl rest ds)"
proof (cases lf)
  case (BLPara ls)
  show ?thesis
  proof (cases "allm \<and> \<not> bc_blank (snd l1) \<and> bc_ind l1 \<le> 3")
    case True
    show ?thesis
    proof (cases "bc_underline (bc_rest l1)")
      case None
      then have "\<not> blk_underline (blk_rest l1) lvl" by (simp add: mb_underline[symmetric] mb_rest)
      with True BLPara None show ?thesis
        by (auto simp: bc_underlined_def blk_setext_def)
    next
      case (Some k)
      show ?thesis
      proof (cases "read_defs (bc_ptext ls)")
        case (Pair ds0 rest0)
        have sp: "spec_definitions (blk_para_text (rev ls)) ds rest \<longleftrightarrow> read_defs (bc_ptext ls) = (ds, rest)"
          by (simp add: read_defs_iff mb_ptext[of "rev ls", simplified])
        show ?thesis
        proof
          assume h: "bc_underlined lf allm l1 = Some (lvl, rest, ds)"
          with BLPara True Some Pair have k: "k = lvl" and rd: "read_defs (bc_ptext ls) = (ds, rest)"
            and ne: "rest \<noteq> []"
            by (auto simp: bc_underlined_def split: if_splits)
          have "blk_underline (blk_rest l1) lvl" using Some k by (simp add: mb_underline[symmetric] mb_rest)
          then show "\<exists>ls. lf = BLPara ls \<and> allm \<and> blk_setext (rev ls) l1 lvl rest ds"
            using BLPara True rd ne sp by (auto simp: blk_setext_def mb_blank mb_ind)
        next
          assume "\<exists>ls. lf = BLPara ls \<and> allm \<and> blk_setext (rev ls) l1 lvl rest ds"
          then obtain ls' where ls': "lf = BLPara ls'" "blk_setext (rev ls') l1 lvl rest ds" by blast
          then have ls: "ls' = ls" using BLPara by simp
          from ls'(2) have u: "blk_underline (blk_rest l1) lvl" and d: "spec_definitions (blk_para_text (rev ls)) ds rest"
            and ne: "rest \<noteq> []" using ls by (simp_all add: blk_setext_def)
          from u have "bc_underline (bc_rest l1) = Some lvl" by (simp add: mb_underline mb_rest)
          with Some have k: "k = lvl" by simp
          from d sp have rd: "read_defs (bc_ptext ls) = (ds, rest)" by simp
          show "bc_underlined lf allm l1 = Some (lvl, rest, ds)"
            using BLPara True Some k rd ne by (simp add: bc_underlined_def)
        qed
      qed
    qed
  next
    case False
    then show ?thesis using BLPara
      by (auto simp: bc_underlined_def blk_setext_def mb_blank mb_ind)
  qed
qed (auto simp: bc_underlined_def)

end
