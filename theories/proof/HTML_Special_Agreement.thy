theory HTML_Special_Agreement
  imports CommonMark_Tape.Tape_HTML_Special CommonMark_Convert.Convert_HTML
begin

section \<open>The special-lexeme automaton agrees with the converter scanner\<close>

lemma point_is: "scalar_valid n \<Longrightarrow> (c = scalar_of n) = (point c = n)"
  by (simp add: point_inject[symmetric] point_scalar_of)

lemma hx_point:
  "(c = hx_lt) = (point c = 60)"
  "(c = hx_gt) = (point c = 62)"
  "(c = hx_slash) = (point c = 47)"
  "(c = hx_bang) = (point c = 33)"
  "(c = hx_quest) = (point c = 63)"
  by (simp_all add: hx_lt_def hx_gt_def hx_slash_def hx_bang_def hx_quest_def hx_ch_def
      point_inject[symmetric] point_scalar_of scalar_valid_def)

lemma mark_is: "(point c = special_mark m) = (c = scalar_of (special_mark m))"
  by (cases m) (simp_all add: special_mark_def point_is scalar_valid_def)

lemma gt_is: "(point c = 62) = (c = scalar_of 62)"
  by (simp add: point_is scalar_valid_def)

lemma mark_gt: "scalar_of (special_mark m) \<noteq> scalar_of 62"
  by (cases m) (simp_all add: special_mark_def point_inject[symmetric] point_scalar_of scalar_valid_def)

subsection \<open>Searching for a closing marker\<close>

text \<open>Each run state is a suffix of the marker already seen, so its remaining
  scan is the converter's first-occurrence search on the seen scalars followed
  by the unread input.\<close>

lemma find_fail:
  "\<not> hx_prefix pat (x # ys) \<Longrightarrow> hx_find pat (x # ys) = hx_find pat ys"
  by simp

lemma run_find:
  fixes m :: special_mark
  defines "a \<equiv> scalar_of (special_mark m)" and "g \<equiv> scalar_of 62"
  shows "leftover special_step (SRun0 m) xs = hx_find [a,a,g] xs"
    and "leftover special_step (SRun1 m) xs = hx_find [a,a,g] (a # xs)"
    and "leftover special_step (SRun2 m) xs = hx_find [a,a,g] (a # a # xs)"
proof -
  have ag: "a \<noteq> g" using mark_gt by (simp add: a_def g_def)
  have all: "leftover special_step (SRun0 m) xs = hx_find [a,a,g] xs \<and>
      leftover special_step (SRun1 m) xs = hx_find [a,a,g] (a # xs) \<and>
      leftover special_step (SRun2 m) xs = hx_find [a,a,g] (a # a # xs)"
  proof (induction xs)
    case Nil then show ?case by (simp add: hx_prefix_def)
  next
    case (Cons x xs)
    from Cons.IH have i0: "leftover special_step (SRun0 m) xs = hx_find [a,a,g] xs"
      and i1: "leftover special_step (SRun1 m) xs = hx_find [a,a,g] (a # xs)"
      and i2: "leftover special_step (SRun2 m) xs = hx_find [a,a,g] (a # a # xs)" by simp_all
    show ?case
    proof (cases "x = a")
      case True
      then show ?thesis using i0 i1 i2 ag
        by (simp add: leftover_Cons mark_is gt_is a_def[symmetric] g_def[symmetric] hx_prefix_def)
    next
      case False
      show ?thesis
      proof (cases "x = g")
        case True
        then show ?thesis using False i0 i1 i2 ag
          by (simp add: leftover_Cons mark_is gt_is a_def[symmetric] g_def[symmetric] hx_prefix_def)
      next
        case notg: False
        then show ?thesis using notg False i0 i1 i2 ag
          by (simp add: leftover_Cons mark_is gt_is a_def[symmetric] g_def[symmetric] hx_prefix_def)
      qed
    qed
  qed
  then show "leftover special_step (SRun0 m) xs = hx_find [a,a,g] xs"
    "leftover special_step (SRun1 m) xs = hx_find [a,a,g] (a # xs)"
    "leftover special_step (SRun2 m) xs = hx_find [a,a,g] (a # a # xs)" by simp_all
qed


lemma pi_find:
  fixes q g :: scalar
  defines "q \<equiv> scalar_of 63" and "g \<equiv> scalar_of 62"
  shows "leftover special_step SPI0 xs = hx_find [q,g] xs"
    and "leftover special_step SPI1 xs = hx_find [q,g] (q # xs)"
proof -
  have qg: "q \<noteq> g" by (simp add: q_def g_def point_inject[symmetric] point_scalar_of scalar_valid_def)
  have pq: "\<And>c. (point c = 63) = (c = q)" by (simp add: q_def point_is scalar_valid_def)
  have pg: "\<And>c. (point c = 62) = (c = g)" by (simp add: g_def point_is scalar_valid_def)
  have all: "leftover special_step SPI0 xs = hx_find [q,g] xs \<and>
      leftover special_step SPI1 xs = hx_find [q,g] (q # xs)"
  proof (induction xs)
    case Nil then show ?case by (simp add: hx_prefix_def)
  next
    case (Cons x xs)
    from Cons.IH have i0: "leftover special_step SPI0 xs = hx_find [q,g] xs"
      and i1: "leftover special_step SPI1 xs = hx_find [q,g] (q # xs)" by simp_all
    show ?case
    proof (cases "x = q")
      case True
      then show ?thesis using i0 i1 qg by (simp add: leftover_Cons pq pg hx_prefix_def)
    next
      case notq: False
      show ?thesis
      proof (cases "x = g")
        case True
        then show ?thesis using notq i0 i1 qg by (simp add: leftover_Cons pq pg hx_prefix_def)
      next
        case notg: False
        then show ?thesis using notq i0 i1 qg by (simp add: leftover_Cons pq pg hx_prefix_def)
      qed
    qed
  qed
  then show "leftover special_step SPI0 xs = hx_find [q,g] xs"
    "leftover special_step SPI1 xs = hx_find [q,g] (q # xs)" by simp_all
qed

lemma decl_scan:
  "leftover special_step SDecl xs =
    (case dropWhile (\<lambda>e. e \<noteq> hx_gt) xs of [] \<Rightarrow> None | _ # r \<Rightarrow> Some r)"
  by (induction xs) (simp_all add: leftover_Cons hx_point)


lemma ascii_facts:
  "ascii ''<!-->'' = ascii ''<!--'' @ [scalar_of 62]"
  "ascii ''<!--->'' = ascii ''<!--'' @ [scalar_of 45, scalar_of 62]"
  "ascii ''-->'' = [scalar_of 45, scalar_of 45, scalar_of 62]"
  "ascii ''?>'' = [scalar_of 63, scalar_of 62]"
  "ascii '']]>'' = [scalar_of 93, scalar_of 93, scalar_of 62]"
  "length (ascii ''<!--'') = 4"
  "length (ascii ''<?'') = 2"
  "length (ascii ''<![CDATA['') = 9"
  by (simp_all add: ascii_def)

lemma hx_prefix_append: "hx_prefix (A @ B) (A @ r) = hx_prefix B r"
  by (simp add: hx_prefix_def)

lemma hx_prefix_self: "hx_prefix A (A @ r)"
  by (simp add: hx_prefix_def)

lemma dash_is: "(point c = 45) = (c = scalar_of 45)"
  by (simp add: point_is scalar_valid_def)

lemma dash_gt: "scalar_of 45 \<noteq> scalar_of 62"
  by (simp add: point_inject[symmetric] point_scalar_of scalar_valid_def)

lemma step_start:
  "special_step SStart c = (if c = scalar_of 62 then LastEdge
     else if c = scalar_of 45 then NextEdge SStart2 else NextEdge (SRun0 MDash))"
  by (simp add: gt_is dash_is)

lemma step_start2:
  "special_step SStart2 c = (if c = scalar_of 62 then LastEdge
     else if c = scalar_of 45 then NextEdge (SRun2 MDash) else NextEdge (SRun0 MDash))"
  by (simp add: gt_is dash_is)

lemma gt_dash: "scalar_of 62 \<noteq> scalar_of 45"
  using dash_gt by simp

lemma lo_start2:
  "leftover special_step SStart2 (scalar_of 62 # r) = Some r"
  "leftover special_step SStart2 (scalar_of 45 # r) = leftover special_step (SRun2 MDash) r"
  "x \<noteq> scalar_of 62 \<Longrightarrow> x \<noteq> scalar_of 45 \<Longrightarrow>
    leftover special_step SStart2 (x # r) = leftover special_step (SRun0 MDash) r"
  using dash_gt
  by (simp_all only: leftover_Cons step_start2 if_True if_False edge.case dash_gt gt_dash simp_thms)

lemma lo_start:
  "leftover special_step SStart (scalar_of 62 # r) = Some r"
  "leftover special_step SStart (scalar_of 45 # r) = leftover special_step SStart2 r"
  "x \<noteq> scalar_of 62 \<Longrightarrow> x \<noteq> scalar_of 45 \<Longrightarrow>
    leftover special_step SStart (x # r) = leftover special_step (SRun0 MDash) r"
  using dash_gt
  by (simp_all only: leftover_Cons step_start if_True if_False edge.case dash_gt gt_dash simp_thms)

lemma find_skip:
  "\<not> hx_prefix pat (x # ys) \<Longrightarrow> hx_find pat (x # ys) = hx_find pat ys"
  by (rule find_fail)

lemma start2_find:
  "leftover special_step SStart2 r = (if hx_prefix [scalar_of 62] r then Some (drop 1 r)
     else hx_find [scalar_of 45, scalar_of 45, scalar_of 62] (scalar_of 45 # r))"
proof (cases r)
  case Nil
  then show ?thesis by (simp add: hx_prefix_def)
next
  case (Cons x r1)
  have run2: "leftover special_step (SRun2 MDash) r1 =
      hx_find [scalar_of 45, scalar_of 45, scalar_of 62] (scalar_of 45 # scalar_of 45 # r1)"
    using run_find(3)[of MDash r1] by (simp add: special_mark_def)
  have run0: "leftover special_step (SRun0 MDash) r1 =
      hx_find [scalar_of 45, scalar_of 45, scalar_of 62] r1"
    using run_find(1)[of MDash r1] by (simp add: special_mark_def)
  show ?thesis
  proof (cases "x = scalar_of 62")
    case True
    have "hx_prefix [scalar_of 62] (scalar_of 62 # r1)" by (simp add: hx_prefix_def)
    then show ?thesis using True Cons by (simp only: lo_start2(1) if_True) (simp add: hx_prefix_def)
  next
    case notg: False
    have np: "\<not> hx_prefix [scalar_of 62] (x # r1)" using notg by (simp add: hx_prefix_def)
    show ?thesis
    proof (cases "x = scalar_of 45")
      case True
      have np2: "\<not> hx_prefix [scalar_of 45, scalar_of 45, scalar_of 62] (scalar_of 45 # scalar_of 45 # r1) \<or>
          True" by simp
      show ?thesis using Cons True np
        by (simp only: lo_start2(2) run2 if_False)
    next
      case notd: False
      have skip: "\<not> hx_prefix [scalar_of 45, scalar_of 45, scalar_of 62] (scalar_of 45 # x # r1)"
        using notd by (simp add: hx_prefix_def)
      have skip2: "\<not> hx_prefix [scalar_of 45, scalar_of 45, scalar_of 62] (x # r1)"
        using notd by (simp add: hx_prefix_def)
      show ?thesis using Cons np
        by (simp only: lo_start2(3)[OF notg notd] run0 if_False find_skip[OF skip] find_skip[OF skip2])
    qed
  qed
qed

lemma start_find:
  "leftover special_step SStart r = (if hx_prefix [scalar_of 62] r then Some (drop 1 r)
     else if hx_prefix [scalar_of 45, scalar_of 62] r then Some (drop 2 r)
     else hx_find [scalar_of 45, scalar_of 45, scalar_of 62] r)"
proof (cases r)
  case Nil
  then show ?thesis by (simp add: hx_prefix_def)
next
  case (Cons x r1)
  have run0: "leftover special_step (SRun0 MDash) r1 =
      hx_find [scalar_of 45, scalar_of 45, scalar_of 62] r1"
    using run_find(1)[of MDash r1] by (simp add: special_mark_def)
  show ?thesis
  proof (cases "x = scalar_of 62")
    case True
    have "hx_prefix [scalar_of 62] (scalar_of 62 # r1)" by (simp add: hx_prefix_def)
    then show ?thesis using True Cons by (simp only: lo_start(1) if_True) (simp add: hx_prefix_def)
  next
    case notg: False
    have np: "\<not> hx_prefix [scalar_of 62] (x # r1)" using notg by (simp add: hx_prefix_def)
    show ?thesis
    proof (cases "x = scalar_of 45")
      case True
      have eq: "hx_prefix [scalar_of 45, scalar_of 62] (scalar_of 45 # r1) =
          hx_prefix [scalar_of 62] r1" by (simp add: hx_prefix_def)
      show ?thesis using Cons True np
        by (simp only: lo_start(2) start2_find eq if_False; simp)
    next
      case notd: False
      have np2: "\<not> hx_prefix [scalar_of 45, scalar_of 62] (x # r1)"
        using notd by (simp add: hx_prefix_def)
      have skip: "\<not> hx_prefix [scalar_of 45, scalar_of 45, scalar_of 62] (x # r1)"
        using notd by (simp add: hx_prefix_def)
      show ?thesis using Cons np
        by (simp only: lo_start(3)[OF notg notd] run0 if_False np2 find_skip[OF skip])
    qed
  qed
qed

lemma comment_start:
  "leftover special_step SStart r = hx_comment (ascii ''<!--'' @ r)"
  by (simp add: start_find hx_comment_def ascii_facts hx_prefix_append hx_prefix_self)

subsection \<open>Skipping the opening literal\<close>

fun special_cnt_nat :: "special_cnt \<Rightarrow> nat" where
  "special_cnt_nat N1 = 1" | "special_cnt_nat N2 = 2" | "special_cnt_nat N3 = 3"
| "special_cnt_nat N4 = 4" | "special_cnt_nat N5 = 5" | "special_cnt_nat N6 = 6"
| "special_cnt_nat N7 = 7" | "special_cnt_nat N8 = 8" | "special_cnt_nat N9 = 9"

lemma lit_step:
  "leftover special_step (SLit e c) xs = leftover special_step
     (case special_pred c of None \<Rightarrow> special_entry_state e | Some m \<Rightarrow> SLit e m) (drop 1 xs)"
  by (cases xs) (simp_all add: leftover_Cons)

lemma lit_drop:
  "leftover special_step (SLit e c) xs =
     leftover special_step (special_entry_state e) (drop (special_cnt_nat c) xs)"
  by (cases c) (simp_all add: lit_step eval_nat_numeral)

subsection \<open>Initial states agree with the converter's dispatch\<close>

definition special_tag :: "source \<Rightarrow> bool" where
  "special_tag xs = (case xs of c # d # _ \<Rightarrow> c = hx_lt \<and> (ascii_alpha d \<or> d = hx_slash) | _ \<Rightarrow> False)"

lemma sp_pre:
  assumes "length s \<le> 9"
  shows "special_pre s (take 9 xs) = hx_prefix (ascii s) xs"
  using assms by (simp add: special_pre_def hx_prefix_def ascii_def min_def)

lemma init_unfold:
  "special_initial (take 9 (c # d # r)) =
    (if point c \<noteq> 60 then SDead
     else if point d = 63 then SLit EnPI N2
     else if point d = 33 then
       (if hx_prefix (ascii ''<![CDATA['') (c # d # r) then SLit EnCdata N9
        else if hx_prefix (ascii ''<!--'') (c # d # r) then SLit EnComment N4
        else (case r of e # _ \<Rightarrow> if ascii_alpha e then SLit EnDecl N3 else SDead | [] \<Rightarrow> SDead))
     else SDead)"
proof -
  have t: "take 9 (c # d # r) = c # d # take 7 r" by simp
  have p1: "special_pre ''<![CDATA['' (c # d # take 7 r) = hx_prefix (ascii ''<![CDATA['') (c # d # r)"
    using sp_pre[of "''<![CDATA[''" "c # d # r"] unfolding t by simp
  have p2: "special_pre ''<!--'' (c # d # take 7 r) = hx_prefix (ascii ''<!--'') (c # d # r)"
    using sp_pre[of "''<!--''" "c # d # r"] unfolding t by simp
  have e: "(case take 7 r of e # _ \<Rightarrow> if ascii_alpha e then SLit EnDecl N3 else SDead | [] \<Rightarrow> SDead) =
      (case r of e # _ \<Rightarrow> if ascii_alpha e then SLit EnDecl N3 else SDead | [] \<Rightarrow> SDead)"
    by (cases r) simp_all
  show ?thesis unfolding special_initial_def t by (simp only: list.case p1 p2 e)
qed

lemma lex_unfold:
  "hx_lexeme_end (c # d # r) =
    (if c \<noteq> hx_lt then None
     else if ascii_alpha d then hx_open (c # d # r)
     else if d = hx_slash then hx_close (c # d # r)
     else if d = hx_quest then hx_pi (c # d # r)
     else if d = hx_bang then
       (if hx_prefix (ascii ''<![CDATA['') (c # d # r) then hx_cdata (c # d # r)
        else if hx_prefix (ascii ''<!--'') (c # d # r) then hx_comment (c # d # r)
        else hx_decl (c # d # r))
     else None)"
  by (simp only: hx_lexeme_end_def list.case)

lemma alpha_punct:
  "ascii_alpha d \<Longrightarrow> point d \<noteq> 63 \<and> point d \<noteq> 33 \<and> point d \<noteq> 47"
  unfolding ascii_alpha_def by arith

lemma hx_prefix_split: "hx_prefix A xs \<Longrightarrow> xs = A @ drop (length A) xs"
  by (metis append_take_drop_id hx_prefix_def)

lemma dead_none: "leftover special_step SDead xs = None"
  by (cases xs) (simp_all add: leftover_Cons)

subsection \<open>The four lexemes\<close>

lemma lexeme_pi:
  assumes "point c = 60" "point d = 63"
  shows "leftover special_step (SLit EnPI N2) (c # d # r) = hx_pi (c # d # r)"
proof -
  have c: "c = scalar_of 60" and d: "d = scalar_of 63"
    using assms by (simp_all add: point_is scalar_valid_def)
  have pre: "hx_prefix (ascii ''<?'') (c # d # r)"
    by (simp add: hx_prefix_def ascii_def c d)
  show ?thesis
    by (simp only: lit_drop special_entry_state.simps special_cnt_nat.simps)
      (simp add: pi_find hx_pi_def pre ascii_facts)
qed

lemma lexeme_cdata:
  assumes "hx_prefix (ascii ''<![CDATA['') xs"
  shows "leftover special_step (SLit EnCdata N9) xs = hx_cdata xs"
proof -
  have "leftover special_step (SRun0 MBracket) (drop 9 xs) =
      hx_find [scalar_of 93, scalar_of 93, scalar_of 62] (drop 9 xs)"
    using run_find(1)[of MBracket "drop 9 xs"] by (simp add: special_mark_def)
  then show ?thesis
    by (simp only: lit_drop special_entry_state.simps special_cnt_nat.simps)
      (simp add: hx_cdata_def assms ascii_facts)
qed

lemma lexeme_comment:
  "leftover special_step (SLit EnComment N4) xs = hx_comment (ascii ''<!--'' @ drop 4 xs)"
  by (simp only: lit_drop special_entry_state.simps special_cnt_nat.simps comment_start)

lemma lexeme_comment_xs:
  assumes "hx_prefix (ascii ''<!--'') xs"
  shows "leftover special_step (SLit EnComment N4) xs = hx_comment xs"
proof -
  have eq: "xs = ascii ''<!--'' @ drop 4 xs" using hx_prefix_split[OF assms] by (simp add: ascii_facts)
  show ?thesis by (simp only: lexeme_comment) (rule arg_cong[where f=hx_comment], rule sym, rule eq)
qed

lemma lexeme_decl:
  assumes "point c = 60" "point d = 33" "ascii_alpha e"
  shows "leftover special_step (SLit EnDecl N3) (c # d # e # r) = hx_decl (c # d # e # r)"
proof -
  have c: "c = hx_lt" and d: "d = hx_bang" using assms by (simp_all add: hx_point)
  show ?thesis
    by (simp only: lit_drop special_entry_state.simps special_cnt_nat.simps)
      (simp add: decl_scan hx_decl_def c d assms(3))
qed

lemma no_decl:
  assumes "point c = 60" "point d = 33" "\<not> ascii_alpha e"
  shows "hx_decl (c # d # e # r) = None"
  using assms by (simp add: hx_decl_def hx_point)

subsection \<open>Dispatch\<close>

lemma special_lt_case:
  assumes lt: "point c = 60"
  shows "leftover special_step (special_initial (take 9 (c # d # r))) (c # d # r) =
    (if special_tag (c # d # r) then None else hx_lexeme_end (c # d # r))"
proof -
  have c: "c = hx_lt" using lt by (simp add: hx_point)
  have tag: "special_tag (c # d # r) = (ascii_alpha d \<or> d = hx_slash)"
    by (simp add: special_tag_def c)
  show ?thesis
  proof (cases "ascii_alpha d")
    case True
    have n63: "point d \<noteq> 63" and n33: "point d \<noteq> 33" using alpha_punct[OF True] by simp_all
    have i: "special_initial (take 9 (c # d # r)) = SDead"
      by (simp only: init_unfold, simp add: lt n63 n33)
    show ?thesis unfolding i using True by (simp add: tag dead_none)
  next
    case notalpha: False
    show ?thesis
    proof (cases "point d = 47")
      case True
      have n63: "point d \<noteq> 63" and n33: "point d \<noteq> 33" using True by simp_all
      have i: "special_initial (take 9 (c # d # r)) = SDead"
        by (simp only: init_unfold, simp add: lt n63 n33)
      have ds: "d = hx_slash" using True by (simp add: hx_point)
      have tg: "special_tag (c # d # r)" using tag ds by simp
      show ?thesis unfolding i by (simp only: tg if_True dead_none)
    next
      case notslash: False
      have nsl: "d \<noteq> hx_slash" using notslash by (simp add: hx_point)
      have nal: "\<not> (ascii_alpha d \<or> d = hx_slash)" using notalpha nsl by simp
      show ?thesis
      proof (cases "point d = 63")
        case True
        have dq: "d = hx_quest" using True by (simp add: hx_point)
        have pi: "hx_lexeme_end (c # d # r) = hx_pi (c # d # r)"
          using nal dq by (simp add: lex_unfold c)
        have i: "special_initial (take 9 (c # d # r)) = SLit EnPI N2"
          by (simp only: init_unfold, simp add: lt True)
        show ?thesis unfolding i using nal lt True by (simp only: tag pi if_False lexeme_pi)
      next
        case notq: False
        show ?thesis
        proof (cases "point d = 33")
          case bang: True
          have db: "d = hx_bang" using bang by (simp add: hx_point)
          have nq: "d \<noteq> hx_quest" using notq by (simp add: hx_point)
          have lex: "hx_lexeme_end (c # d # r) =
            (if hx_prefix (ascii ''<![CDATA['') (c # d # r) then hx_cdata (c # d # r)
             else if hx_prefix (ascii ''<!--'') (c # d # r) then hx_comment (c # d # r)
             else hx_decl (c # d # r))"
            using nal nq db by (simp add: lex_unfold c)
          show ?thesis
          proof (cases "hx_prefix (ascii ''<![CDATA['') (c # d # r)")
            case True
            have i: "special_initial (take 9 (c # d # r)) = SLit EnCdata N9"
              by (simp only: init_unfold, simp add: lt bang notq True)
            show ?thesis unfolding i using nal True by (simp only: tag lex if_False if_True lexeme_cdata)
          next
            case nocd: False
            show ?thesis
            proof (cases "hx_prefix (ascii ''<!--'') (c # d # r)")
              case True
              have i: "special_initial (take 9 (c # d # r)) = SLit EnComment N4"
                by (simp only: init_unfold, simp add: lt bang notq nocd True)
              show ?thesis unfolding i using nal True nocd
                by (simp only: tag lex if_False if_True lexeme_comment_xs)
            next
              case nocm: False
              have lex2: "hx_lexeme_end (c # d # r) = hx_decl (c # d # r)"
                using lex nocd nocm by simp
              show ?thesis
              proof (cases r)
                case Nil
                have i: "special_initial (take 9 (c # d # r)) = SDead"
                  by (simp only: init_unfold, simp add: lt bang notq nocd[unfolded Nil] nocm[unfolded Nil] Nil)
                have "hx_decl (c # d # r) = None" using Nil by (simp add: hx_decl_def)
                then show ?thesis unfolding i using nal by (simp only: tag lex2 if_False dead_none)
              next
                case (Cons e r2)
                show ?thesis
                proof (cases "ascii_alpha e")
                  case True
                  have i: "special_initial (take 9 (c # d # r)) = SLit EnDecl N3"
                    by (simp only: init_unfold, simp add: lt bang notq nocd[unfolded Cons] nocm[unfolded Cons] Cons True)
                  show ?thesis unfolding i using nal Cons lt bang
                    by (simp only: tag[unfolded Cons] lex2[unfolded Cons] if_False lexeme_decl[OF lt bang True])
                next
                  case False
                  have i: "special_initial (take 9 (c # d # r)) = SDead"
                    by (simp only: init_unfold, simp add: lt bang notq nocd[unfolded Cons] nocm[unfolded Cons] Cons False)
                  show ?thesis unfolding i using nal Cons lt bang False
                    by (simp only: tag[unfolded Cons] lex2[unfolded Cons] if_False dead_none no_decl[OF lt bang False])
                qed
              qed
            qed
          qed
        next
          case notb: False
          have nb: "d \<noteq> hx_bang" using notb by (simp add: hx_point)
          have nq: "d \<noteq> hx_quest" using notq by (simp add: hx_point)
          have lex: "hx_lexeme_end (c # d # r) = None"
            using nal nq nb by (simp add: lex_unfold c)
          have i: "special_initial (take 9 (c # d # r)) = SDead"
            by (simp only: init_unfold, simp add: lt notq notb)
          show ?thesis unfolding i using nal by (simp only: tag lex if_False dead_none)
        qed
      qed
    qed
  qed
qed

theorem special_leftover:
  "leftover special_step (special_initial (take 9 xs)) xs =
    (if special_tag xs then None else hx_lexeme_end xs)"
proof (cases xs)
  case Nil
  then show ?thesis by (simp add: special_initial_def hx_lexeme_end_def special_tag_def)
next
  case (Cons c r0)
  show ?thesis
  proof (cases r0)
    case Nil
    then show ?thesis using Cons
      by (simp add: special_initial_def hx_lexeme_end_def special_tag_def dead_none)
  next
    case (Cons d r)
    show ?thesis
    proof (cases "point c = 60")
      case True
      show ?thesis unfolding \<open>xs = c # r0\<close> \<open>r0 = d # r\<close> by (rule special_lt_case[OF True])
    next
      case False
      have c: "c \<noteq> hx_lt" using False by (simp add: hx_point)
      have lhs: "leftover special_step (special_initial (take 9 (c # d # r))) (c # d # r) = None"
        by (simp only: init_unfold False dead_none simp_thms if_True)
      have rhs: "(if special_tag (c # d # r) then None else hx_lexeme_end (c # d # r)) = None"
        by (simp add: special_tag_def lex_unfold c)
      show ?thesis unfolding \<open>xs = c # r0\<close> \<open>r0 = d # r\<close> using lhs rhs by simp
    qed
  qed
qed

subsection \<open>Operational consequences\<close>

corollary special_recognize_token:
  assumes "\<not> special_tag xs"
  shows "recognize special_step (special_initial (take 9 xs)) xs = html_token xs"
proof (cases "hx_lexeme_end xs")
  case None
  then show ?thesis using assms special_leftover[of xs]
    by (simp add: recognized_slice[of special_step _ xs] html_token_def)
next
  case (Some z)
  have lo: "leftover special_step (special_initial (take 9 xs)) xs = Some z"
    using assms Some special_leftover[of xs] by simp
  have eq: "xs = take (length xs - length z) xs @ z" using leftover_suffix[OF lo] by simp
  have dz: "drop (length xs - length z) xs = z" by (subst eq) simp
  show ?thesis using lo Some dz
    by (simp add: recognized_slice[of special_step _ xs] html_token_def)
qed

theorem special_script_agreement:
  assumes "distinct [i,j,u]" and "\<And>q. get (put q) = q" and "0 < n"
    and "s u = []" "s j = []" and "length xs \<le> n"
    and "s i = map enc xs" and "\<And>c. dec (enc c) = c"
  shows "runs n (special_script i j u put get dec) s []
    (if special_tag xs then s
     else case hx_lexeme_end xs of None \<Rightarrow> s
       | Some z \<Rightarrow> s(i := map enc z, j := rev (map enc (take (length xs - length z) xs))))"
proof -
  have "runs n (special_script i j u put get dec) s []
    (case leftover special_step (special_initial (take 9 xs)) xs of None \<Rightarrow> s
     | Some z \<Rightarrow> s(i := map enc z, j := rev (map enc (take (length xs - length z) xs))))"
    by (rule special_script_runs[OF assms])
  then show ?thesis by (cases "special_tag xs") (simp_all add: special_leftover)
qed

end
