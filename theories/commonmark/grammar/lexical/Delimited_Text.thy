theory Delimited_Text
  imports Lookahead_Window RTG.RTG_Syntax
begin

section \<open>Delimited destinations and titles on a private scalar bank\<close>

text \<open>The two readers share one scanner. It moves raw scalars from the source
  lane to the body lane, so the body lane holds the reversed prefix, and it stops
  at the first delimiter, at a forbidden scalar, or at the end. An escape needs a
  window of two scalars; the window is restored before the control branches.
  The flag lane is the only status: the scanner raises a success mark after
  consuming a delimiter and raises a failure mark for a forbidden scalar or a lone
  backslash. The lanes below are private to these phrases.\<close>

datatype qd_lane = QdSrc | QdBody | QdFlag | QdSpare

instance qd_lane :: finite
proof
  have "UNIV = set [QdSrc, QdBody, QdFlag, QdSpare]"
    by (auto; case_tac x; auto)
  then show "finite (UNIV :: qd_lane set)" by (metis finite_set)
qed

type_synonym qd_store = "(qd_lane, scalar) store"
type_synonym qd_phrase = "(qd_lane, scalar,scalar) phrase"

definition qd_blank :: qd_store where
  "qd_blank = (\<lambda>_. [])"

definition qd_input :: "source \<Rightarrow> qd_store" where
  "qd_input xs = qd_blank(QdSrc := xs)"

subsection \<open>Scanner semantics\<close>

text \<open>@{text "qd_walk k bad acc xs"} returns the status lane, the new body lane and
  the new source lane. A scalar with code @{text k} ends the scan before the checks
  for forbidden scalars and escapes.\<close>

fun qd_walk :: "nat \<Rightarrow> (scalar \<Rightarrow> bool) \<Rightarrow> source \<Rightarrow> source \<Rightarrow>
    scalar list \<times> source \<times> source" where
  "qd_walk k bad acc [] = ([], acc, [])"
| "qd_walk k bad acc (c # cs) =
    (if point c = k then ([scalar_of 1], acc, cs)
     else if bad c then ([scalar_of 0], acc, c # cs)
     else if point c = 92 then
       (case cs of
          d # ds \<Rightarrow> if ascii_punct d then qd_walk k bad (d # c # acc) ds
                    else qd_walk k bad (c # acc) cs
        | [] \<Rightarrow> ([scalar_of 0], acc, [c]))
     else qd_walk k bad (c # acc) cs)"

rtg_render qd_sift :: "scalar list \<times> source \<times> source \<Rightarrow> scalar list \<times> source \<times> source" where
  "qd_sift w" ::=
    "(if fst w = [scalar_of 1] then w else ([], snd w))"
rtg_end

definition qd_land :: "qd_store \<Rightarrow> scalar list \<times> source \<times> source \<Rightarrow> qd_store" where
  "qd_land s w = s(QdSrc := snd (snd w), QdBody := fst (snd w), QdFlag := fst w)"

rtg_render qd_body :: "nat \<Rightarrow> (scalar \<Rightarrow> bool) \<Rightarrow> source \<Rightarrow> (source \<times> source) option" where
  "qd_body k bad xs" ::=
    "(case qd_walk k bad [] xs of (fl, a, r) \<Rightarrow>
      if fl = [scalar_of 1] then Some (rev a, r) else None)"
rtg_end

lemma scalar_of_01: "scalar_of 0 \<noteq> scalar_of 1"
  by (simp add: point_inject[symmetric] point_scalar_of scalar_valid_def)

lemma qd_walk_flag:
  "fst (qd_walk k bad acc xs) = [] \<or> fst (qd_walk k bad acc xs) = [scalar_of 0] \<or>
   fst (qd_walk k bad acc xs) = [scalar_of 1]"
proof (induction k bad acc xs rule: qd_walk.induct)
  case (1 k bad acc) then show ?case by simp
next
  case (2 k bad acc c cs)
  show ?case
    unfolding qd_walk.simps(2)[of k bad acc c cs]
    using 2
    by (auto simp del: qd_walk.simps(2) split: if_splits list.splits)
qed

lemma qd_walk_split:
  "qd_walk k bad acc xs = (fl, a, r) \<Longrightarrow>
    (fl = [scalar_of 1] \<longrightarrow> (\<exists>c. point c = k \<and> rev a @ c # r = rev acc @ xs)) \<and>
    (fl \<noteq> [scalar_of 1] \<longrightarrow> rev a @ r = rev acc @ xs)"
proof (induction k bad acc xs arbitrary: fl a r rule: qd_walk.induct)
  case (1 k bad acc) then show ?case by simp
next
  case (2 k bad acc c cs)
  note IH = 2(1-3)
  have w: "qd_walk k bad acc (c # cs) = (fl, a, r)" by fact
  show ?case
  proof (cases "point c = k")
    case True
    then show ?thesis using w by (auto simp: qd_walk.simps(2)[of k bad acc c cs])
  next
    case nk: False
    show ?thesis
    proof (cases "bad c")
      case True
      then show ?thesis using w nk scalar_of_01
        by (auto simp: qd_walk.simps(2)[of k bad acc c cs])
    next
      case nb: False
      show ?thesis
      proof (cases "point c = 92")
        case esc: True
        show ?thesis
        proof (cases cs)
          case Nil
          then show ?thesis using w nk nb esc scalar_of_01
            by (auto simp: qd_walk.simps(2)[of k bad acc c cs])
        next
          case (Cons d ds)
          show ?thesis
          proof (cases "ascii_punct d")
            case True
            have w': "qd_walk k bad (d # c # acc) ds = (fl, a, r)"
              using w nk nb esc Cons True by (simp add: qd_walk.simps(2)[of k bad acc c cs])
            show ?thesis using IH(1)[OF nk nb esc Cons True w'] Cons by simp
          next
            case False
            have w': "qd_walk k bad (c # acc) cs = (fl, a, r)"
              using w nk nb esc Cons False by (simp add: qd_walk.simps(2)[of k bad acc c cs])
            show ?thesis using IH(2)[OF nk nb esc Cons False w'] Cons by simp
          qed
        qed
      next
        case ne: False
        have w': "qd_walk k bad (c # acc) cs = (fl, a, r)"
          using w nk nb ne by (simp add: qd_walk.simps(2)[of k bad acc c cs])
        show ?thesis using IH(3)[OF nk nb ne w'] by simp
      qed
    qed
  qed
qed

subsection \<open>Scanner production\<close>

rtg_fragment qd_escape :: "scalar list \<Rightarrow> qd_phrase" where
  "qd_escape ys" ::=
    case_top "ys"
      on "[_, d]" (
        when_top "ascii_punct d" (\<open>move1 QdSrc QdBody\<close> \<open>move1 QdSrc QdBody\<close>)
        otherwise_top (\<open>move1 QdSrc QdBody\<close>))
      on "_" (push "QdFlag" "scalar_of 0")
rtg_end

rtg_fragment qd_branch :: "nat \<Rightarrow> (scalar \<Rightarrow> bool) \<Rightarrow> scalar \<Rightarrow> qd_phrase" where
  "qd_branch k bad x" ::=
    when_top "point x = k" (
      pop "QdSrc" push "QdFlag" "scalar_of 1"
    ) otherwise_top (
    when_top "bad x" (
      push "QdFlag" "scalar_of 0"
    ) otherwise_top (
    when_top "point x = 92" (
      \<open>window QdSrc 2 qd_escape\<close>
    ) otherwise_top (
      \<open>move1 QdSrc QdBody\<close>)))
rtg_end

rtg_fragment qd_step :: "nat \<Rightarrow> (scalar \<Rightarrow> bool) \<Rightarrow> qd_phrase" where
  "qd_step k bad" ::=
    inspect "h" (
      case_top "h QdSrc"
        on "None" (empty)
        on "Some x" (\<open>qd_branch k bad x\<close>))
rtg_end

rtg_predicate qd_go :: "(qd_lane, scalar) tops \<Rightarrow> bool" where
  "qd_go h" ::=
    "(h QdFlag = None \<and> h QdSrc \<noteq> None)"
rtg_end

rtg_fragment qd_settle :: "qd_phrase" where
  "qd_settle" ::=
    inspect "h" (
      case_top "h QdFlag"
        on "Some f" (when_top "f = scalar_of 1" (empty) otherwise_top (pop "QdFlag"))
        on "None" (empty))
rtg_end

rtg_fragment qd_scan :: "nat \<Rightarrow> (scalar \<Rightarrow> bool) \<Rightarrow> qd_phrase" where
  "qd_scan k bad" ::=
    while "qd_go" decreases "QdSrc" (\<open>qd_step k bad\<close>) qd_settle
rtg_end

lemma qd_step_derives:
  assumes "s QdSrc = c # cs" "derives n (qd_branch k bad c) s out t"
  shows "derives n (qd_step k bad) s out t"
  unfolding qd_step_def by (rule derives.inspect) (use assms in \<open>simp add: peek_def\<close>)

lemma qd_loop_step:
  assumes "s QdFlag = []" "s QdSrc = c # cs" "derives n (qd_step k bad) s [] t"
    "derives n (Repeat (Consume QdSrc) qd_go (qd_step k bad)) t out z"
    "t QdFlag = [] \<Longrightarrow> length (t QdSrc) < length (s QdSrc)"
  shows "derives n (Repeat (Consume QdSrc) qd_go (qd_step k bad)) s out z"
proof (rule derives_more0[OF _ assms(3,4)])
  show "qd_go (peek s)" using assms(1,2) by (simp add: qd_go_def peek_def)
  show "qd_go (peek t) \<Longrightarrow> decreases (Consume QdSrc) s t"
    using assms(5) by (simp add: qd_go_def peek_def split: list.splits)
qed

lemma qd_loop_end:
  assumes "s QdFlag = []" "s QdSrc = c # cs" "derives n (qd_step k bad) s [] t" "t QdFlag \<noteq> []"
  shows "derives n (Repeat (Consume QdSrc) qd_go (qd_step k bad)) s [] t"
proof -
  obtain f fs where tf: "t QdFlag = f # fs" using assms(4) by (cases "t QdFlag") auto
  show ?thesis
    by (rule qd_loop_step[OF assms(1,2,3)], rule derives.stop) (simp_all add: qd_go_def peek_def tf)
qed

lemma qd_branch_close: "point c = k \<Longrightarrow> qd_branch k bad c = Discard QdSrc ;; Store QdFlag (scalar_of 1)"
  by (simp add: qd_branch_def)

lemma qd_branch_bad: "point c \<noteq> k \<Longrightarrow> bad c \<Longrightarrow> qd_branch k bad c = Store QdFlag (scalar_of 0)"
  by (simp add: qd_branch_def)

lemma qd_branch_esc:
  "point c \<noteq> k \<Longrightarrow> \<not> bad c \<Longrightarrow> point c = 92 \<Longrightarrow> qd_branch k bad c = window QdSrc 2 qd_escape"
  by (simp add: qd_branch_def)

lemma qd_branch_plain:
  "point c \<noteq> k \<Longrightarrow> \<not> bad c \<Longrightarrow> point c \<noteq> 92 \<Longrightarrow> qd_branch k bad c = move1 QdSrc QdBody"
  by (simp add: qd_branch_def)

lemma qd_close_derives:
  assumes "s QdSrc = c # cs" "point c = k" "0 < n" "s QdFlag = []"
  shows "derives n (qd_branch k bad c) s [] (s(QdSrc := cs, QdFlag := [scalar_of 1]))"
proof -
  have a: "derives n (Discard QdSrc) s [] (s(QdSrc := cs))" using assms(1) by (rule derives.toss)
  have b: "derives n (Store QdFlag (scalar_of 1)) (s(QdSrc := cs)) []
      ((s(QdSrc := cs))(QdFlag := scalar_of 1 # (s(QdSrc := cs)) QdFlag))"
    by (rule derives.put) (use assms in simp)
  have eq: "(s(QdSrc := cs))(QdFlag := scalar_of 1 # (s(QdSrc := cs)) QdFlag) =
      s(QdSrc := cs, QdFlag := [scalar_of 1])"
    using assms(4) by (auto simp: fun_eq_iff)
  show ?thesis using derives_seq0[OF a b] eq by (simp only: qd_branch_close[where c=c and k=k and bad=bad, OF assms(2)])
qed

lemma qd_bad_derives:
  assumes "point c \<noteq> k" "bad c" "0 < n" "s QdFlag = []"
  shows "derives n (qd_branch k bad c) s [] (s(QdFlag := [scalar_of 0]))"
proof -
  have b: "derives n (Store QdFlag (scalar_of 0)) s [] (s(QdFlag := scalar_of 0 # s QdFlag))"
    by (rule derives.put) (use assms in simp)
  show ?thesis using b assms(4) by (simp only: qd_branch_bad[where c=c and k=k and bad=bad, OF assms(1,2)])
qed

lemma qd_lone_derives:
  assumes "s QdSrc = [c]" "point c \<noteq> k" "\<not> bad c" "point c = 92" "0 < n" "s QdFlag = []"
    "length (s QdSrc) \<le> n"
  shows "derives n (qd_branch k bad c) s [] (s(QdFlag := [scalar_of 0]))"
proof -
  have b: "derives n (Store QdFlag (scalar_of 0)) s [] (s(QdFlag := scalar_of 0 # s QdFlag))"
    by (rule derives.put) (use assms in simp)
  have e: "derives n (qd_escape (take 2 (s QdSrc))) s [] (s(QdFlag := [scalar_of 0]))"
    using b assms(1,6) by (simp add: qd_escape_def)
  show ?thesis
    by (simp only: qd_branch_esc[where c=c and k=k and bad=bad, OF assms(2,3,4)])
      (rule window_derives[where s=s and i=QdSrc and n=n and k=qd_escape and m=2, OF assms(7) e])
qed

lemma qd_pair_derives:
  assumes "s QdSrc = c # d # ds" "point c \<noteq> k" "\<not> bad c" "point c = 92" "ascii_punct d"
    "length (s QdSrc) + length (s QdBody) \<le> n"
  shows "derives n (qd_branch k bad c) s []
    (s(QdSrc := ds, QdBody := d # c # s QdBody))"
proof -
  let ?s1 = "s(QdSrc := d # ds, QdBody := c # s QdBody)"
  have a: "derives n (move1 QdSrc QdBody) s [] ?s1"
    by (rule move1_derives) (use assms in auto)
  have b: "derives n (move1 QdSrc QdBody) ?s1 [] (?s1(QdSrc := ds, QdBody := d # ?s1 QdBody))"
    by (rule move1_derives) (use assms in auto)
  have eq: "?s1(QdSrc := ds, QdBody := d # ?s1 QdBody) = s(QdSrc := ds, QdBody := d # c # s QdBody)"
    by (auto simp: fun_eq_iff)
  have e: "derives n (qd_escape (take 2 (s QdSrc))) s [] (s(QdSrc := ds, QdBody := d # c # s QdBody))"
    using derives_seq0[OF a b] eq assms(1,5) by (simp add: qd_escape_def)
  have len: "length (s QdSrc) \<le> n" using assms(6) by simp
  show ?thesis
    by (simp only: qd_branch_esc[where c=c and k=k and bad=bad, OF assms(2,3,4)])
      (rule window_derives[where s=s and i=QdSrc and n=n and k=qd_escape and m=2, OF len e])
qed

lemma qd_skew_derives:
  assumes "s QdSrc = c # d # ds" "point c \<noteq> k" "\<not> bad c" "point c = 92" "\<not> ascii_punct d"
    "length (s QdSrc) + length (s QdBody) \<le> n"
  shows "derives n (qd_branch k bad c) s []
    (s(QdSrc := d # ds, QdBody := c # s QdBody))"
proof -
  have a: "derives n (move1 QdSrc QdBody) s [] (s(QdSrc := d # ds, QdBody := c # s QdBody))"
    by (rule move1_derives) (use assms in auto)
  have e: "derives n (qd_escape (take 2 (s QdSrc))) s [] (s(QdSrc := d # ds, QdBody := c # s QdBody))"
    using a assms(1,5) by (simp add: qd_escape_def)
  have len: "length (s QdSrc) \<le> n" using assms(6) by simp
  show ?thesis
    by (simp only: qd_branch_esc[where c=c and k=k and bad=bad, OF assms(2,3,4)])
      (rule window_derives[where s=s and i=QdSrc and n=n and k=qd_escape and m=2, OF len e])
qed

lemma qd_plain_derives:
  assumes "s QdSrc = c # cs" "point c \<noteq> k" "\<not> bad c" "point c \<noteq> 92"
    "length (s QdSrc) + length (s QdBody) \<le> n"
  shows "derives n (qd_branch k bad c) s [] (s(QdSrc := cs, QdBody := c # s QdBody))"
proof -
  have a: "derives n (move1 QdSrc QdBody) s [] (s(QdSrc := cs, QdBody := c # s QdBody))"
    by (rule move1_derives) (use assms in auto)
  show ?thesis using a by (simp only: qd_branch_plain[where c=c and k=k and bad=bad, OF assms(2,3,4)])
qed

lemma qd_land_absorb: "qd_land (s(QdSrc := a, QdBody := b)) w = qd_land s w"
  by (auto simp: qd_land_def fun_eq_iff)

lemma qd_land_absorb_flag: "qd_land (s(QdFlag := a)) w = qd_land s w"
  by (auto simp: qd_land_def fun_eq_iff)

lemma qd_land_absorb_src: "qd_land (s(QdSrc := a)) w = qd_land s w"
  by (auto simp: qd_land_def fun_eq_iff)

lemma qd_loop_derives:
  assumes "0 < n" "s QdFlag = []" "s QdSrc = xs" "s QdBody = acc" "length xs + length acc \<le> n"
  shows "derives n (Repeat (Consume QdSrc) qd_go (qd_step k bad)) s [] (qd_land s (qd_walk k bad acc xs))"
  using assms
proof (induction k bad acc xs arbitrary: s rule: qd_walk.induct)
  case (1 k bad acc)
  have stop: "derives n (Repeat (Consume QdSrc) qd_go (qd_step k bad)) s [] s"
    by (rule derives.stop) (simp add: qd_go_def peek_def 1)
  have eq: "qd_land s (qd_walk k bad acc []) = s"
    using 1 by (auto simp: qd_land_def fun_eq_iff)
  show ?case using stop eq by simp
next
  case (2 k bad acc c cs)
  note IH = 2(1-3)
  note P = 2(4-8)
  have sf: "s QdFlag = []" and ss: "s QdSrc = c # cs" and sb: "s QdBody = acc"
    and room: "length (c # cs) + length acc \<le> n" and npos: "0 < n" using P by simp_all
  have lens: "length (s QdSrc) + length (s QdBody) \<le> n" using room ss sb by simp
  show ?case
  proof (cases "point c = k")
    case True
    let ?t = "s(QdSrc := cs, QdFlag := [scalar_of 1])"
    have st: "derives n (qd_step k bad) s [] ?t"
      by (rule qd_step_derives[OF ss qd_close_derives[where k=k and bad=bad and c=c and s=s and n=n, OF ss True npos sf]])
    have run: "derives n (Repeat (Consume QdSrc) qd_go (qd_step k bad)) s [] ?t"
      by (rule qd_loop_end[OF sf ss st]) simp
    have eq: "?t = qd_land s (qd_walk k bad acc (c # cs))"
      using True sb sf by (auto simp: qd_walk.simps(2)[of k bad acc c cs] qd_land_def fun_eq_iff)
    show ?thesis using run eq by simp
  next
    case nk: False
    show ?thesis
    proof (cases "bad c")
      case True
      let ?t = "s(QdFlag := [scalar_of 0])"
      have st: "derives n (qd_step k bad) s [] ?t"
        by (rule qd_step_derives[OF ss qd_bad_derives[where k=k and bad=bad and c=c and s=s and n=n, OF nk True npos sf]])
      have run: "derives n (Repeat (Consume QdSrc) qd_go (qd_step k bad)) s [] ?t"
        by (rule qd_loop_end[OF sf ss st]) simp
      have eq: "?t = qd_land s (qd_walk k bad acc (c # cs))"
        using nk True sb ss by (auto simp: qd_walk.simps(2)[of k bad acc c cs] qd_land_def fun_eq_iff)
      show ?thesis using run eq by simp
    next
      case nb: False
      show ?thesis
      proof (cases "point c = 92")
        case esc: True
        show ?thesis
        proof (cases cs)
          case Nil
          let ?t = "s(QdFlag := [scalar_of 0])"
          have one: "s QdSrc = [c]" using ss Nil by simp
          have len: "length (s QdSrc) \<le> n" using lens by simp
          have st: "derives n (qd_step k bad) s [] ?t"
            by (rule qd_step_derives[OF ss qd_lone_derives[where k=k and bad=bad and c=c and s=s and n=n, OF one nk nb esc npos sf len]])
          have run: "derives n (Repeat (Consume QdSrc) qd_go (qd_step k bad)) s [] ?t"
            by (rule qd_loop_end[OF sf ss st]) simp
          have eq: "?t = qd_land s (qd_walk k bad acc (c # cs))"
            using nk nb esc Nil sb ss
            by (auto simp: qd_walk.simps(2)[of k bad acc c cs] qd_land_def fun_eq_iff)
          show ?thesis using run eq by simp
        next
          case (Cons d ds)
          have sd: "s QdSrc = c # d # ds" using ss Cons by simp
          show ?thesis
          proof (cases "ascii_punct d")
            case True
            let ?t = "s(QdSrc := ds, QdBody := d # c # s QdBody)"
            have st: "derives n (qd_step k bad) s [] ?t"
              by (rule qd_step_derives[OF ss qd_pair_derives[where k=k and bad=bad and c=c and s=s and n=n, OF sd nk nb esc True lens]])
            have ih: "derives n (Repeat (Consume QdSrc) qd_go (qd_step k bad)) ?t [] (qd_land ?t (qd_walk k bad (d # c # acc) ds))"
              by (rule IH(1)[OF nk nb esc Cons True]) (use npos sf sb room Cons in simp_all)
            have eq: "qd_land ?t (qd_walk k bad (d # c # acc) ds) = qd_land s (qd_walk k bad acc (c # cs))"
              using nk nb esc Cons True sb
              by (simp only: qd_land_absorb qd_walk.simps(2)[of k bad acc c cs]) simp
            show ?thesis
            proof (rule qd_loop_step[OF sf ss st])
              show "derives n (Repeat (Consume QdSrc) qd_go (qd_step k bad)) ?t [] (qd_land s (qd_walk k bad acc (c # cs)))" using ih eq  by simp
              show "?t QdFlag = [] \<Longrightarrow> length (?t QdSrc) < length (s QdSrc)" using ss Cons by simp
            qed
          next
            case False
            let ?t = "s(QdSrc := d # ds, QdBody := c # s QdBody)"
            have st: "derives n (qd_step k bad) s [] ?t"
              by (rule qd_step_derives[OF ss qd_skew_derives[where k=k and bad=bad and c=c and s=s and n=n, OF sd nk nb esc False lens]])
            have ih: "derives n (Repeat (Consume QdSrc) qd_go (qd_step k bad)) ?t [] (qd_land ?t (qd_walk k bad (c # acc) cs))"
              by (rule IH(2)[OF nk nb esc Cons False]) (use npos sf sb room Cons in simp_all)
            have eq: "qd_land ?t (qd_walk k bad (c # acc) cs) = qd_land s (qd_walk k bad acc (c # cs))"
              using nk nb esc Cons False sb
              by (simp only: qd_land_absorb qd_walk.simps(2)[of k bad acc c cs]) simp
            show ?thesis
            proof (rule qd_loop_step[OF sf ss st])
              show "derives n (Repeat (Consume QdSrc) qd_go (qd_step k bad)) ?t [] (qd_land s (qd_walk k bad acc (c # cs)))" using ih eq Cons by simp
              show "?t QdFlag = [] \<Longrightarrow> length (?t QdSrc) < length (s QdSrc)" using ss Cons by simp
            qed
          qed
        qed
      next
        case ne: False
        let ?t = "s(QdSrc := cs, QdBody := c # s QdBody)"
        have st: "derives n (qd_step k bad) s [] ?t"
          by (rule qd_step_derives[OF ss qd_plain_derives[where k=k and bad=bad and c=c and s=s and n=n, OF ss nk nb ne lens]])
        have ih: "derives n (Repeat (Consume QdSrc) qd_go (qd_step k bad)) ?t [] (qd_land ?t (qd_walk k bad (c # acc) cs))"
          by (rule IH(3)[OF nk nb ne]) (use npos sf sb room in simp_all)
        have eq: "qd_land ?t (qd_walk k bad (c # acc) cs) = qd_land s (qd_walk k bad acc (c # cs))"
          using nk nb ne sb
          by (simp only: qd_land_absorb qd_walk.simps(2)[of k bad acc c cs]) simp
        show ?thesis
            proof (rule qd_loop_step[OF sf ss st])
              show "derives n (Repeat (Consume QdSrc) qd_go (qd_step k bad)) ?t [] (qd_land s (qd_walk k bad acc (c # cs)))" using ih eq  by simp
              show "?t QdFlag = [] \<Longrightarrow> length (?t QdSrc) < length (s QdSrc)" using ss by simp
            qed
      qed
    qed
  qed
qed

lemma qd_settle_derives:
  assumes "t QdFlag = fl" "fl = [] \<or> fl = [scalar_of 0] \<or> fl = [scalar_of 1]"
  shows "derives n qd_settle t [] (t(QdFlag := (if fl = [scalar_of 1] then fl else [])))"
proof -
  consider "fl = []" | "fl = [scalar_of 0]" | "fl = [scalar_of 1]" using assms(2) by blast
  then show ?thesis
  proof cases
    case 1
    have eq: "t(QdFlag := (if fl = [scalar_of 1] then fl else [])) = t"
      using 1 assms(1) by (auto simp: fun_eq_iff)
    show ?thesis unfolding qd_settle_def eq
      by (rule derives.inspect) (use 1 assms(1) in \<open>simp add: peek_def derives.skip\<close>)
  next
    case 2
    have tf: "t QdFlag = [scalar_of 0]" using 2 assms(1) by simp
    have tos: "derives n (Discard QdFlag) t [] (t(QdFlag := []))" using tf by (rule derives.toss)
    show ?thesis unfolding qd_settle_def
      by (rule derives.inspect) (use 2 tf scalar_of_01 tos in \<open>simp add: peek_def\<close>)
  next
    case 3
    have eq: "t(QdFlag := (if fl = [scalar_of 1] then fl else [])) = t"
      using 3 assms(1) by (auto simp: fun_eq_iff)
    show ?thesis unfolding qd_settle_def eq
      by (rule derives.inspect) (use 3 assms(1) in \<open>simp add: peek_def derives.skip\<close>)
  qed
qed

lemma qd_scan_derives:
  assumes "0 < n" "s QdFlag = []" "length (s QdSrc) + length (s QdBody) \<le> n"
  shows "derives n (qd_scan k bad) s []
    (qd_land s (qd_sift (qd_walk k bad (s QdBody) (s QdSrc))))"
proof -
  obtain fl a r where w: "qd_walk k bad (s QdBody) (s QdSrc) = (fl, a, r)"
    by (cases "qd_walk k bad (s QdBody) (s QdSrc)") auto
  have flag: "fl = [] \<or> fl = [scalar_of 0] \<or> fl = [scalar_of 1]"
    using qd_walk_flag[of k bad "s QdBody" "s QdSrc"] w by simp
  have loop0: "derives n (Repeat (Consume QdSrc) qd_go (qd_step k bad)) s []
      (qd_land s (qd_walk k bad (s QdBody) (s QdSrc)))"
    by (rule qd_loop_derives[where s=s and n=n and xs="s QdSrc" and acc="s QdBody" and k=k and bad=bad])
      (use assms in simp_all)
  have loop: "derives n (Repeat (Consume QdSrc) qd_go (qd_step k bad)) s [] (qd_land s (fl, a, r))"
    using loop0 w by simp
  have tf: "(qd_land s (fl, a, r)) QdFlag = fl" by (simp add: qd_land_def)
  have settle: "derives n qd_settle (qd_land s (fl, a, r)) []
      ((qd_land s (fl, a, r))(QdFlag := (if fl = [scalar_of 1] then fl else [])))"
    by (rule qd_settle_derives[where t="qd_land s (fl, a, r)" and fl=fl and n=n, OF tf flag])
  have eq: "(qd_land s (fl, a, r))(QdFlag := (if fl = [scalar_of 1] then fl else [])) =
      qd_land s (qd_sift (fl, a, r))"
    by (auto simp: qd_land_def qd_sift_def fun_eq_iff)
  show ?thesis unfolding qd_scan_def w using derives_seq0[OF loop settle] eq by simp
qed

rtg_fragment qd_undo :: "scalar \<Rightarrow> qd_phrase" where
  "qd_undo u" ::=
    \<open>drain QdBody QdSrc\<close> push "QdSrc" "u"
rtg_end

lemma qd_undo_derives:
  assumes "length (s QdSrc) + length (s QdBody) < n"
  shows "derives n (qd_undo u) s []
    (s(QdBody := [], QdSrc := u # (rev (s QdBody) @ s QdSrc)))"
proof -
  have d: "derives n (drain QdBody QdSrc) s [] (s(QdBody := [], QdSrc := rev (s QdBody) @ s QdSrc))"
    by (rule drain_derives) (use assms in auto)
  have p: "derives n (Store QdSrc u) (s(QdBody := [], QdSrc := rev (s QdBody) @ s QdSrc)) []
      ((s(QdBody := [], QdSrc := rev (s QdBody) @ s QdSrc))(QdSrc :=
        u # (s(QdBody := [], QdSrc := rev (s QdBody) @ s QdSrc)) QdSrc))"
    by (rule derives.put) (use assms in simp)
  show ?thesis unfolding qd_undo_def using derives_seq0[OF d p] by simp
qed

rtg_fragment qd_open :: "nat \<Rightarrow> (scalar \<Rightarrow> bool) \<Rightarrow> qd_phrase" where
  "qd_open k bad" ::=
    pop "QdSrc" \<open>qd_scan k bad\<close>
rtg_end

lemma qd_open_ok:
  assumes "s QdSrc = u # cs" "0 < n" "length (s QdSrc) \<le> n" "s QdBody = []" "s QdFlag = []"
    "qd_body k bad cs = Some (d, r)"
  shows "derives n (qd_open k bad) s [] (s(QdSrc := r, QdBody := rev d, QdFlag := [scalar_of 1]))"
proof -
  obtain fl a r' where w: "qd_walk k bad [] cs = (fl, a, r')" by (cases "qd_walk k bad [] cs") auto
  have ok: "fl = [scalar_of 1]" "d = rev a" "r = r'"
    using assms(6) w by (auto simp: qd_body_def split: if_splits)
  have tos: "derives n (Discard QdSrc) s [] (s(QdSrc := cs))" using assms(1) by (rule derives.toss)
  let ?t = "s(QdSrc := cs)"
  have sc: "derives n (qd_scan k bad) ?t [] (qd_land ?t (qd_sift (qd_walk k bad (?t QdBody) (?t QdSrc))))"
    by (rule qd_scan_derives) (use assms in simp_all)
  have eq: "qd_land ?t (qd_sift (qd_walk k bad (?t QdBody) (?t QdSrc))) =
      s(QdSrc := r, QdBody := rev d, QdFlag := [scalar_of 1])"
    using assms(4) w ok by (auto simp: qd_land_def qd_sift_def fun_eq_iff)
  show ?thesis unfolding qd_open_def using derives_seq0[OF tos sc] eq by simp
qed

lemma qd_open_fail:
  assumes "s QdSrc = u # cs" "0 < n" "length (s QdSrc) \<le> n" "s QdBody = []" "s QdFlag = []"
    "qd_body k bad cs = None"
  obtains a r where "rev a @ r = cs"
    "derives n (qd_open k bad) s [] (s(QdSrc := r, QdBody := a))"
proof -
  obtain fl a r where w: "qd_walk k bad [] cs = (fl, a, r)" by (cases "qd_walk k bad [] cs") auto
  have nok: "fl \<noteq> [scalar_of 1]" using assms(6) w by (auto simp: qd_body_def)
  have split: "rev a @ r = cs" using qd_walk_split[OF w] nok by simp
  have tos: "derives n (Discard QdSrc) s [] (s(QdSrc := cs))" using assms(1) by (rule derives.toss)
  let ?t = "s(QdSrc := cs)"
  have sc: "derives n (qd_scan k bad) ?t [] (qd_land ?t (qd_sift (qd_walk k bad (?t QdBody) (?t QdSrc))))"
    by (rule qd_scan_derives) (use assms in simp_all)
  have eq: "qd_land ?t (qd_sift (qd_walk k bad (?t QdBody) (?t QdSrc))) = s(QdSrc := r, QdBody := a)"
    using assms(4,5) w nok by (auto simp: qd_land_def qd_sift_def fun_eq_iff)
  show thesis by (rule that[OF split]) (unfold qd_open_def, use derives_seq0[OF tos sc] eq in simp)
qed

subsection \<open>Pointy destinations\<close>

rtg_predicate qd_angle_bad :: "scalar \<Rightarrow> bool" where
  "qd_angle_bad c" ::=
    "(point c = (ASCII ''<'') \<or> point c = 10)"
rtg_end

rtg_render qd_angle :: "source \<Rightarrow> (source \<times> source) option" where
  "qd_angle xs" ::=
    "(case xs of
      c # cs \<Rightarrow> if point c = (ASCII ''<'') then qd_body 62 qd_angle_bad cs else None
      | [] \<Rightarrow> None)"
rtg_end

fun qd_result :: "qd_store \<Rightarrow> (source \<times> source) option \<Rightarrow> qd_store" where
  "qd_result s None = s"
| "qd_result s (Some (d, r)) = s(QdSrc := r, QdBody := rev d, QdFlag := [scalar_of 1])"

rtg_fragment qd_decide :: "scalar \<Rightarrow> qd_phrase" where
  "qd_decide u" ::=
    inspect "g" (
      case_top "g QdFlag"
        on "None" (\<open>qd_undo u\<close>)
        on "Some _" (empty))
rtg_end

rtg_fragment qd_angle_phrase :: "qd_phrase" where
  "qd_angle_phrase" ::=
    inspect "h" (
      case_top "h QdSrc"
        on "None" (empty)
        on "Some u" (
          when_top "point u = (ASCII ''<'')" (\<open>qd_open 62 qd_angle_bad\<close> \<open>qd_decide u\<close>)
          otherwise_top (empty)))
rtg_end

lemma qd_decide_kept:
  assumes "t QdFlag \<noteq> []"
  shows "derives n (qd_decide u) t [] t"
proof -
  obtain f fs where "t QdFlag = f # fs" using assms by (cases "t QdFlag") auto
  then show ?thesis unfolding qd_decide_def
    by (rule_tac derives.inspect) (simp add: peek_def derives.skip)
qed

lemma qd_decide_undone:
  assumes "t QdFlag = []" "derives n (qd_undo u) t out z"
  shows "derives n (qd_decide u) t out z"
  unfolding qd_decide_def by (rule derives.inspect) (use assms in \<open>simp add: peek_def\<close>)

lemma qd_angle_derives:
  assumes "0 < n" "length (s QdSrc) \<le> n" "s QdBody = []" "s QdFlag = []"
  shows "derives n qd_angle_phrase s [] (qd_result s (qd_angle (s QdSrc)))"
proof (cases "s QdSrc")
  case Nil
  show ?thesis unfolding qd_angle_phrase_def
    by (rule derives.inspect) (simp add: Nil peek_def qd_angle_def derives.skip)
next
  case (Cons u cs)
  show ?thesis
  proof (cases "point u = 60")
    case False
    show ?thesis unfolding qd_angle_phrase_def
      by (rule derives.inspect) (simp add: Cons False peek_def qd_angle_def derives.skip)
  next
    case True
    have phrase: "qd_angle_phrase = Predict (\<lambda>h. case h QdSrc of
        None \<Rightarrow> Silent | Some u \<Rightarrow> if point u = 60 then qd_open 62 qd_angle_bad ;; qd_decide u else Silent)"
      by (simp only: qd_angle_phrase_def)
    have go: "derives n (qd_open 62 qd_angle_bad ;; qd_decide u) s out z \<Longrightarrow> derives n qd_angle_phrase s out z" for out z
      unfolding qd_angle_phrase_def by (rule derives.inspect) (simp add: Cons True peek_def)
    have ang: "qd_angle (s QdSrc) = qd_body 62 qd_angle_bad cs" using Cons True by (simp add: qd_angle_def)
    show ?thesis
    proof (cases "qd_body 62 qd_angle_bad cs")
      case (Some pr)
      obtain d r where pr: "pr = (d, r)" by (cases pr)
      have opn: "derives n (qd_open 62 qd_angle_bad) s []
          (s(QdSrc := r, QdBody := rev d, QdFlag := [scalar_of 1]))"
        by (rule qd_open_ok[where s=s and n=n and u=u and cs=cs and k=62 and bad=qd_angle_bad and d=d and r=r])
          (use assms Cons Some pr in simp_all)
      have kept: "derives n (qd_decide u) (s(QdSrc := r, QdBody := rev d, QdFlag := [scalar_of 1])) []
          (s(QdSrc := r, QdBody := rev d, QdFlag := [scalar_of 1]))"
        by (rule qd_decide_kept) simp
      show ?thesis using go[OF derives_seq0[OF opn kept]] ang Some pr by simp
    next
      case None
      obtain a r where split: "rev a @ r = cs"
        and opn: "derives n (qd_open 62 qd_angle_bad) s [] (s(QdSrc := r, QdBody := a))"
        by (rule qd_open_fail[where s=s and n=n and u=u and cs=cs and k=62 and bad=qd_angle_bad])
          (use assms Cons None in simp_all)
      let ?t = "s(QdSrc := r, QdBody := a)"
      have cl: "length cs = length a + length r" using split by (metis length_append length_rev)
      have lens: "length (?t QdSrc) + length (?t QdBody) < n"
        using cl assms(2) Cons by simp
      have undo: "derives n (qd_undo u) ?t [] (?t(QdBody := [], QdSrc := u # (rev (?t QdBody) @ ?t QdSrc)))"
        by (rule qd_undo_derives[OF lens])
      have dec: "derives n (qd_decide u) ?t [] (?t(QdBody := [], QdSrc := u # (rev (?t QdBody) @ ?t QdSrc)))"
        by (rule qd_decide_undone[OF _ undo]) (use assms(4) in simp)
      have eq: "?t(QdBody := [], QdSrc := u # (rev (?t QdBody) @ ?t QdSrc)) = s"
        using split Cons assms(3) by (auto simp: fun_eq_iff)
      show ?thesis using go[OF derives_seq0[OF opn dec]] eq ang None by simp
    qed
  qed
qed

subsection \<open>Blank-line check for titles\<close>

text \<open>The check reads the title left to right while moving it onto the body lane, so
  the title ends up reversed again. The only state is whether a line feed was
  followed by blanks only; it is the position inside one round of the loop.\<close>

fun qd_clean :: "bool \<Rightarrow> source \<Rightarrow> bool" where
  "qd_clean b [] = True"
| "qd_clean b (c # cs) =
    (if point c = 10 then \<not> b \<and> qd_clean True cs
     else if horizontal c then qd_clean b cs
     else qd_clean False cs)"

lemma qd_clean_plain:
  assumes "list_all (\<lambda>x. point x \<noteq> 10) w"
  shows "qd_clean False (w @ r) = qd_clean False r"
  using assms by (induction w) (auto simp: horizontal_def)

lemma qd_clean_blanks:
  assumes "list_all horizontal h"
  shows "qd_clean True (h @ r) = qd_clean True r"
  using assms by (induction h) (auto simp: horizontal_def)

lemma qd_clean_newline: "point x = 10 \<Longrightarrow> qd_clean False (x # r) = qd_clean True r"
  by simp

lemma qd_clean_double: "point y = 10 \<Longrightarrow> qd_clean True (y # r) = False"
  by simp

lemma qd_clean_visible:
  assumes "point y \<noteq> 10" "\<not> horizontal y"
  shows "qd_clean True (y # ys) = qd_clean False ys" "qd_clean False (y # ys) = qd_clean False ys"
  using assms by simp_all

rtg_fragment qd_blankline :: "qd_phrase" where
  "qd_blankline" ::=
    inspect "h" (
      case_top "h QdSpare"
        on "Some x" (when_top "point x = 10" (pop "QdFlag") otherwise_top (empty))
        on "None" (empty))
rtg_end

rtg_fragment qd_gap :: "qd_phrase" where
  "qd_gap" ::=
    inspect "h" (
      case_top "h QdSpare"
        on "None" (empty)
        on "Some _" (
          \<open>move1 QdSpare QdBody\<close> \<open>scan_while QdSpare QdBody horizontal\<close> qd_blankline))
rtg_end

rtg_fragment qd_round :: "qd_phrase" where
  "qd_round" ::=
    \<open>scan_while QdSpare QdBody (\<lambda>x. point x \<noteq> 10)\<close> qd_gap
rtg_end

rtg_predicate qd_cgo :: "(qd_lane, scalar) tops \<Rightarrow> bool" where
  "qd_cgo h" ::=
    "(h QdFlag \<noteq> None \<and> h QdSpare \<noteq> None)"
rtg_end

rtg_fragment qd_clean_phrase :: "qd_phrase" where
  "qd_clean_phrase" ::=
    \<open>drain QdBody QdSpare\<close> while "qd_cgo" decreases "QdSpare" (qd_round)
rtg_end

lemma qd_cloop_stop:
  assumes "t QdFlag = [] \<or> t QdSpare = []"
  shows "derives n (Repeat (Consume QdSpare) qd_cgo qd_round) t [] t"
  by (rule derives.stop) (use assms in \<open>auto simp: qd_cgo_def peek_def\<close>)

lemma qd_cloop_more:
  assumes "s QdFlag \<noteq> []" "s QdSpare \<noteq> []" "derives n qd_round s [] t"
    "derives n (Repeat (Consume QdSpare) qd_cgo qd_round) t out z"
    "t QdFlag \<noteq> [] \<Longrightarrow> t QdSpare \<noteq> [] \<Longrightarrow> length (t QdSpare) < length (s QdSpare)"
  shows "derives n (Repeat (Consume QdSpare) qd_cgo qd_round) s out z"
proof -
  obtain f fs where "s QdFlag = f # fs" using assms(1) by (cases "s QdFlag") auto
  moreover obtain g gs where "s QdSpare = g # gs" using assms(2) by (cases "s QdSpare") auto
  ultimately show ?thesis
  proof (intro derives_more0[OF _ assms(3,4)])
    show "qd_cgo (peek s)" using \<open>s QdFlag = f # fs\<close> \<open>s QdSpare = g # gs\<close>
      by (simp add: qd_cgo_def peek_def)
    show "qd_cgo (peek t) \<Longrightarrow> decreases (Consume QdSpare) s t"
      using assms(5) by (simp add: qd_cgo_def peek_def split: list.splits)
  qed
qed

lemma qd_gap_none:
  assumes "s QdSpare = []"
  shows "derives n qd_gap s [] s"
  unfolding qd_gap_def by (rule derives.inspect) (simp add: assms peek_def derives.skip)

lemma qd_blankline_kept:
  assumes "s QdSpare = [] \<or> (\<exists>y ys. s QdSpare = y # ys \<and> point y \<noteq> 10)"
  shows "derives n qd_blankline s [] s"
  unfolding qd_blankline_def using assms
  by (intro derives.inspect) (auto simp: peek_def derives.skip split: list.splits)

lemma qd_blankline_toss:
  assumes "s QdSpare = y # ys" "point y = 10" "s QdFlag = f # fs"
  shows "derives n qd_blankline s [] (s(QdFlag := fs))"
  unfolding qd_blankline_def
  by (rule derives.inspect) (use assms in \<open>simp add: peek_def derives.toss\<close>)

lemma dropWhile_head: "dropWhile P u = x # r \<Longrightarrow> \<not> P x"
  by (induction u) (auto split: if_splits)

lemma qd_round_derives:
  assumes flag: "s QdFlag = [scalar_of 1]" and cap: "length (s QdSpare) + length (s QdBody) \<le> n"
    and some: "s QdSpare \<noteq> []"
  obtains sp bd fl where
    "derives n qd_round s [] (s(QdSpare := sp, QdBody := bd, QdFlag := fl))"
    "rev sp @ bd = rev (s QdSpare) @ s QdBody"
    "fl = [] \<or> fl = [scalar_of 1]"
    "fl = [] \<longrightarrow> \<not> qd_clean False (s QdSpare)"
    "fl = [scalar_of 1] \<longrightarrow> qd_clean False (s QdSpare) = qd_clean False sp"
    "fl = [scalar_of 1] \<longrightarrow> length sp < length (s QdSpare)"
proof -
  define u where "u = s QdSpare"
  define w where "w = takeWhile (\<lambda>x. point x \<noteq> 10) u"
  define rest where "rest = dropWhile (\<lambda>x. point x \<noteq> 10) u"
  have u_split: "u = w @ rest" by (simp add: w_def rest_def)
  have w_plain: "list_all (\<lambda>x. point x \<noteq> 10) w" by (auto simp: w_def list_all_iff dest: set_takeWhileD)
  let ?s1 = "s(QdSpare := rest, QdBody := rev w @ s QdBody)"
  have scan: "derives n (scan_while QdSpare QdBody (\<lambda>x. point x \<noteq> 10)) s [] ?s1"
    using scan_while_derives[where src=QdSpare and dst=QdBody and s=s and n=n and p="\<lambda>x. point x \<noteq> 10"] cap
    by (simp add: u_def w_def rest_def)
  have cap1: "length (?s1 QdSpare) + length (?s1 QdBody) \<le> n"
    using cap u_split unfolding u_def by simp
  have rev_u: "rev u = rev rest @ rev w" using u_split by simp
  show thesis
  proof (cases rest)
    case Nil
    have gap: "derives n qd_gap ?s1 [] ?s1" by (rule qd_gap_none) (simp add: Nil)
    have run: "derives n qd_round s [] ?s1" unfolding qd_round_def by (rule derives_seq0[OF scan gap])
    have eq: "?s1 = s(QdSpare := [], QdBody := rev w @ s QdBody, QdFlag := s QdFlag)" using Nil by (auto simp: fun_eq_iff)
    have cl: "qd_clean False u" using qd_clean_plain[OF w_plain, of "[]"] u_split Nil by simp
    show thesis
      by (rule that[where sp="[]" and bd="rev w @ s QdBody" and fl="[scalar_of 1]"])
        (use run eq flag cl rev_u Nil some in \<open>auto simp: u_def\<close>)
  next
    case (Cons x r1)
    have dw: "dropWhile (\<lambda>x. point x \<noteq> 10) u = x # r1" using Cons by (simp add: rest_def)
    have xnl: "point x = 10" using dropWhile_head[OF dw] by simp
    define h where "h = takeWhile horizontal r1"
    define r2 where "r2 = dropWhile horizontal r1"
    have r1_split: "r1 = h @ r2" by (simp add: h_def r2_def)
    have h_hor: "list_all horizontal h" by (auto simp: h_def list_all_iff dest: set_takeWhileD)
    let ?s2 = "?s1(QdSpare := r1, QdBody := x # ?s1 QdBody)"
    let ?s3 = "?s2(QdSpare := r2, QdBody := rev h @ ?s2 QdBody)"
    have s1sp: "?s1 QdSpare = x # r1" using Cons by simp
    have mv: "derives n (move1 QdSpare QdBody) ?s1 [] ?s2"
      by (rule move1_derives) (use s1sp cap1 in simp_all)
    have cap2: "length (?s2 QdSpare) + length (?s2 QdBody) \<le> n" using cap1 s1sp by simp
    have hs: "derives n (scan_while QdSpare QdBody horizontal) ?s2 [] ?s3"
      using scan_while_derives[where src=QdSpare and dst=QdBody and s="?s2" and n=n and p=horizontal] cap2
      by (simp add: h_def r2_def)
    have s3_eq: "?s3 = s(QdSpare := r2, QdBody := rev h @ x # rev w @ s QdBody)" by simp
    have cap3: "length (?s3 QdSpare) + length (?s3 QdBody) \<le> n" using cap2 r1_split by simp
    have rv: "rev u = rev r2 @ rev h @ [x] @ rev w" using rev_u Cons r1_split by simp
    have rel: "rev r2 @ (rev h @ x # rev w @ s QdBody) = rev u @ s QdBody" using rv by simp
    have pre: "qd_clean False u = qd_clean True r2"
      using qd_clean_plain[OF w_plain, of rest] qd_clean_newline[OF xnl, of r1]
        qd_clean_blanks[OF h_hor, of r2] u_split Cons r1_split by simp
    show thesis
    proof (cases r2)
      case Nil
      have bl: "derives n qd_blankline ?s3 [] ?s3" by (rule qd_blankline_kept) (simp add: Nil)
      have g: "derives n qd_gap ?s1 [] ?s3"
        unfolding qd_gap_def by (rule derives.inspect)
          (use Cons derives_seq0[OF mv derives_seq0[OF hs bl]] in \<open>simp add: peek_def\<close>)
      have run: "derives n qd_round s [] ?s3" unfolding qd_round_def by (rule derives_seq0[OF scan g])
      have eq: "?s3 = s(QdSpare := [], QdBody := rev h @ x # rev w @ s QdBody, QdFlag := s QdFlag)"
        using Nil by (auto simp: fun_eq_iff)
      show thesis
        by (rule that[where sp="[]" and bd="rev h @ x # rev w @ s QdBody" and fl="[scalar_of 1]"])
          (use run eq flag pre rel Nil some in \<open>auto simp: u_def\<close>)
    next
      case (Cons y ys)
      have s3sp: "?s3 QdSpare = y # ys" using Cons by simp
      have s3fl: "?s3 QdFlag = [scalar_of 1]" using flag by simp
      show thesis
      proof (cases "point y = 10")
        case True
        have bl: "derives n qd_blankline ?s3 [] (?s3(QdFlag := []))"
          by (rule qd_blankline_toss[OF s3sp True s3fl])
        have g: "derives n qd_gap ?s1 [] (?s3(QdFlag := []))"
          unfolding qd_gap_def by (rule derives.inspect)
            (use \<open>rest = x # r1\<close> derives_seq0[OF mv derives_seq0[OF hs bl]] in \<open>simp add: peek_def\<close>)
        have run: "derives n qd_round s [] (?s3(QdFlag := []))" unfolding qd_round_def
          by (rule derives_seq0[OF scan g])
        have eq: "?s3(QdFlag := []) = s(QdSpare := y # ys, QdBody := rev h @ x # rev w @ s QdBody, QdFlag := [])"
          using Cons by simp
        have nc: "\<not> qd_clean False u" using pre Cons True by simp
        show thesis
          by (rule that[where sp="y # ys" and bd="rev h @ x # rev w @ s QdBody" and fl="[]"])
            (use run eq nc rel Cons in \<open>auto simp: u_def\<close>)
      next
        case False
        have kept: "derives n qd_blankline ?s3 [] ?s3"
          by (rule qd_blankline_kept) (use s3sp False in auto)
        have g: "derives n qd_gap ?s1 [] ?s3"
          unfolding qd_gap_def by (rule derives.inspect)
            (use \<open>rest = x # r1\<close> derives_seq0[OF mv derives_seq0[OF hs kept]] in \<open>simp add: peek_def\<close>)
        have run: "derives n qd_round s [] ?s3" unfolding qd_round_def by (rule derives_seq0[OF scan g])
        have yv: "\<not> horizontal y" using dropWhile_head[of horizontal r1 y ys] Cons by (simp add: r2_def)
        have eq: "?s3 = s(QdSpare := y # ys, QdBody := rev h @ x # rev w @ s QdBody, QdFlag := [scalar_of 1])"
          using Cons flag by (auto simp: fun_eq_iff)
        have cl: "qd_clean False u = qd_clean False (y # ys)"
          using pre Cons qd_clean_visible[OF False yv] by simp
        have lu: "length u = length ys + 1 + length h + 1 + length w"
          using arg_cong[where f=length, OF rv] Cons by simp
        have sh: "length (y # ys) < length u" using lu by simp
        show thesis
          by (rule that[where sp="y # ys" and bd="rev h @ x # rev w @ s QdBody" and fl="[scalar_of 1]"])
            (use run eq cl rel sh Cons in \<open>auto simp: u_def\<close>)
      qed
    qed
  qed
qed

lemma qd_clean_loop_ex:
  "length (s QdSpare) = m \<Longrightarrow> s QdFlag = [scalar_of 1] \<Longrightarrow>
   length (s QdSpare) + length (s QdBody) \<le> n \<Longrightarrow>
   \<exists>sp bd. derives n (Repeat (Consume QdSpare) qd_cgo qd_round) s []
       (s(QdSpare := sp, QdBody := bd,
          QdFlag := (if qd_clean False (s QdSpare) then [scalar_of 1] else []))) \<and>
     rev sp @ bd = rev (s QdSpare) @ s QdBody \<and> (qd_clean False (s QdSpare) \<longrightarrow> sp = [])"
proof (induction m arbitrary: s rule: less_induct)
  case (less m s)
  show ?case
  proof (cases "s QdSpare = []")
    case True
    have run: "derives n (Repeat (Consume QdSpare) qd_cgo qd_round) s [] s" by (rule qd_cloop_stop) (simp add: True)
    have eq: "s(QdSpare := [], QdBody := s QdBody,
        QdFlag := (if qd_clean False (s QdSpare) then [scalar_of 1] else [])) = s"
      using True less.prems(2) by (auto simp: fun_eq_iff)
    have c: "qd_clean False (s QdSpare)" by (simp add: True)
    have g: "derives n (Repeat (Consume QdSpare) qd_cgo qd_round) s []
        (s(QdSpare := [], QdBody := s QdBody,
           QdFlag := (if qd_clean False (s QdSpare) then [scalar_of 1] else [])))"
      by (subst eq) (rule run)
    show ?thesis
      by (rule exI[of _ "[]"], rule exI[of _ "s QdBody"], intro conjI, rule g)
        (use True c in simp_all)
  next
    case False
    obtain sp bd fl where rd: "derives n qd_round s [] (s(QdSpare := sp, QdBody := bd, QdFlag := fl))"
      and rel: "rev sp @ bd = rev (s QdSpare) @ s QdBody"
      and fl: "fl = [] \<or> fl = [scalar_of 1]"
      and f0: "fl = [] \<longrightarrow> \<not> qd_clean False (s QdSpare)"
      and f1: "fl = [scalar_of 1] \<longrightarrow> qd_clean False (s QdSpare) = qd_clean False sp"
      and f2: "fl = [scalar_of 1] \<longrightarrow> length sp < length (s QdSpare)"
      by (rule qd_round_derives[OF less.prems(2,3) False])
    let ?t = "s(QdSpare := sp, QdBody := bd, QdFlag := fl)"
    from fl show ?thesis
    proof
      assume e: "fl = []"
      have run: "derives n (Repeat (Consume QdSpare) qd_cgo qd_round) s [] ?t"
        by (rule qd_cloop_more[OF _ False rd, where out="[]"])
          (use less.prems(2) in simp, rule qd_cloop_stop, simp add: e, simp add: e)
      have nc: "\<not> qd_clean False (s QdSpare)" using f0 e by simp
      have g: "derives n (Repeat (Consume QdSpare) qd_cgo qd_round) s []
          (s(QdSpare := sp, QdBody := bd,
             QdFlag := (if qd_clean False (s QdSpare) then [scalar_of 1] else [])))"
        using run by (simp only: nc if_False e)
      show ?thesis
        by (rule exI[of _ sp], rule exI[of _ bd], intro conjI, rule g, rule rel)
          (use nc in simp)
    next
      assume e: "fl = [scalar_of 1]"
      have rd1: "derives n qd_round s [] ?t" by (rule rd)
      show ?thesis
      proof (cases "sp = []")
        case True
        have run0: "derives n (Repeat (Consume QdSpare) qd_cgo qd_round) ?t [] ?t" by (rule qd_cloop_stop) (simp add: True)
        have run: "derives n (Repeat (Consume QdSpare) qd_cgo qd_round) s [] ?t"
          by (rule qd_cloop_more[OF _ False rd run0]) (use less.prems(2) True in simp_all)
        have c: "qd_clean False (s QdSpare)" using f1 e True by simp
        have eq: "?t = s(QdSpare := sp, QdBody := bd,
          QdFlag := (if qd_clean False (s QdSpare) then [scalar_of 1] else []))" using c e by simp
        have g: "derives n (Repeat (Consume QdSpare) qd_cgo qd_round) s []
            (s(QdSpare := sp, QdBody := bd,
               QdFlag := (if qd_clean False (s QdSpare) then [scalar_of 1] else [])))"
          by (subst eq[symmetric]) (rule run)
        show ?thesis
          by (rule exI[of _ sp], rule exI[of _ bd], intro conjI, rule g, rule rel)
            (use True in simp)
      next
        case False' : False
        have lt: "length (?t QdSpare) < m" using f2 e less.prems(1) by simp
        have tf: "?t QdFlag = [scalar_of 1]" using e by simp
        have cap: "length (?t QdSpare) + length (?t QdBody) \<le> n"
          using arg_cong[where f=length, OF rel] less.prems(3) by simp
        obtain sp' bd' where run1: "derives n (Repeat (Consume QdSpare) qd_cgo qd_round) ?t []
            (?t(QdSpare := sp', QdBody := bd',
                QdFlag := (if qd_clean False (?t QdSpare) then [scalar_of 1] else [])))"
          and rel1: "rev sp' @ bd' = rev (?t QdSpare) @ ?t QdBody"
          and c1: "qd_clean False (?t QdSpare) \<longrightarrow> sp' = []"
          using less.IH[OF lt HOL.refl tf cap] by blast
        have run: "derives n (Repeat (Consume QdSpare) qd_cgo qd_round) s []
            (?t(QdSpare := sp', QdBody := bd',
                QdFlag := (if qd_clean False (?t QdSpare) then [scalar_of 1] else [])))"
          by (rule qd_cloop_more[OF _ False rd run1]) (use less.prems(1,2) lt in simp_all)
        have cc: "qd_clean False (?t QdSpare) = qd_clean False (s QdSpare)" using f1 e by simp
        have eq: "?t(QdSpare := sp', QdBody := bd',
            QdFlag := (if qd_clean False (?t QdSpare) then [scalar_of 1] else [])) =
          s(QdSpare := sp', QdBody := bd',
            QdFlag := (if qd_clean False (s QdSpare) then [scalar_of 1] else []))"
          using cc by (auto simp: fun_eq_iff)
        have g: "derives n (Repeat (Consume QdSpare) qd_cgo qd_round) s []
            (s(QdSpare := sp', QdBody := bd',
               QdFlag := (if qd_clean False (s QdSpare) then [scalar_of 1] else [])))"
          by (subst eq[symmetric]) (rule run)
        have r2: "rev sp' @ bd' = rev (s QdSpare) @ s QdBody" using rel1 rel by simp
        show ?thesis
          by (rule exI[of _ sp'], rule exI[of _ bd'], intro conjI, rule g, rule r2)
            (use c1 cc in simp)
      qed
    qed
  qed
qed

lemma qd_clean_phrase_runs:
  assumes "s QdSpare = []" "s QdFlag = [scalar_of 1]" "length (s QdBody) \<le> n"
  obtains sp bd where
    "derives n qd_clean_phrase s []
      (s(QdSpare := sp, QdBody := bd,
         QdFlag := (if qd_clean False (rev (s QdBody)) then [scalar_of 1] else [])))"
    "rev sp @ bd = s QdBody" "qd_clean False (rev (s QdBody)) \<longrightarrow> sp = []"
proof -
  let ?s1 = "s(QdBody := [], QdSpare := rev (s QdBody) @ s QdSpare)"
  have d: "derives n (drain QdBody QdSpare) s [] ?s1"
    by (rule drain_derives) (use assms in simp_all)
  have s1: "?s1 QdSpare = rev (s QdBody)" "?s1 QdBody = []" "?s1 QdFlag = [scalar_of 1]"
    using assms by simp_all
  have cap: "length (?s1 QdSpare) + length (?s1 QdBody) \<le> n" using assms(3) s1 by simp
  obtain sp bd where run: "derives n (Repeat (Consume QdSpare) qd_cgo qd_round) ?s1 []
      (?s1(QdSpare := sp, QdBody := bd,
           QdFlag := (if qd_clean False (?s1 QdSpare) then [scalar_of 1] else [])))"
    and rel: "rev sp @ bd = rev (?s1 QdSpare) @ ?s1 QdBody"
    and cl: "qd_clean False (?s1 QdSpare) \<longrightarrow> sp = []"
    using qd_clean_loop_ex[where s="?s1" and m="length (?s1 QdSpare)" and n=n, OF HOL.refl s1(3) cap]
    by blast
  have eq: "?s1(QdSpare := sp, QdBody := bd,
      QdFlag := (if qd_clean False (?s1 QdSpare) then [scalar_of 1] else [])) =
    s(QdSpare := sp, QdBody := bd,
      QdFlag := (if qd_clean False (rev (s QdBody)) then [scalar_of 1] else []))"
    using s1 by (auto simp: fun_eq_iff)
  have g: "derives n qd_clean_phrase s []
      (s(QdSpare := sp, QdBody := bd,
         QdFlag := (if qd_clean False (rev (s QdBody)) then [scalar_of 1] else [])))"
    unfolding qd_clean_phrase_def by (subst eq[symmetric]) (rule derives_seq0[OF d run])
  show thesis
    by (rule that[OF g]) (use rel cl s1 in simp_all)
qed

subsection \<open>Titles\<close>

lemma qd_body_split:
  assumes "qd_body k bad cs = Some (d, r)"
  shows "\<exists>c. point c = k \<and> cs = d @ c # r"
proof -
  obtain fl a r' where w: "qd_walk k bad [] cs = (fl, a, r')" by (cases "qd_walk k bad [] cs") auto
  have ok: "fl = [scalar_of 1]" "d = rev a" "r = r'"
    using assms w by (auto simp: qd_body_def split: if_splits)
  show ?thesis using qd_walk_split[OF w] ok by auto
qed

rtg_predicate qd_title_open :: "scalar \<Rightarrow> bool" where
  "qd_title_open u" ::=
    "(point u = 34 \<or> point u = 39 \<or> point u = (ASCII ''(''))"
rtg_end

rtg_token qd_title_close :: "scalar \<Rightarrow> nat" where
  "qd_title_close u" ::=
    "(if point u = (ASCII ''('') then 41 else point u)"
rtg_end

rtg_predicate qd_title_bad :: "scalar \<Rightarrow> scalar \<Rightarrow> bool" where
  "qd_title_bad u x" ::=
    "(point u = (ASCII ''('') \<and> point x = (ASCII ''(''))"
rtg_end

rtg_render qd_title :: "source \<Rightarrow> (source \<times> source) option" where
  "qd_title xs" ::=
    "(case xs of
      c # cs \<Rightarrow> if qd_title_open c then
      (case qd_body (qd_title_close c) (qd_title_bad c) cs of
      Some (t, r) \<Rightarrow> if qd_clean False t then Some (t, r) else None
      | None \<Rightarrow> None)
      else None
      | [] \<Rightarrow> None)"
rtg_end

rtg_fragment qd_clean_undo :: "scalar \<Rightarrow> qd_phrase" where
  "qd_clean_undo u" ::=
    \<open>drain QdSpare QdBody\<close> push "QdSrc" "scalar_of (qd_title_close u)"
    \<open>drain QdBody QdSrc\<close> push "QdSrc" "u"
rtg_end

rtg_fragment qd_clean_decide :: "scalar \<Rightarrow> qd_phrase" where
  "qd_clean_decide u" ::=
    inspect "g" (
      case_top "g QdFlag"
        on "None" (\<open>qd_clean_undo u\<close>)
        on "Some _" (empty))
rtg_end

rtg_fragment qd_titled :: "scalar \<Rightarrow> qd_phrase" where
  "qd_titled u" ::=
    inspect "g" (
      case_top "g QdFlag"
        on "None" (\<open>qd_undo u\<close>)
        on "Some _" (qd_clean_phrase \<open>qd_clean_decide u\<close>))
rtg_end

rtg_fragment qd_title_phrase :: "qd_phrase" where
  "qd_title_phrase" ::=
    inspect "h" (
      case_top "h QdSrc"
        on "None" (empty)
        on "Some u" (
          when_top "qd_title_open u" (
            \<open>qd_open (qd_title_close u) (qd_title_bad u)\<close> \<open>qd_titled u\<close>
          ) otherwise_top (empty)))
rtg_end

lemma qd_clean_undo_derives:
  assumes "length (s QdSrc) + length (s QdSpare) + length (s QdBody) + 1 < n"
  shows "derives n (qd_clean_undo u) s []
    (s(QdSpare := [], QdBody := [], QdSrc := u #
       (rev (rev (s QdSpare) @ s QdBody) @ scalar_of (qd_title_close u) # s QdSrc)))"
proof -
  let ?s1 = "s(QdSpare := [], QdBody := rev (s QdSpare) @ s QdBody)"
  let ?s2 = "?s1(QdSrc := scalar_of (qd_title_close u) # ?s1 QdSrc)"
  let ?s3 = "?s2(QdBody := [], QdSrc := rev (?s2 QdBody) @ ?s2 QdSrc)"
  have a: "derives n (drain QdSpare QdBody) s [] ?s1"
    by (rule drain_derives) (use assms in simp_all)
  have b: "derives n (Store QdSrc (scalar_of (qd_title_close u))) ?s1 [] ?s2"
    by (rule derives.put) (use assms in simp)
  have c: "derives n (drain QdBody QdSrc) ?s2 [] ?s3"
    by (rule drain_derives) (use assms in simp_all)
  have d: "derives n (Store QdSrc u) ?s3 [] (?s3(QdSrc := u # ?s3 QdSrc))"
    by (rule derives.put) (use assms in simp)
  have eq: "?s3(QdSrc := u # ?s3 QdSrc) =
    s(QdSpare := [], QdBody := [], QdSrc := u #
       (rev (rev (s QdSpare) @ s QdBody) @ scalar_of (qd_title_close u) # s QdSrc))"
    by (auto simp: fun_eq_iff)
  show ?thesis unfolding qd_clean_undo_def
    by (subst eq[symmetric]) (rule derives_seq0[OF a derives_seq0[OF b derives_seq0[OF c d]]])
qed

lemma qd_clean_decide_kept:
  assumes "t QdFlag \<noteq> []"
  shows "derives n (qd_clean_decide u) t [] t"
proof -
  obtain f fs where "t QdFlag = f # fs" using assms by (cases "t QdFlag") auto
  then show ?thesis unfolding qd_clean_decide_def
    by (rule_tac derives.inspect) (simp add: peek_def derives.skip)
qed

lemma qd_clean_decide_undone:
  assumes "t QdFlag = []" "derives n (qd_clean_undo u) t out z"
  shows "derives n (qd_clean_decide u) t out z"
  unfolding qd_clean_decide_def by (rule derives.inspect) (use assms in \<open>simp add: peek_def\<close>)

lemma qd_titled_undone:
  assumes "t QdFlag = []" "derives n (qd_undo u) t out z"
  shows "derives n (qd_titled u) t out z"
  unfolding qd_titled_def by (rule derives.inspect) (use assms in \<open>simp add: peek_def\<close>)

lemma qd_titled_cleaned:
  assumes "t QdFlag \<noteq> []" "derives n (qd_clean_phrase ;; qd_clean_decide u) t out z"
  shows "derives n (qd_titled u) t out z"
proof -
  obtain f fs where "t QdFlag = f # fs" using assms(1) by (cases "t QdFlag") auto
  then show ?thesis unfolding qd_titled_def
    by (rule_tac derives.inspect) (use assms(2) in \<open>simp add: peek_def\<close>)
qed

lemma qd_title_derives:
  assumes "0 < n" "length (s QdSrc) \<le> n" "s QdBody = []" "s QdFlag = []" "s QdSpare = []"
  shows "derives n qd_title_phrase s [] (qd_result s (qd_title (s QdSrc)))"
proof (cases "s QdSrc")
  case Nil
  show ?thesis unfolding qd_title_phrase_def
    by (rule derives.inspect) (simp add: Nil peek_def qd_title_def derives.skip)
next
  case (Cons u cs)
  show ?thesis
  proof (cases "qd_title_open u")
    case False
    show ?thesis unfolding qd_title_phrase_def
      by (rule derives.inspect) (simp add: Cons False peek_def qd_title_def derives.skip)
  next
    case True
    define k where "k = qd_title_close u"
    define bad where "bad = qd_title_bad u"
    have go: "derives n (qd_open k bad ;; qd_titled u) s out z \<Longrightarrow> derives n qd_title_phrase s out z"
      for out z
      unfolding qd_title_phrase_def k_def bad_def
      by (rule derives.inspect) (simp add: Cons True peek_def)
    have ttl: "qd_title (s QdSrc) = (case qd_body k bad cs of
        Some (t, r) \<Rightarrow> if qd_clean False t then Some (t, r) else None | None \<Rightarrow> None)"
      using Cons True by (simp add: qd_title_def k_def bad_def)
    show ?thesis
    proof (cases "qd_body k bad cs")
      case None
      obtain a r where split: "rev a @ r = cs"
        and opn: "derives n (qd_open k bad) s [] (s(QdSrc := r, QdBody := a))"
        by (rule qd_open_fail[where s=s and n=n and u=u and cs=cs and k=k and bad=bad])
          (use assms Cons None in simp_all)
      let ?t = "s(QdSrc := r, QdBody := a)"
      have cl: "length cs = length a + length r" using split by (metis length_append length_rev)
      have lens: "length (?t QdSrc) + length (?t QdBody) < n"
        using cl assms(2) Cons by simp
      have undo: "derives n (qd_undo u) ?t [] (?t(QdBody := [], QdSrc := u # (rev (?t QdBody) @ ?t QdSrc)))"
        by (rule qd_undo_derives[OF lens])
      have dec: "derives n (qd_titled u) ?t [] (?t(QdBody := [], QdSrc := u # (rev (?t QdBody) @ ?t QdSrc)))"
        by (rule qd_titled_undone[OF _ undo]) (use assms(4) in simp)
      have eq: "?t(QdBody := [], QdSrc := u # (rev (?t QdBody) @ ?t QdSrc)) = s"
        using split Cons assms(3) by (auto simp: fun_eq_iff)
      show ?thesis using go[OF derives_seq0[OF opn dec]] eq ttl None by simp
    next
      case (Some pr)
      obtain d r where pr: "pr = (d, r)" by (cases pr)
      obtain c where c: "point c = k" "cs = d @ c # r" using qd_body_split Some pr by blast
      have opn: "derives n (qd_open k bad) s []
          (s(QdSrc := r, QdBody := rev d, QdFlag := [scalar_of 1]))"
        by (rule qd_open_ok[where s=s and n=n and u=u and cs=cs and k=k and bad=bad and d=d and r=r])
          (use assms Cons Some pr in simp_all)
      let ?t = "s(QdSrc := r, QdBody := rev d, QdFlag := [scalar_of 1])"
      have clen: "length cs = length d + 1 + length r" using c by simp
      have tsp: "?t QdSpare = []" using assms(5) by simp
      have tf: "?t QdFlag = [scalar_of 1]" by simp
      have tb: "length (?t QdBody) \<le> n" using clen assms(2) Cons by simp
      obtain sp bd where crun: "derives n qd_clean_phrase ?t []
          (?t(QdSpare := sp, QdBody := bd,
              QdFlag := (if qd_clean False (rev (?t QdBody)) then [scalar_of 1] else [])))"
        and rel: "rev sp @ bd = ?t QdBody" and cc: "qd_clean False (rev (?t QdBody)) \<longrightarrow> sp = []"
        by (rule qd_clean_phrase_runs[OF tsp tf tb])
      have rb: "rev (?t QdBody) = d" by simp
      show ?thesis
      proof (cases "qd_clean False d")
        case True
        have sp0: "sp = []" using cc True rb by simp
        have bd: "bd = rev d" using rel sp0 by simp
        let ?u = "?t(QdSpare := sp, QdBody := bd, QdFlag := (if qd_clean False (rev (?t QdBody)) then [scalar_of 1] else []))"
        have eq: "?u = s(QdSrc := r, QdBody := rev d, QdFlag := [scalar_of 1])"
          using True rb sp0 bd assms(5) by (auto simp: fun_eq_iff)
        have kept: "derives n (qd_clean_decide u) ?u [] ?u"
          by (rule qd_clean_decide_kept) (simp add: True rb)
        have chain: "derives n (qd_clean_phrase ;; qd_clean_decide u) ?t [] ?u"
          by (rule derives_seq0[OF crun kept])
        have tit: "derives n (qd_titled u) ?t [] ?u" by (rule qd_titled_cleaned[OF _ chain]) simp
        show ?thesis using go[OF derives_seq0[OF opn tit]] eq ttl Some pr True by simp
      next
        case False
        let ?u = "?t(QdSpare := sp, QdBody := bd, QdFlag := (if qd_clean False (rev (?t QdBody)) then [scalar_of 1] else []))"
        have uf: "?u QdFlag = []" using False rb by simp
        have capu: "length (?u QdSrc) + length (?u QdSpare) + length (?u QdBody) + 1 < n"
        proof -
          have "length sp + length bd = length d" using arg_cong[where f=length, OF rel] by simp
          then show ?thesis using clen assms(2) Cons by simp
        qed
        let ?v = "?u(QdSpare := [], QdBody := [], QdSrc := u #
           (rev (rev (?u QdSpare) @ ?u QdBody) @ scalar_of (qd_title_close u) # ?u QdSrc))"
        have undo: "derives n (qd_clean_undo u) ?u [] ?v" by (rule qd_clean_undo_derives[OF capu])
        have dec: "derives n (qd_clean_decide u) ?u [] ?v" by (rule qd_clean_decide_undone[OF uf undo])
        have chain: "derives n (qd_clean_phrase ;; qd_clean_decide u) ?t [] ?v"
          by (rule derives_seq0[OF crun dec])
        have tit: "derives n (qd_titled u) ?t [] ?v"
          by (rule qd_titled_cleaned[OF _ chain]) (simp add: False)
        have sc: "scalar_of (qd_title_close u) = c" using c(1) unfolding k_def by (metis scalar_of_point)
        have eq: "?v = s"
          using rel rb c sc assms(3,4,5) False by (auto simp: fun_eq_iff Cons)
        show ?thesis using go[OF derives_seq0[OF opn tit]] eq ttl Some pr False by simp
      qed
    qed
  qed
qed

end
