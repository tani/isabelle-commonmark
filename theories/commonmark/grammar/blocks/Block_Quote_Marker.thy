theory Block_Quote_Marker
  imports RTG.RTG_Syntax Run_Length_Comparison Offset_Probes Indentation
begin

section \<open>Recognising a block-quote marker at a bounded displacement\<close>

text \<open>An accepted marker has at most three columns of indentation, so
  the indentation is at most three scalars and the marker and its
  optional trailing blank lie within five scalars. The probe is read-only,
  looks at that window alone and answers with the indentation and whether
  a blank follows the marker. Consuming the marker is a separate phrase that
  needs no further data from the probe.\<close>

rtg_token quote_info :: "nat \<Rightarrow> scalar list \<Rightarrow> (nat \<times> bool) option" where
  "quote_info col ys" ::=
    "(if capped_lead (col mod 4) 4 ys \<le> 3 then
       (case dropWhile horizontal ys of
          [] \<Rightarrow> None
        | c # r \<Rightarrow> if point c = (ASCII ''>'')
            then Some (capped_lead (col mod 4) 4 ys, r \<noteq> [] \<and> horizontal (hd r))
            else None)
     else None)"
rtg_end

rtg_fragment quote_probe :: "'i \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow> nat \<Rightarrow> ('i,'a,(nat \<times> bool) option) probe" where
  "quote_probe i dec col k" ::=
    bind_top "window i 5" "xs" (\<open>k (quote_info col (map dec xs))\<close>)
  rtg_end

text \<open>Discard the whole blank prefix and the marker, then at most one
  column of padding; a tab is split into the remaining columns.\<close>

rtg_fragment enter_quote :: "'i \<Rightarrow> (scalar \<Rightarrow> 'a) \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> ('i,'a,scalar) phrase" where
  "enter_quote i enc dec col ind" ::=
    (\<open>toss_while i (\<lambda>a. horizontal (dec a))\<close> pop "i")
    \<open>skip_indent i enc dec ((col + ind + 1) mod 4) 1\<close>
  rtg_end

lemma min_takeWhile_capped:
  "min m (length (takeWhile horizontal xs)) \<le> capped_lead c m xs"
proof (induction xs arbitrary: c m)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  show ?case
  proof (cases "m = 0")
    case True then show ?thesis by simp
  next
    case m: False
    show ?thesis
    proof (cases "point x = 32")
      case True
      then have h: "horizontal x" by (simp add: horizontal_def)
      have "min (m - 1) (length (takeWhile horizontal xs)) \<le> capped_lead (Suc c) (m - 1) xs"
        by (rule Cons.IH)
      then show ?thesis using True h m by simp
    next
      case n32: False
      show ?thesis
      proof (cases "point x = 9")
        case True
        then have h: "horizontal x" by (simp add: horizontal_def)
        have ih: "min (m - (4 - c mod 4)) (length (takeWhile horizontal xs))
            \<le> capped_lead (c + (4 - c mod 4)) (m - (4 - c mod 4)) xs"
          by (rule Cons.IH)
        obtain w where w: "w = 4 - c mod 4" "1 \<le> w"
          using mod_less_divisor[of 4 c] by simp
        have ih2: "min (m - w) (length (takeWhile horizontal xs)) \<le> capped_lead (c + w) (m - w) xs"
          using ih w(1) by simp
        have "min m (Suc (length (takeWhile horizontal xs))) \<le> min m (w + capped_lead (c + w) (m - w) xs)"
          using ih2 w(2) by (auto simp: min_def split: if_splits)
        then show ?thesis using True n32 h m w(1) by (simp add: Let_def)
      next
        case False
        then have "\<not> horizontal x" using n32 by (simp add: horizontal_def)
        then show ?thesis using n32 False m by simp
      qed
    qed
  qed
qed

lemma dropWhile_take_short:
  "length (takeWhile p xs) < k \<Longrightarrow>
    dropWhile p (take k xs) = take (k - length (takeWhile p xs)) (dropWhile p xs)"
proof (induction xs arbitrary: k)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  obtain k' where k: "k = Suc k'" using Cons.prems by (cases k) auto
  show ?case
  proof (cases "p x")
    case True
    then show ?thesis using Cons.IH[of k'] Cons.prems k by simp
  next
    case False
    then show ?thesis using k by simp
  qed
qed

lemma quote_info_take: "quote_info col (take 5 xs) = quote_info col xs"
proof -
  have cl: "capped_lead (col mod 4) 4 (take 5 xs) = capped_lead (col mod 4) 4 xs"
    by (rule capped_lead_take_general) simp
  show ?thesis
  proof (cases "capped_lead (col mod 4) 4 xs \<le> 3")
    case False then show ?thesis by (simp add: quote_info_def cl)
  next
    case True
    have tw: "length (takeWhile horizontal xs) \<le> 3"
      using min_takeWhile_capped[of 4 xs "col mod 4"] True by (simp add: min_def split: if_splits)
    have dw: "dropWhile horizontal (take 5 xs) =
        take (5 - length (takeWhile horizontal xs)) (dropWhile horizontal xs)"
      by (rule dropWhile_take_short) (use tw in simp)
    obtain k where k: "5 - length (takeWhile horizontal xs) = Suc (Suc k)"
      by (rule that[of "3 - length (takeWhile horizontal xs)"]) (use tw in simp)
    show ?thesis
    proof (cases "dropWhile horizontal xs")
      case Nil then show ?thesis by (simp add: quote_info_def cl True dw Nil)
    next
      case (Cons c r)
      have dw': "dropWhile horizontal (take 5 xs) = c # take (Suc k) r"
        using dw k Cons by simp
      show ?thesis
        by (cases r) (simp_all add: quote_info_def cl True dw' Cons)
    qed
  qed
qed

lemma quote_probe_observes:
  assumes room: "length (s i) \<le> n" and dec: "\<And>x. dec (enc x) = x"
    and input: "s i = map enc xs"
  shows "observes n (quote_probe i dec col) s (quote_info col xs)"
proof (rule observesI)
  fix k out t assume call: "derives n (k (quote_info col xs)) s out t"
  have id: "map dec (map enc (take 5 xs)) = take 5 xs" by (simp add: dec o_def)
  show "derives n (quote_probe i dec col k) s out t"
    unfolding quote_probe_def
    by (rule window_derives[where s=s and i=i and n=n, OF room]) (simp only: input take_map id quote_info_take call)
qed

text \<open>A rejected probe resumes its continuation on exactly the original store.\<close>

lemma quote_probe_rejected:
  assumes "length (s i) \<le> n" "\<And>x. dec (enc x) = x" "s i = map enc xs"
    "quote_info col xs = None" "derives n (k None) s out t"
  shows "derives n (quote_probe i dec col k) s out t"
  using observes_derives[OF quote_probe_observes[where s=s and i=i and n=n and dec=dec and enc=enc and xs=xs and col=col, OF assms(1-3)], where k=k] assms(4,5) by simp

lemma enter_quote_prefix:
  assumes dec: "\<And>x. dec (enc x) = x" and input: "s i = map enc xs"
    and rest: "dropWhile horizontal xs = c # r"
  shows "derives n (toss_while i (\<lambda>a. horizontal (dec a)) ;; Discard i) s [] (s(i := map enc r))"
proof -
  have dw: "dropWhile (\<lambda>a. horizontal (dec a)) (map enc xs) = map enc (dropWhile horizontal xs)"
    by (induction xs) (simp_all add: dec)
  have a: "derives n (toss_while i (\<lambda>a. horizontal (dec a))) s [] (s(i := map enc (c # r)))"
    using toss_while_derives[where n=n and i=i and p="\<lambda>a. horizontal (dec a)" and s=s] by (simp only: input dw rest)
  have b: "derives n (Discard i) (s(i := map enc (c # r))) [] (s(i := map enc r))"
    using scalar_toss[of "s(i := map enc (c # r))" i "enc c" "map enc r" n] by simp
  show ?thesis by (rule derives_seq0[OF a b])
qed

end