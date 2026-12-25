theory Fence_Correct
  imports CommonMark_Grammar.Fence CommonMark_Attributes.Block_Attributes
begin

lemma atx_result_agrees:
  "atx_result xs = map_option fst (bc_atx xs)"
  by (simp add: atx_result_def bc_atx_def Let_def split: if_splits)

lemma takeWhile_take_local:
  "takeWhile p (take n xs) = take n (takeWhile p xs)"
  by (induction n arbitrary: xs) (auto, case_tac xs, auto)

lemma atx_result_take:
  "atx_result (take 7 xs) = atx_result xs"
proof -
  have rest: "(drop k (take 7 xs) = [] \<or> horizontal (hd (drop k (take 7 xs)))) =
      (drop k xs = [] \<or> horizontal (hd (drop k xs)))" if "k \<le> 6" for k
  proof -
    have pos: "0 < 7 - k" using that by arith
    have eq: "drop k (take 7 xs) = take (7-k) (drop k xs)" by (simp add: drop_take)
    show ?thesis unfolding eq using pos by (cases "drop k xs"; cases "7-k") simp_all
  qed
  let ?n = "length (takeWhile (\<lambda>x. point x = 35) xs)"
  show ?thesis
  proof (cases "?n \<le> 6")
    case True
    then show ?thesis using rest[OF True]
      by (simp add: atx_result_def Let_def takeWhile_take_local)
  next
    case False
    then have "7 \<le> ?n" by arith
    then show ?thesis by (simp add: atx_result_def Let_def takeWhile_take_local)
  qed
qed

lemma atx_probe_agreement:
  assumes input: "s i = map enc xs" and decode: "\<And>x. dec (enc x) = x"
    and room: "length (s i) \<le> n"
    and cont: "derives n (k (map_option fst (bc_atx xs))) s out t"
  shows "derives n (atx_probe i dec k) s out t"
proof -
  have comp: "dec \<circ> enc = id" by (rule ext) (simp add: decode)
  have decoded: "map dec (take 7 (s i)) = take 7 xs"
    using input by (simp add: take_map comp)
  have res: "atx_result (map dec (take 7 (s i))) = map_option fst (bc_atx xs)"
    unfolding decoded atx_result_take by (rule atx_result_agrees)
  have run: "derives n (k (atx_result (map dec (take 7 (s i))))) s out t"
    using cont by (simp only: res)
  show ?thesis by (rule atx_probe_derives) (rule room, rule run)
qed

lemma drop_takeWhile_length:
  "drop (length (takeWhile p xs)) xs = dropWhile p xs"
  by (induction xs) auto

lemma fence_result_agrees:
  "fence_result xs = map_option fst (bc_fence_open xs)"
proof (cases xs)
  case Nil
  then show ?thesis by (simp add: fence_result_def fence_candidate_def bc_fence_open_def)
next
  case (Cons a as)
  then show ?thesis
  proof (cases as)
    case Nil
    then show ?thesis using Cons
      by (simp add: fence_result_def fence_candidate_def bc_fence_open_def Let_def)
  next
    case (Cons b bs)
    then show ?thesis using \<open>xs = a # as\<close>
    proof (cases bs)
      case Nil
      then show ?thesis using \<open>xs = a # as\<close> \<open>as = b # bs\<close>
        by (simp add: fence_result_def fence_candidate_def bc_fence_open_def Let_def)
    next
      case (Cons c cs)
      then show ?thesis using \<open>xs = a # as\<close> \<open>as = b # bs\<close>
        by (auto simp: fence_result_def fence_candidate_def bc_fence_open_def Let_def
          list_ex_iff list_all_iff drop_takeWhile_length split: if_splits)
    qed
  qed
qed

lemma fence_probe_agreement:
  assumes input: "s i = map enc xs" and decode: "\<And>x. dec (enc x) = x"
    and ij: "i \<noteq> j" and empty: "s j = []" and room: "length (s i) \<le> n"
    and cont: "derives n (k (map_option fst (bc_fence_open xs))) s out t"
  shows "derives n (fence_probe i j dec k) s out t"
proof -
  have comp: "dec \<circ> enc = id" by (rule ext) (simp add: decode)
  have decoded: "map dec (s i) = xs" using input by (simp add: comp)
  have run: "derives n (k (fence_result (map dec (s i)))) s out t"
    using cont by (simp only: decoded fence_result_agrees)
  show ?thesis by (rule fence_probe_derives) (rule ij, rule empty, rule room, rule run)
qed

end
