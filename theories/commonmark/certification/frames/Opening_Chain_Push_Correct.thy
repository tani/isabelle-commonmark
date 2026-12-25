theory Opening_Chain_Push_Correct
  imports CommonMark_Grammar.Opening_Chain_Push Container_Frames_Correct Opening_Chain_Correct
begin

section \<open>Synthesizing the stack of openings\<close>

subsection \<open>Well-formed openings\<close>

text \<open>An opening records a start number exactly when its marker is
  ordered. Both the push and the stored digit pair rely on this.\<close>

fun bc_open_ok :: "bc_open \<Rightarrow> bool" where
  "bc_open_ok BOQuote = True"
| "bc_open_ok (BOItem (BKBullet c) st need) = (st = None)"
| "bc_open_ok (BOItem (BKOrdered c) st need) = (st \<noteq> None)"

lemma bc_marker_ok:
  assumes "bc_marker xs = Some (key, st, w, after)"
  shows "bc_open_ok (BOItem key st need)"
  using assms unfolding bc_marker_def
  by (auto simp: Let_def split: list.splits if_splits)

lemma bc_item_ok:
  assumes "bc_item ip l = Some (key, st, need, l1)"
  shows "bc_open_ok (BOItem key st need')"
  using assms unfolding bc_item_def
  by (auto simp: Let_def intro: bc_marker_ok split: option.splits if_splits prod.splits)

lemma bc_chain_ok:
  assumes "list_all bc_open_ok acc" "bc_chain acc ipl ipt l = (os, t, l')"
  shows "list_all bc_open_ok os"
  using assms
proof (induction "bc_weight (snd l)" arbitrary: acc ipl ipt l rule: less_induct)
  case less
  show ?case
  proof (cases "bc_quote l")
    case (Some l1)
    have dec: "bc_weight (snd l1) < bc_weight (snd l)" using bc_quote_len[OF Some] .
    have ok: "list_all bc_open_ok (BOQuote # acc)" using less.prems(1) by simp
    have rec: "bc_chain (BOQuote # acc) False False l1 = (os, t, l')"
      using less.prems(2) Some by (subst (asm) bc_chain.simps) simp
    show ?thesis by (rule less.hyps[OF dec ok rec])
  next
    case q: None
    show ?thesis
    proof (cases "bc_item ipl l")
      case (Some m)
      obtain key st need l1 where m: "m = (key, st, need, l1)" by (cases m)
      have h: "bc_item ipl l = Some (key, st, need, l1)" using Some m by simp
      have dec: "bc_weight (snd l1) < bc_weight (snd l)" using bc_item_len[OF h] .
      have ok0: "bc_open_ok (BOItem key st need)" using bc_item_ok[OF h] .
      have ok: "list_all bc_open_ok (BOItem key st need # acc)" using less.prems(1) ok0 by simp
      have rec: "bc_chain (BOItem key st need # acc) False False l1 = (os, t, l')"
        using less.prems(2) q h by (subst (asm) bc_chain.simps) simp
      show ?thesis by (rule less.hyps[OF dec ok rec])
    next
      case None
      then show ?thesis using less.prems q by (subst (asm) bc_chain.simps) (auto split: option.splits)
    qed
  qed
qed


lemma bc_chain_forward_ok:
  assumes "bc_chain [] ipl ipt l = (racc, t, l')"
  shows "list_all bc_open_ok (rev racc)"
  using bc_chain_ok[OF _ assms] by (simp add: list_all_iff)

subsection \<open>The frame summaries after a push\<close>

lemma fr_key_inj: "fr_key key' = fr_key key \<longleftrightarrow> key' = key"
  by (cases key; cases key') simp_all

lemma push1_sum:
  assumes "bc_open_ok x"
  shows "fr_sums (case x of
        BOQuote \<Rightarrow> BFQuote [] # fs
      | BOItem key st need \<Rightarrow> BFItem need [] False #
          (case fs of
             BFList key' st' its g # fs' \<Rightarrow> if key' = key then fs else BFList key st [] False # fs
           | _ \<Rightarrow> BFList key st [] False # fs)) = fr_push1 (open_view x) (fr_sums fs)"
proof (cases x)
  case BOQuote then show ?thesis by (simp add: fr_sums_def)
next
  case (BOItem key st need)
  have new: "fr_sum (BFList key st [] False) = fr_list_new (fst (fr_key key)) (snd (fr_key key))
      (scalar_of (case st of None \<Rightarrow> 0 | Some v \<Rightarrow> v div 32768))
      (scalar_of (case st of None \<Rightarrow> 0 | Some v \<Rightarrow> v mod 32768))"
    using assms BOItem by (cases key; cases st) (auto simp: fr_list_new_def enc_num_def)
  have view: "open_view x = ItemOpen (fst (fr_key key)) (snd (fr_key key))
      (scalar_of (case st of None \<Rightarrow> 0 | Some v \<Rightarrow> v div 32768))
      (scalar_of (case st of None \<Rightarrow> 0 | Some v \<Rightarrow> v mod 32768)) (scalar_of need)"
    using assms BOItem by (cases key; cases st) (auto simp: numbered_def)
  have item: "fr_sum (BFItem need [] False) = FSItem (scalar_of need) False False False False" by simp
  show ?thesis
  proof (cases fs)
    case Nil
    then show ?thesis using BOItem view new item by (simp add: fr_sums_def fr_joins_top_def)
  next
    case (Cons f fs')
    show ?thesis
    proof (cases f)
      case (BFList key' st' its g)
      have j: "fr_joins (fst (fr_key key)) (snd (fr_key key)) (fr_sum f) = (key' = key)"
        using BFList fr_key_inj[of key' key] by (cases key; cases key') (auto simp: fr_joins_def)
      show ?thesis using BOItem view new item Cons BFList j
        by (simp add: fr_sums_def fr_joins_top_def)
    qed (use BOItem view new item Cons in \<open>simp_all add: fr_sums_def fr_joins_top_def fr_joins_def\<close>)
  qed
qed

lemma fr_sums_push:
  assumes "list_all bc_open_ok os"
  shows "fr_sums (bc_push os fs) = fr_pushes (map open_view os) (fr_sums fs)"
  using assms
proof (induction os arbitrary: fs)
  case Nil show ?case by simp
next
  case (Cons x os)
  show ?case using Cons push1_sum[of x fs] by simp
qed

subsection \<open>Productions\<close>

context push_codec
begin

theorem push_opens_bc:
  assumes ne: "A \<noteq> O'" and "s O' = map oenc (map open_view os)" "s A = map enc (fr_sums fs)"
    and ok: "list_all bc_open_ok os" and cap: "length fs + 2 * length os \<le> n"
  shows "derives n (push_opens O' A) s [] (s(O' := [], A := map enc (fr_sums (bc_push os fs))))"
proof -
  have "derives n (push_opens O' A) s [] (s(O' := [], A := map enc (fr_pushes (map open_view os) (fr_sums fs))))"
    by (rule push_opens_derives[OF ne assms(2,3)]) (use cap in \<open>simp add: fr_sums_def\<close>)
  then show ?thesis by (simp only: fr_sums_push[OF ok])
qed

lemma bc_keep_drops:
  assumes "0 < k" "k \<le> length fs"
  shows "bc_keep fs k os = (if fr_drops (fr_sum (rev fs ! (k - 1)))
      (map_option open_view (case os of [] \<Rightarrow> None | x # _ \<Rightarrow> Some x)) then k - 1 else k)"
proof (cases "rev fs ! (k - 1)")
  case (BFList key st its g)
  show ?thesis
  proof (cases os)
    case Nil then show ?thesis using BFList by (simp add: bc_keep_def fr_drops_def)
  next
    case (Cons x os')
    show ?thesis
    proof (cases x)
      case BOQuote then show ?thesis using BFList Cons by (simp add: bc_keep_def fr_drops_def)
    next
      case (BOItem key' st' need')
      have "(key' = key) = (fst (fr_key key') = fst (fr_key key) \<and> snd (fr_key key') = snd (fr_key key))"
        using fr_key_inj[of key' key] by (cases key; cases key') auto
      then show ?thesis using BFList Cons BOItem
        by (cases key'; cases key) (auto simp: bc_keep_def fr_drops_def numbered_def)
    qed
  qed
qed (simp_all add: bc_keep_def fr_drops_def)

theorem keep_probe_bc:
  assumes "0 < k" "k \<le> length fs"
    and "s F = map enc (fr_sums (drop (length fs - k) fs))" "s O' = map oenc (map open_view os)"
  shows "observes n (keep_probe F O') s (bc_keep fs k os < k)"
proof -
  let ?m = "length fs - k"
  have lt: "?m < length fs" using assms(1,2) by simp
  have top: "rev fs ! (k - 1) = fs ! ?m"
    using assms(1,2) lt by (simp add: rev_nth)
  have dr: "drop ?m fs = fs ! ?m # drop (Suc ?m) fs" using lt by (simp add: Cons_nth_drop_Suc)
  have F: "s F = map enc (fr_sum (fs ! ?m) # fr_sums (drop (Suc ?m) fs))"
    using assms(3) dr by (simp add: fr_sums_def)
  have "observes n (keep_probe F O') s (fr_drops (fr_sum (fs ! ?m))
      (case map open_view os of [] \<Rightarrow> None | x # _ \<Rightarrow> Some x))"
    by (rule keep_probe_observes[where s=s and F=F and O'=O' and n=n, OF F assms(4)])
  moreover have "(case map open_view os of [] \<Rightarrow> None | x # _ \<Rightarrow> Some x) =
      map_option open_view (case os of [] \<Rightarrow> None | x # _ \<Rightarrow> Some x)"
    by (cases os) simp_all
  moreover have "(bc_keep fs k os < k) = fr_drops (fr_sum (fs ! ?m))
      (map_option open_view (case os of [] \<Rightarrow> None | x # _ \<Rightarrow> Some x))"
    using bc_keep_drops[OF assms(1,2), of os] top assms(1) by simp
  ultimately show ?thesis by simp
qed

end

end
