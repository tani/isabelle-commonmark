theory Link_Tail_Search
  imports Link_Tail Link_Target_Output Reference_Key_Prediction RTG.RTG_Syntax
begin

section \<open>Private bank for finding inline tails\<close>

datatype ft_lane = FtTL tl_lane | FtArchive | FtBack | FtKey | FtKeyBack | FtHit

instance ft_lane :: finite
proof
  have e: "UNIV = range FtTL \<union> {FtArchive, FtBack, FtKey, FtKeyBack, FtHit}"
    by (auto; case_tac x; auto)
  show "finite (UNIV :: ft_lane set)" by (subst e) simp
qed

type_synonym ft_cell = "scalar + ref_symbol"
type_synonym ft_store = "(ft_lane, ft_cell) store"
type_synonym ft_phrase = "(ft_lane, ft_cell,scalar) phrase"

fun ft_scalar :: "ft_cell \<Rightarrow> scalar" where
  "ft_scalar (Inl c) = c" | "ft_scalar (Inr _) = scalar_of 0"

fun ft_ref :: "ft_cell \<Rightarrow> ref_symbol" where
  "ft_ref (Inr c) = c" | "ft_ref (Inl _) = RefEnd"

fun ft_unlane :: "ft_lane \<Rightarrow> tl_lane option" where
  "ft_unlane (FtTL i) = Some i" | "ft_unlane _ = None"

definition ft_at :: "(tl_lane, scalar) store \<Rightarrow> ref_symbol list \<Rightarrow> ref_symbol list \<Rightarrow>
    ref_symbol list \<Rightarrow> ref_symbol list \<Rightarrow> ref_symbol list \<Rightarrow> ft_store" where
  "ft_at s archive back key keyback hit = (\<lambda>i. case i of
      FtTL j \<Rightarrow> map Inl (s j) | FtArchive \<Rightarrow> map Inr archive | FtBack \<Rightarrow> map Inr back
    | FtKey \<Rightarrow> map Inr key | FtKeyBack \<Rightarrow> map Inr keyback | FtHit \<Rightarrow> map Inr hit)"

abbreviation ft_start :: "source \<Rightarrow> ref_symbol list \<Rightarrow> ft_store" where
  "ft_start after archive \<equiv> ft_at (tl_init after) archive [] [] [] []"

lemma ft_at_tl [simp]: "ft_at s a b k kb h (FtTL i) = map Inl (s i)"
  by (simp add: ft_at_def)

lemma ft_at_archive [simp]:
  "ft_at s a b k kb h FtArchive = map Inr a"
  "ft_at s a b k kb h FtBack = map Inr b"
  "ft_at s a b k kb h FtKey = map Inr k"
  "ft_at s a b k kb h FtKeyBack = map Inr kb"
  "ft_at s a b k kb h FtHit = map Inr h"
  by (simp_all add: ft_at_def)

lemma ft_tl_bank: "bank FtTL Inl (\<lambda>s. ft_at s a b k kb h)"
  unfolding bank_def ft_at_def
  by (auto simp: fun_eq_iff split: ft_lane.splits)

lemma ft_tl_run:
  "derives n p s out t \<Longrightarrow> derives n (relocate FtTL Inl ft_scalar p)
    (ft_at s a b k kb h) out (ft_at t a b k kb h)"
  by (rule relocate_derives[OF ft_tl_bank]) simp_all

lemma ft_at_key_update:
  "(ft_at s a b k kb h)(FtKey := map Inr k') = ft_at s a b k' kb h"
  by (rule ext) (case_tac x; simp add: ft_at_def)

lemma ft_at_src_update:
  "(ft_at s a b k kb h)(FtTL TlSrc := map Inl xs) = ft_at (s(TlSrc := xs)) a b k kb h"
  by (rule ext) (case_tac x; simp add: ft_at_def)

lemma ft_key_push:
  assumes "length key \<le> n"
  shows "derives n (pushes FtKey (rev (map (Inr \<circ> KeyChar) key)))
    (ft_at s a b [] kb h) [] (ft_at s a b (map KeyChar key) kb h)"
proof -
  have run: "derives n (pushes FtKey (rev (map (Inr \<circ> KeyChar) key)))
      (ft_at s a b [] kb h) []
      ((ft_at s a b [] kb h)(FtKey := map Inr (map KeyChar key)))"
    using pushes_derives[of "ft_at s a b [] kb h" FtKey "rev (map (Inr \<circ> KeyChar) key)" n] assms
    by simp
  show ?thesis using run by (simp only: ft_at_key_update)
qed

rtg_fragment ft_lookup :: "source \<Rightarrow> nat \<Rightarrow> ft_phrase" where
  "ft_lookup key consumed" ::=
    \<open>pushes FtKey (rev (map (Inr \<circ> KeyChar) (take 2997 key)))\<close>
    (\<open>ref_search FtKey FtKeyBack FtArchive FtBack FtHit (Inr KeyEnd) ft_ref\<close>
     \<open>cursor_transfer FtBack FtArchive\<close>)
    if_top "\<lambda>h. h FtHit = None" (
      \<open>clear_stack FtKey\<close>
    ) else_top (
      \<open>discard (FtTL TlSrc) (min 1001 consumed)\<close>)
rtg_end

lemma ft_search_restore:
  assumes "length key \<le> n" "length (ref_tape rs) \<le> n" "0 < n"
  shows "derives n (ref_search FtKey FtKeyBack FtArchive FtBack FtHit (Inr KeyEnd) ft_ref ;;
      cursor_transfer FtBack FtArchive)
    (ft_at s (ref_tape rs) [] (map KeyChar key) [] []) []
    (ft_at s (ref_tape rs) [] (map KeyChar key) []
      (if ref_seek key rs = None then [] else [KeyEnd]))"
proof -
  let ?s = "ft_at s (ref_tape rs) [] (map KeyChar key) [] []"
  obtain t where run: "derives n (ref_search FtKey FtKeyBack FtArchive FtBack FtHit (Inr KeyEnd) ft_ref) ?s [] t"
    and k: "t FtKey = ?s FtKey" and kb: "t FtKeyBack = []"
    and arch: "rev (t FtBack) @ t FtArchive = map Inr (ref_tape rs)"
    and hit: "t FtHit = (if ref_seek key rs = None then [] else [Inr KeyEnd])"
    and other: "\<And>i. i \<notin> {FtKey,FtKeyBack,FtArchive,FtBack,FtHit} \<Longrightarrow> t i = ?s i"
    using ref_search_all[where kr=FtKey and kb=FtKeyBack and dr=FtArchive and db=FtBack
      and flag=FtHit and enc=Inr and dec=ft_ref and mark="Inr KeyEnd" and key=key and rs=rs
      and s="?s" and n=n] assms
    by (auto simp: comp_def)
  obtain u where restore: "derives n (cursor_transfer FtBack FtArchive) t [] u"
    and back_eq: "u FtBack = []" and archive: "u FtArchive = map Inr (ref_tape rs)"
    and other2: "\<And>i. i \<noteq> FtBack \<Longrightarrow> i \<noteq> FtArchive \<Longrightarrow> u i = t i"
    by (rule ref_restore_definitions[where db=FtBack and dr=FtArchive and s=t
          and contents="map Inr (ref_tape rs)" and n=n]) (use assms arch in auto)
  have ue: "u = ft_at s (ref_tape rs) [] (map KeyChar key) []
      (if ref_seek key rs = None then [] else [KeyEnd])"
    by (rule ext) (case_tac x; use back_eq archive other2 k kb hit other in \<open>auto simp: ft_at_def\<close>)
  show ?thesis using derives.seq[OF run restore] by (simp only: append_Nil ue)
qed

lemma ft_lookup_derives:
  assumes key: "length key \<le> 2997" and n: "2997 \<le> n"
    and archive: "length (ref_tape rs) \<le> n"
    and count: "consumed \<le> 1001" "consumed \<le> length after"
  shows "derives n (ft_lookup key consumed) (ft_start after (ref_tape rs)) []
    (if ref_seek key rs = None then ft_start after (ref_tape rs)
     else ft_at (tl_init (drop consumed after)) (ref_tape rs) [] (map KeyChar key) [] [KeyEnd])"
proof -
  have pos: "0 < n" and len: "length key \<le> n" using key n by simp_all
  have push: "derives n (pushes FtKey (rev (map (Inr \<circ> KeyChar) key)))
      (ft_start after (ref_tape rs)) []
      (ft_at (tl_init after) (ref_tape rs) [] (map KeyChar key) [] [])"
    by (rule ft_key_push[OF len])
  have search: "derives n (ref_search FtKey FtKeyBack FtArchive FtBack FtHit (Inr KeyEnd) ft_ref ;;
      cursor_transfer FtBack FtArchive)
      (ft_at (tl_init after) (ref_tape rs) [] (map KeyChar key) [] []) []
      (ft_at (tl_init after) (ref_tape rs) [] (map KeyChar key) []
        (if ref_seek key rs = None then [] else [KeyEnd]))"
    by (rule ft_search_restore[OF len archive pos])
  show ?thesis
  proof (cases "ref_seek key rs = None")
    case True
    let ?s = "ft_at (tl_init after) (ref_tape rs) [] (map KeyChar key) [] []"
    have clear: "derives n (clear_stack FtKey) ?s [] (ft_start after (ref_tape rs))"
    proof -
      have eq: "?s(FtKey := []) = ft_start after (ref_tape rs)"
        using ft_at_key_update[where s="tl_init after" and a="ref_tape rs" and b="[]"
          and k="map KeyChar key" and kb="[]" and h="[]" and k'= "[]"] by simp
      show ?thesis using clear_stack_derives[where i=FtKey and n=n and s="?s"] by (simp only: eq)
    qed
    have inspect: "derives n (Predict (\<lambda>h. if h FtHit = None then clear_stack FtKey
        else discard (FtTL TlSrc) (min 1001 consumed))) ?s [] (ft_start after (ref_tape rs))"
      using clear by (simp add: derives.inspect peek_def)
    show ?thesis using derives_seq0[OF push derives_seq0[OF search[unfolded if_P[OF True]] inspect]]
      key count True by (simp add: ft_lookup_def)
  next
    case False
    let ?s = "ft_at (tl_init after) (ref_tape rs) [] (map KeyChar key) [] [KeyEnd]"
    have drop: "derives n (discard (FtTL TlSrc) consumed) ?s []
      (ft_at (tl_init (drop consumed after)) (ref_tape rs) [] (map KeyChar key) [] [KeyEnd])"
      using discard_take[where k=consumed and s="?s" and i="FtTL TlSrc" and n=n] count
      by (simp add: ft_at_src_update tl_at_src drop_map)
    have inspect: "derives n (Predict (\<lambda>h. if h FtHit = None then clear_stack FtKey
        else discard (FtTL TlSrc) (min 1001 consumed))) ?s []
      (ft_at (tl_init (drop consumed after)) (ref_tape rs) [] (map KeyChar key) [] [KeyEnd])"
      using drop count by (simp add: derives.inspect peek_def)
    show ?thesis using derives_seq0[OF push derives_seq0[OF search[unfolded if_not_P[OF False]] inspect]]
      key count by (simp only: ft_lookup_def take_all if_not_P[OF False])
  qed
qed

rtg_fragment find_tail :: "source option \<Rightarrow> ft_phrase" where
  "find_tail shortcut" ::=
    \<open>relocate FtTL Inl ft_scalar tl_inline\<close>
    if_top "\<lambda>h. h (FtTL TlFlag) \<noteq> None" (
      empty
    ) else_top (
      bind_top "window (FtTL TlSrc) 1001" "xs" (
        case_top "choose_after (map_option (take 2997) shortcut) (map ft_scalar xs)"
          on "None" (empty)
          on "Some (key, consumed)" (\<open>ft_lookup key consumed\<close>)))
rtg_end

end
