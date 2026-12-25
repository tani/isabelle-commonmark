theory Link_Tail_Search_Correct
  imports CommonMark_Grammar.Link_Tail_Search CommonMark_Frames.Link_Tail_Correct Key_Source
    Reference_Choice_Correct
begin

section \<open>Tail-search agreement\<close>

definition ft_expected :: "references \<Rightarrow> source \<Rightarrow> source \<Rightarrow> ft_store" where
  "ft_expected rs raw after =
    (case rd_inline_tail after of
      Some (d,t,r) \<Rightarrow> ft_at (tl_at r (rev d) (tl_tt t) [] [scalar_of 1] [] [] [] [] [])
        (ref_tape rs) [] [] [] []
    | None \<Rightarrow> (case choice_decision raw after of
        None \<Rightarrow> ft_start after (ref_tape rs)
      | Some (key,k) \<Rightarrow> if ref_seek key rs = None then ft_start after (ref_tape rs)
        else ft_at (tl_init (drop k after)) (ref_tape rs) [] (map KeyChar key) [] [KeyEnd]))"

lemma ft_decision_derives:
  assumes len: "length after \<le> n" and n: "2997 \<le> n" and ar: "length (ref_tape rs) \<le> n"
  shows "derives n (window (FtTL TlSrc) 1001 (\<lambda>xs.
       case choose_after (map_option (take 2997) (raw_choice raw)) (map ft_scalar xs) of
         None \<Rightarrow> Silent | Some (key,k) \<Rightarrow> ft_lookup key k))
     (ft_start after (ref_tape rs)) []
     (case choice_decision raw after of None \<Rightarrow> ft_start after (ref_tape rs)
      | Some (key,k) \<Rightarrow> if ref_seek key rs = None then ft_start after (ref_tape rs)
        else ft_at (tl_init (drop k after)) (ref_tape rs) [] (map KeyChar key) [] [KeyEnd])"
proof -
  have trunc: "map_option (take 2997) (raw_choice raw) = raw_choice raw"
    using raw_choice_bound by (cases "raw_choice raw") auto
  have choice: "choose_after (map_option (take 2997) (raw_choice raw))
      (map ft_scalar (take 1001 (ft_start after (ref_tape rs) (FtTL TlSrc)))) = choice_decision raw after"
    using choose_after_correct[of raw after] by (simp add: trunc take_map comp_def)
  show ?thesis
  proof (rule window_derives[where i="FtTL TlSrc" and n=n])
    show "length (ft_start after (ref_tape rs) (FtTL TlSrc)) \<le> n" using len by simp
    show "derives n (case choose_after (map_option (take 2997) (raw_choice raw))
         (map ft_scalar (take 1001 (ft_start after (ref_tape rs) (FtTL TlSrc)))) of
        None \<Rightarrow> Silent | Some (key,k) \<Rightarrow> ft_lookup key k)
      (ft_start after (ref_tape rs)) []
      (case choice_decision raw after of None \<Rightarrow> ft_start after (ref_tape rs)
       | Some (key,k) \<Rightarrow> if ref_seek key rs = None then ft_start after (ref_tape rs)
         else ft_at (tl_init (drop k after)) (ref_tape rs) [] (map KeyChar key) [] [KeyEnd])"
    proof (cases "choice_decision raw after")
      case None then show ?thesis using choice by (simp add: derives.skip)
    next
      case (Some pair)
      obtain key k where pair: "pair = (key,k)" by (cases pair)
      have dec: "choice_decision raw after = Some (key,k)" using Some pair by simp
      have bounds: "length key \<le> 2997" "k \<le> 1001" "k \<le> length after"
        by (rule choice_decision_bounds[OF dec])+
      show ?thesis using ft_lookup_derives[OF bounds(1) n ar bounds(2,3)] choice dec by simp
    qed
  qed
qed

theorem find_tail_derives:
  assumes len: "length after \<le> n" and n: "2997 \<le> n"
    and ar: "length (ref_tape rs) \<le> n" and shortcut: "candidate = raw_choice raw"
  shows "derives n (find_tail candidate) (ft_start after (ref_tape rs)) []
      (ft_expected rs raw after)"
proof -
  have pos: "0 < n" using n by simp
  note inline = ft_tl_run[OF tl_inline_agreement[OF pos len],
      where a="ref_tape rs" and b="[]" and k="[]" and kb="[]" and h="[]"]
  show ?thesis
  proof (cases "rd_inline_tail after")
    case None
    have first: "derives n (relocate FtTL Inl ft_scalar tl_inline)
        (ft_start after (ref_tape rs)) [] (ft_start after (ref_tape rs))"
      using inline None by simp
    have second: "derives n (Predict (\<lambda>h. if h (FtTL TlFlag) \<noteq> None then Silent
        else window (FtTL TlSrc) 1001 (\<lambda>xs.
          case choose_after (map_option (take 2997) candidate) (map ft_scalar xs) of
            None \<Rightarrow> Silent | Some (key,k) \<Rightarrow> ft_lookup key k)))
      (ft_start after (ref_tape rs)) [] (ft_expected rs raw after)"
      using ft_decision_derives[OF len n ar, of raw] None shortcut
      by (simp add: ft_expected_def peek_def derives.inspect)
    show ?thesis using derives_seq0[OF first second] by (simp only: find_tail_def)
  next
    case (Some triple)
    obtain d t r where triple: "triple = (d,t,r)" by (cases triple) auto
    let ?s = "ft_at (tl_at r (rev d) (tl_tt t) [] [scalar_of 1] [] [] [] [] [])
        (ref_tape rs) [] [] [] []"
    have first: "derives n (relocate FtTL Inl ft_scalar tl_inline) (ft_start after (ref_tape rs)) [] ?s"
      using inline Some triple by simp
    have second: "derives n (Predict (\<lambda>h. if h (FtTL TlFlag) \<noteq> None then Silent
        else window (FtTL TlSrc) 1001 (\<lambda>xs.
          case choose_after (map_option (take 2997) candidate) (map ft_scalar xs) of
            None \<Rightarrow> Silent | Some (key,k) \<Rightarrow> ft_lookup key k))) ?s [] ?s"
      by (simp add: derives.inspect derives.skip peek_def)
    show ?thesis using derives_seq0[OF first second] Some triple
      by (simp add: find_tail_def ft_expected_def)
  qed
qed

lemma ref_seek_find_target:
  "ref_seek key rs = None \<longleftrightarrow> find_target rs key = None"
  by (induction rs) (auto split: prod.splits if_splits)

lemma ref_seek_target:
  assumes "find_target rs key = Some target"
  shows "\<exists>suffix. ref_seek key rs = Some (ref_payload target @ suffix)"
  using assms by (induction rs) (auto split: prod.splits if_splits)

definition ft_represents :: "references \<Rightarrow> source \<Rightarrow> (target \<times> source) option \<Rightarrow> ft_store \<Rightarrow> bool" where
  "ft_represents rs after res s \<longleftrightarrow>
    (res = None \<and> s = ft_start after (ref_tape rs)) \<or>
    (\<exists>d t r. res = Some (Target (decode_markup d) (map_option decode_markup t),r) \<and>
      s = ft_at (tl_at r (rev d) (tl_tt t) [] [scalar_of 1] [] [] [] [] [])
        (ref_tape rs) [] [] [] []) \<or>
    (\<exists>key k target suffix. find_target rs key = Some target \<and>
      ref_seek key rs = Some (ref_payload target @ suffix) \<and> res = Some (target,drop k after) \<and>
      s = ft_at (tl_init (drop k after)) (ref_tape rs) [] (map KeyChar key) [] [KeyEnd])"

lemma ft_expected_represents:
  "ft_represents rs after (read_tail rs raw after) (ft_expected rs raw after)"
proof (cases "rd_inline_tail after")
  case (Some triple)
  then show ?thesis
    by (cases triple; auto simp: ft_represents_def ft_expected_def read_tail_def)
next
  case None
  have ref: "rd_reference rs raw after =
    (case choice_decision raw after of None \<Rightarrow> None
     | Some (key,k) \<Rightarrow> map_option (\<lambda>t. (t, drop k after)) (find_target rs key))"
    using choice_reference[where raw=raw and after=after and refs=rs] by simp
  show ?thesis using None ref ref_seek_find_target[of _ rs] ref_seek_target[where rs=rs]
    by (auto simp: ft_represents_def ft_expected_def read_tail_def
       split: option.splits prod.splits; blast)
qed

corollary find_tail_read_tail:
  assumes "length after \<le> n" "2997 \<le> n" "length (ref_tape rs) \<le> n"
    "candidate = raw_choice raw"
  obtains s where "derives n (find_tail candidate) (ft_start after (ref_tape rs)) [] s"
    "ft_represents rs after (read_tail rs raw after) s"
  by (rule that[OF find_tail_derives[OF assms] ft_expected_represents])

end
