theory Inline_Tail_Search_Correct
  imports CommonMark_Grammar.Inline_Tail_Search Link_Tail_Search_Correct Link_Tail_Fields_Correct
begin

definition i_ft_state :: "ft_store \<Rightarrow> scalar option \<Rightarrow> clock_cell list \<Rightarrow> b_cell list \<Rightarrow> piece_cell list \<Rightarrow> in_store" where
  "i_ft_state s q ws zs now = (\<lambda>j. if j \<in> range i_f_lane then
    map i_ft (s (inv i_f_lane j)) else i_at [] q [] ws zs now j)"

lemma i_ft_state_lane [simp]:
  "i_ft_state s q ws zs now (i_f_lane i) = map i_ft (s i)"
  by (simp add: i_ft_state_def inv_f_f[OF i_inj(5)])

lemma i_ft_state_run:
  assumes "derives n p s out t"
  shows "derives n (use_ft p) (i_ft_state s q ws zs now) out (i_ft_state t q ws zs now)"
  by (rule relocate_shared[where f=i_f_lane and enc=i_ft and dec=i_get_f, OF i_inj(5) _ assms])
     (auto simp: i_ft_state_def inv_f_f[OF i_inj(5)])

lemma i_ft_state_fields:
  "i_ft_state (ft_fields xs ar d t k) q ws zs now = i_full xs q ar ws zs now d t k"
  proof (rule ext)
    fix j
    show "i_ft_state (ft_fields xs ar d t k) q ws zs now j = i_full xs q ar ws zs now d t k j"
    proof (cases "j \<in> range i_f_lane")
      case True
      then obtain i where j: "j = i_f_lane i" by blast
      show ?thesis unfolding j
        apply (simp only: i_ft_state_lane)
        by (cases i; simp add: i_f_lane_def i_full_def ft_at_def tl_at_def split: tl_lane.splits)
    next
      case False
      have notlane: "\<And>i. j \<noteq> i_f_lane i" using False by blast
      have a: "j \<noteq> i_src" and b: "j \<noteq> i_archive" and c: "j \<noteq> i_dest" and d: "j \<noteq> i_title" and e: "j \<noteq> i_key"
        using notlane[of "FtTL TlSrc"] notlane[of FtArchive] notlane[of "FtTL TlDest"]
          notlane[of "FtTL TlTitle"] notlane[of "FtTL TlKey"] by (simp_all add: i_f_lane_def)
      show ?thesis using False a b c d e by (simp add: i_ft_state_def i_full_def)
    qed
  qed


lemma i_ft_state_start:
  "i_ft_state (ft_start xs ar) q ws zs now = i_at xs q ar ws zs now"
  by (rule i_ft_state_fields)


lemma i_ft_flag [simp]:
  "i_ft_state s q ws zs now i_flag = map i_ft (s (FtTL TlFlag))"
  "i_ft_state s q ws zs now (IFt FtHit) = map i_ft (s FtHit)"
  using i_ft_state_lane[of s q ws zs now "FtTL TlFlag"]
    i_ft_state_lane[of s q ws zs now FtHit] by (simp_all add: i_f_lane_def)

theorem i_find_post:
  assumes cap: "32 * length after \<le> n" and n: "4000 \<le> n"
    and archive: "length (ref_tape rs) \<le> n"
    and fail: "read_tail rs raw after = None \<Longrightarrow> \<exists>u. derives n failure (i_at after q (ref_tape rs) ws zs now) [] u \<and> Q u"
    and direct: "\<And>d t r. read_tail rs raw after = Some (Target d t,r) \<Longrightarrow>
      length d + length (title_text t) \<le> 4 * (length after - length r) \<Longrightarrow>
      \<exists>u. derives n (hit False) (i_full r q (ref_tape rs) ws zs now (rev d) (rev (title_text t)) []) [] u \<and> Q u"
    and cite: "\<And>d t r key suffix. read_tail rs raw after = Some (Target d t,r) \<Longrightarrow>
      ref_seek key rs = Some (ref_payload (Target d t) @ suffix) \<Longrightarrow> length key \<le> 2997 \<Longrightarrow>
      \<exists>u. derives n (hit True) (i_full r q (ref_tape rs) ws zs now [] [] key) [] u \<and> Q u"
  shows "\<exists>u. derives n (i_find failure hit)
    ((i_at after q (ref_tape rs) ws zs now)(IC CkOut := map i_ck (ck_result (raw_choice raw)))) [] u \<and> Q u"
proof -
  have len: "length after \<le> n" and bound: "2997 \<le> n" using cap n by linarith+
  have cklen: "length (ck_result (raw_choice raw)) \<le> 2998"
    using raw_choice_bound[of raw] by (cases "raw_choice raw") auto
  let ?s = "i_at after q (ref_tape rs) ws zs now"
  let ?initial = "?s(IC CkOut := map i_ck (ck_result (raw_choice raw)))"
  have clear_eq: "?s(IC CkOut := []) = ?s"
    by (rule ext; simp add: i_full_def)
  have clear: "derives n (clear_stack (IC CkOut)) ?initial [] ?s"
    using clear_stack_derives[where n=n and i="IC CkOut" and s="?initial"]
    by (simp only: fun_upd_upd clear_eq)
  have find: "derives n (use_ft (find_tail (raw_choice raw))) ?s []
      (i_ft_state (ft_expected rs raw after) q ws zs now)"
    using i_ft_state_run[OF find_tail_derives[OF len bound archive, where candidate="raw_choice raw" and raw=raw, simplified],
      where q=q and ws=ws and zs=zs and now=now]
    by (simp only: i_ft_state_start)
  have finish: "\<exists>u. derives n (Predict (\<lambda>h. if h i_flag \<noteq> None then use_ft ft_direct_fields ;; hit False
      else if h (IFt FtHit) \<noteq> None then use_ft ft_cite_fields ;; hit True else failure))
    (i_ft_state (ft_expected rs raw after) q ws zs now) [] u \<and> Q u"
  proof (cases "rd_inline_tail after")
    case (Some triple)
    obtain d t r where triple: "triple = (d,t,r)" by (cases triple) auto
    have scan: "rd_inline_tail after = Some (d,t,r)" using Some triple by simp
    have res: "read_tail rs raw after = Some (Target (decode_markup d) (map_option decode_markup t),r)"
      using scan by (simp add: read_tail_def)
    have cost: "length (decode_markup d) + length (title_text (map_option decode_markup t)) \<le>
       4 * (length after - length r)" by (rule rd_inline_cost[OF scan])
    have run: "derives n (use_ft ft_direct_fields)
      (i_ft_state (ft_at (tl_at r (rev d) (tl_tt t) [] [scalar_of 1] [] [] [] [] []) (ref_tape rs) [] [] [] []) q ws zs now) []
      (i_full r q (ref_tape rs) ws zs now (rev (decode_markup d)) (rev (title_text (map_option decode_markup t))) [])"
      using i_ft_state_run[OF ft_direct_fields_derives[OF cap scan, where ar="ref_tape rs"],
        where q=q and ws=ws and zs=zs and now=now] by (simp only: i_ft_state_fields)
    obtain u where hit: "derives n (hit False) (i_full r q (ref_tape rs) ws zs now (rev (decode_markup d)) (rev (title_text (map_option decode_markup t))) []) [] u" and qu: "Q u"
      using direct[OF res cost] by blast
    show ?thesis
      by (rule exI[of _ u]) (use derives_seq0[OF run hit] qu scan in \<open>simp add: ft_expected_def derives.inspect peek_def\<close>)
  next
    case None
    have ref: "rd_reference rs raw after =
      (case choice_decision raw after of None \<Rightarrow> None
       | Some (key,k) \<Rightarrow> map_option (\<lambda>t. (t, drop k after)) (find_target rs key))"
      using choice_reference[where raw=raw and after=after and refs=rs] by simp
    show ?thesis
    proof (cases "choice_decision raw after")
      case NoneChoice: None
      have res: "read_tail rs raw after = None" using None NoneChoice ref by (simp add: read_tail_def)
      obtain u where hit: "derives n failure (i_at after q (ref_tape rs) ws zs now) [] u" and qu: "Q u" using fail[OF res] by blast
      show ?thesis
        by (rule exI[of _ u]) (use hit qu None NoneChoice in \<open>simp add: ft_expected_def i_ft_state_start derives.inspect peek_def\<close>)
    next
      case (Some pair)
      obtain key k where pair: "pair = (key,k)" by (cases pair)
      have choice: "choice_decision raw after = Some (key,k)" using Some pair by simp
      have key: "length key \<le> 2997" by (rule choice_decision_bounds(1)[OF choice])
      show ?thesis
      proof (cases "find_target rs key")
        case NoneTarget: None
        have seek: "ref_seek key rs = None" using NoneTarget ref_seek_find_target by blast
        have res: "read_tail rs raw after = None" using None choice ref NoneTarget by (simp add: read_tail_def)
        obtain u where hit: "derives n failure (i_at after q (ref_tape rs) ws zs now) [] u" and qu: "Q u" using fail[OF res] by blast
        show ?thesis
          by (rule exI[of _ u]) (use hit qu None choice seek in \<open>simp add: ft_expected_def i_ft_state_start derives.inspect peek_def\<close>)
      next
        case (Some target)
        obtain d t where target: "target = Target d t" by (cases target)
        obtain suffix where seek: "ref_seek key rs = Some (ref_payload (Target d t) @ suffix)"
          using ref_seek_target[OF Some] target by blast
        have res: "read_tail rs raw after = Some (Target d t,drop k after)"
          using None choice ref Some target by (simp add: read_tail_def)
        have run: "derives n (use_ft ft_cite_fields)
          (i_ft_state (ft_at (tl_init (drop k after)) (ref_tape rs) [] (map KeyChar key) [] [KeyEnd]) q ws zs now) []
          (i_full (drop k after) q (ref_tape rs) ws zs now [] [] key)"
          using i_ft_state_run[OF ft_cite_fields_derives[of key n "drop k after" "ref_tape rs"],
             where q=q and ws=ws and zs=zs and now=now] key n
          by (simp only: i_ft_state_fields; simp)
        obtain u where hit: "derives n (hit True) (i_full (drop k after) q (ref_tape rs) ws zs now [] [] key) [] u" and qu: "Q u"
          using cite[OF res seek key] by blast
        show ?thesis
          by (rule exI[of _ u]) (use derives_seq0[OF run hit] qu None choice seek in \<open>simp add: ft_expected_def derives.inspect peek_def\<close>)
      qed
    qed
  qed
  have window: "ck_unresult (map i_get_ck (take 2998 (?initial (IC CkOut)))) = raw_choice raw"
    using cklen by (simp add: take_map comp_def)
  obtain u where finish_run: "derives n (Predict (\<lambda>h. if h i_flag \<noteq> None then use_ft ft_direct_fields ;; hit False
      else if h (IFt FtHit) \<noteq> None then use_ft ft_cite_fields ;; hit True else failure))
    (i_ft_state (ft_expected rs raw after) q ws zs now) [] u" and qu: "Q u" using finish by blast
  have result: "derives n (i_find failure hit) ?initial [] u"
    unfolding i_find_def
  proof (rule window_derives)
    show "length (?initial (IC CkOut)) \<le> n" using cklen n by simp
    show "derives n (let candidate = ck_unresult (map i_get_ck (take 2998 (?initial (IC CkOut))) ) in
      clear_stack (IC CkOut) ;; use_ft (find_tail candidate) ;;
      Predict (\<lambda>h. if h i_flag \<noteq> None then use_ft ft_direct_fields ;; hit False
        else if h (IFt FtHit) \<noteq> None then use_ft ft_cite_fields ;; hit True else failure)) ?initial [] u"
      using derives_seq0[OF clear derives_seq0[OF find finish_run]] by (simp only: window Let_def)
  qed
  show ?thesis using result qu by blast
qed


corollary i_find_derives:
  assumes cap: "32 * length after \<le> n" and n: "4000 \<le> n"
    and archive: "length (ref_tape rs) \<le> n"
    and fail: "read_tail rs raw after = None \<Longrightarrow> derives n failure (i_at after q (ref_tape rs) ws zs now) [] u"
    and direct: "\<And>d t r. read_tail rs raw after = Some (Target d t,r) \<Longrightarrow>
      length d + length (title_text t) \<le> 4 * (length after - length r) \<Longrightarrow>
      derives n (hit False) (i_full r q (ref_tape rs) ws zs now (rev d) (rev (title_text t)) []) [] u"
    and cite: "\<And>d t r key suffix. read_tail rs raw after = Some (Target d t,r) \<Longrightarrow>
      ref_seek key rs = Some (ref_payload (Target d t) @ suffix) \<Longrightarrow> length key \<le> 2997 \<Longrightarrow>
      derives n (hit True) (i_full r q (ref_tape rs) ws zs now [] [] key) [] u"
  shows "derives n (i_find failure hit)
    ((i_at after q (ref_tape rs) ws zs now)(IC CkOut := map i_ck (ck_result (raw_choice raw)))) [] u"
  using i_find_post[OF cap n archive, where Q="\<lambda>v. v = u" and failure=failure and hit=hit and q=q and ws=ws and zs=zs and now=now and raw=raw]
    fail direct cite by blast

end
