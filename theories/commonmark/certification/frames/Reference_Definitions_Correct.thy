theory Reference_Definitions_Correct
  imports CommonMark_Grammar.Reference_Definitions Link_Tail_Correct CommonMark_Lookahead.Entity_Correct CommonMark_Lookahead.Reference_Scan_Bounds
begin

section \<open>Committing exactly one successful definition\<close>

lemma def_field_derives:
  assumes src: "s (Inl i) = map Inl (rev ys)" and ne: "i \<noteq> TlWork" and blank: "s (Inl TlWork) = []"
    and len: "length ys \<le> n" and room: "length (s archive_lane) + length (decode_markup ys) \<le> n"
  shows "derives n (def_field i code) s []
     (s(Inl i := [], archive_lane := rev (map (Inr \<circ> code) (decode_markup ys)) @ s archive_lane))"
proof -
  let ?s = "s(Inl i := [], Inl TlWork := map Inl ys)"
  have d: "derives n (drain (Inl i) (Inl TlWork)) s [] ?s"
    using drain_derives[where src="Inl i" and dst="Inl TlWork" and s=s and n=n] src ne blank len
    by (simp add: rev_map)
  have e: "?s(Inl TlWork := []) = s(Inl i := [])" using blank ne by (auto simp: fun_eq_iff)
  have a: "derives n (translate (Inl TlWork) archive_lane def_char (Inr \<circ> code)) ?s []
      (s(Inl i := [], archive_lane := rev (map (Inr \<circ> code) (decode_markup ys)) @ s archive_lane))"
    using translate_derives[where i="Inl TlWork" and j=archive_lane and raw=Inl and dec=def_char and enc="Inr \<circ> code"
      and s="?s" and xs=ys and n=n, OF _ def_char.simps(1) _ len] room
    by (simp only: e; simp)
  show ?thesis unfolding def_field_def by (rule derives_seq0[OF d a])
qed

definition def_word :: "source \<Rightarrow> source \<Rightarrow> source \<Rightarrow> ref_symbol list" where
  "def_word k d t = map KeyChar k @ [KeyEnd] @ map DestChar (decode_markup d) @
        map TitleChar (decode_markup t) @ [RefEnd]"

lemma def_commit_derives:
  assumes dest: "length d \<le> n" and title: "length t \<le> n" and room: "length rs + length (def_word k d t) \<le> n"
  shows "derives n def_commit (def_at xs (rev d) (rev t) k [scalar_of 1] rs) []
     (def_start xs (rev (def_word k d t) @ rs))"
proof -
  let ?s = "def_at xs (rev d) (rev t) k [scalar_of 1] rs"
  let ?a = "KeyEnd # rev (map KeyChar k) @ rs"
  let ?b = "rev (map DestChar (decode_markup d)) @ ?a"
  let ?c = "rev (map TitleChar (decode_markup t)) @ ?b"
  have budget: "length rs + length k < n" "length ?a + length (decode_markup d) \<le> n"
    "length ?b + length (decode_markup t) \<le> n" "length ?c < n"
    using room by (simp_all add: def_word_def; arith)+
  have a: "derives n (Discard (Inl TlFlag)) ?s [] (def_at xs (rev d) (rev t) k [] rs)"
    using scalar_toss[where s="?s" and i="Inl TlFlag" and a="Inl (scalar_of 1)" and xs="[]" and n=n]
    by (simp add: def_updates)
  have b: "derives n (def_field TlDest DestChar) (def_at xs (rev d) (rev t) [] [] ?a) []
       (def_at xs [] (rev t) [] [] ?b)"
    using def_field_derives[where s="def_at xs (rev d) (rev t) [] [] ?a" and i=TlDest and code=DestChar and ys=d and n=n,
        OF _ _ _ dest] budget(2) by (simp only: def_rows def_updates def_prepend length_map; simp)
  have c: "derives n (def_field TlTitle TitleChar) (def_at xs [] (rev t) [] [] ?b) [] (def_start xs ?c)"
    using def_field_derives[where s="def_at xs [] (rev t) [] [] ?b" and i=TlTitle and code=TitleChar and ys=t and n=n,
        OF _ _ _ title] budget(3) by (simp only: def_rows def_updates def_prepend length_map; simp)
  have e: "rev (def_word k d t) @ rs = RefEnd # ?c" by (simp add: def_word_def)
  show ?thesis unfolding def_commit_def e by (rule derives_seq0[OF a derives_seq0[OF def_key_derives[OF budget(1)]
        derives_seq0[OF b derives_seq0[OF c def_put[OF budget(4)]]]]])
qed
definition def_after :: "source \<Rightarrow> ref_symbol list \<Rightarrow> def_store" where
  "def_after xs rs = (case rd_def xs of None \<Rightarrow> def_start xs rs
      | Some (lab,d,t,r) \<Rightarrow> def_at r (rev d) (tl_tt t) (label_key lab) [scalar_of 1] rs)"

lemma def_after_none [simp]: "rd_def xs = None \<Longrightarrow> def_after xs rs = def_start xs rs"
  by (simp add: def_after_def)

lemma def_after_some:
  "rd_def xs = Some (lab,d,t,r) \<Longrightarrow>
     def_after xs rs = def_at r (rev d) (tl_tt t) (label_key lab) [scalar_of 1] rs"
  by (simp add: def_after_def)

lemma def_after_archive [simp]: "def_after xs rs archive_lane = map Inr rs"
  by (simp add: def_after_def split: option.splits prod.splits)

lemma def_attempt_derives:
  assumes "2997 \<le> n" "length xs \<le> n"
  shows "derives n def_attempt (def_start xs rs) [] (def_after xs rs)"
  using mount_derives[where dec=def_char and enc=Inl and r="\<lambda>_::unit. map Inr rs", OF def_char.simps(1) tl_def_agreement[OF assms]]
  unfolding def_attempt_def def_after_def def_at_def by (simp split: option.splits prod.splits)

lemma def_entry_word:
  "ref_entry (rd_entry lab d t) = def_word (label_key lab) d (case t of None \<Rightarrow> [] | Some v \<Rightarrow> v)"
  by (cases t; simp add: rd_entry_def ref_entry_def def_word_def)

lemma ref_entry_nonempty: "ref_entry e \<noteq> []"
proof (cases e)
  case (Pair k tg)
  then show ?thesis by (cases tg) (simp add: ref_entry_def)
qed

lemma def_loop_stop: "derives n def_loop (def_start xs rs) [] (def_start xs rs)"
  unfolding def_loop_def by (rule derives.stop) (simp add: peek_def)

text \<open>A taken back edge follows a committed definition, which has added at least
  the two separators to the archive.\<close>

lemma def_loop_step:
  assumes size: "2997 \<le> n" "length xs \<le> n" and success: "rd_def xs = Some (lab,d,t,r)"
    and space: "length rs + length (ref_entry (rd_entry lab d t)) \<le> n"
    and continuation: "derives n def_loop (def_after r (rev (ref_entry (rd_entry lab d t)) @ rs)) [] out"
  shows "derives n def_loop (def_after xs rs) [] out"
proof -
  let ?s = "def_at r (rev d) (tl_tt t) (label_key lab) [scalar_of 1] rs"
  let ?rs = "rev (ref_entry (rd_entry lab d t)) @ rs"
  let ?z = "def_start r ?rs"
  have lengths: "Suc (length lab + length d + title_cost t + length r) \<le> length xs"
    by (rule rd_scan_space[OF success])
  have cap: "length d \<le> n" "length (case t of None \<Rightarrow> [] | Some v \<Rightarrow> v) \<le> n" "length r \<le> n"
    using lengths size(2) by (cases t; simp_all add: title_cost_def; arith)+
  have b: "derives n def_commit ?s [] ?z"
    unfolding tl_tt_def def_entry_word by (rule def_commit_derives[OF cap(1,2) space[unfolded def_entry_word]])
  have c: "derives n def_attempt ?z [] (def_after r ?rs)" by (rule def_attempt_derives[OF size(1) cap(3)])
  let ?g = "\<lambda>v::(def_lane,def_sym) tops. v (Inl TlFlag) \<noteq> None"
  have active: "?g (peek ?s)" by (simp add: peek_def)
  have grow: "?g (peek (def_after r ?rs)) \<Longrightarrow> decreases (Accumulate archive_lane) ?s (def_after r ?rs)"
    using ref_entry_nonempty[of "rd_entry lab d t"] by simp
  have "derives n (Repeat (Accumulate archive_lane) ?g (def_commit ;; def_attempt)) ?s [] out"
    by (rule derives_more0[OF active derives_seq0[OF b c] continuation[unfolded def_loop_def] grow])
  then show ?thesis unfolding def_loop_def def_after_some[OF success] .
qed

declare rd_defs.simps [simp del]

lemma rd_defs_acc:
  "rd_defs acc s = (rev acc @ fst (rd_defs [] s), snd (rd_defs [] s))"
proof (induction s arbitrary: acc rule: length_induct)
  case (1 s)
  show ?case
  proof (cases "rd_def s")
    case None
    then show ?thesis by (simp add: rd_defs.simps[of acc s] rd_defs.simps[of "[]" s])
  next
    case (Some v)
    obtain lab d t r where v: "rd_def s = Some (lab,d,t,r)" using Some by (cases v) simp
    have lt: "length r < length s" by (rule rd_def_lt[OF v])
    have a: "rd_defs (rd_entry lab d t # acc) r = (rev (rd_entry lab d t # acc) @ fst (rd_defs [] r), snd (rd_defs [] r))"
      by (rule 1(1)[rule_format, OF lt])
    have b: "rd_defs [rd_entry lab d t] r = (rev [rd_entry lab d t] @ fst (rd_defs [] r), snd (rd_defs [] r))"
      by (rule 1(1)[rule_format, OF lt])
    show ?thesis by (simp only: rd_defs.simps[of acc s] rd_defs.simps[of "[]" s] v option.simps prod.case a b; simp)
  qed
qed

lemma def_loop_rd:
  assumes size: "2997 \<le> n"
  shows "\<forall>rs. length s \<le> n \<longrightarrow> length rs + length (ref_tape (fst (rd_defs [] s))) \<le> n \<longrightarrow>
    derives n def_loop (def_after s rs) [] (def_start (snd (rd_defs [] s)) (rev (ref_tape (fst (rd_defs [] s))) @ rs))"
proof (induction s rule: length_induct)
  case (1 s)
  show ?case
  proof (intro allI impI)
    fix rs :: "ref_symbol list"
    assume sn: "length s \<le> n" and sp: "length rs + length (ref_tape (fst (rd_defs [] s))) \<le> n"
    show "derives n def_loop (def_after s rs) [] (def_start (snd (rd_defs [] s)) (rev (ref_tape (fst (rd_defs [] s))) @ rs))"
    proof (cases "rd_def s")
      case None
      then have "rd_defs [] s = ([], s)" by (simp add: rd_defs.simps)
      then show ?thesis using None by (simp add: def_loop_stop)
    next
      case (Some v)
      obtain lab d t r where parsed: "rd_def s = Some (lab,d,t,r)" using Some by (cases v) simp
      let ?e = "rd_entry lab d t"
      let ?F = "fst (rd_defs [] r)"
      let ?rs = "rev (ref_entry ?e) @ rs"
      have lt: "length r < length s" by (rule rd_def_lt[OF parsed])
      have unf: "rd_defs [] s = (?e # ?F, snd (rd_defs [] r))"
        by (simp only: rd_defs.simps[of "[]" s] parsed option.simps prod.case rd_defs_acc[of "[?e]" r] rev.simps append.simps)
      note total = sp[unfolded unf fst_conv ref_tape_cons length_append]
      have cap: "length rs + length (ref_entry ?e) \<le> n" using total by linarith
      have rem: "length ?rs + length (ref_tape ?F) \<le> n"
        using total by (simp only: length_append length_rev; linarith)
      have z: "length r \<le> n" using lt sn by simp
      have ih: "derives n def_loop (def_after r ?rs) [] (def_start (snd (rd_defs [] r)) (rev (ref_tape ?F) @ ?rs))"
        using 1(1)[rule_format, OF lt z rem] .
      show ?thesis using def_loop_step[OF size sn parsed cap ih] by (simp add: unf)
    qed
  qed
qed

theorem definitions_derives:
  assumes "read_defs xs = (ds,r)" "2997 \<le> n" "length xs \<le> n" "length rs + length (ref_tape ds) \<le> n"
  shows "derives n definitions (def_start xs rs) [] (def_start r (rev (ref_tape ds) @ rs))"
proof -
  have ds: "ds = fst (rd_defs [] xs)" and r: "r = snd (rd_defs [] xs)"
    using assms(1) by (simp_all add: read_defs_def)
  have sp: "length rs + length (ref_tape (fst (rd_defs [] xs))) \<le> n" using assms(4) by (simp add: ds)
  have loop: "derives n def_loop (def_after xs rs) [] (def_start r (rev (ref_tape ds) @ rs))"
    unfolding ds r by (rule def_loop_rd[OF assms(2), rule_format, OF assms(3) sp])
  show ?thesis unfolding definitions_def by (rule derives_seq0[OF def_attempt_derives[OF assms(2,3)] loop])
qed

end
