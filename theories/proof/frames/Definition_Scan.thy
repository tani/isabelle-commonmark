theory Definition_Scan
  imports Markdown.Definitions Tails Lexing.Entities Cuts.Reference_Budget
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
    using derives.toss[where s="?s" and i="Inl TlFlag" and a="Inl (scalar_of 1)" and xs="[]" and n=n]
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
proof -
  have e: "decode_markup [] = []" using decode_markup_bound[of "[]"] by simp
  show ?thesis by (cases t; simp add: rd_entry_def ref_entry_def def_word_def e)
qed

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
    by (rule ref_scan_space) (use success in \<open>simp add: mr_def\<close>)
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

lemma def_loop_spec:
  assumes defs: "spec_definitions xs ds r" and size: "2997 \<le> n" "length xs \<le> n"
    and space: "length rs + length (ref_tape ds) \<le> n"
  shows "derives n def_loop (def_after xs rs) [] (def_start r (rev (ref_tape ds) @ rs))"
  using defs size(2) space
proof (induction arbitrary: rs rule: spec_definitions.induct)
  case (def_stop xs)
  then show ?case by (simp add: def_loop_stop mr_def)
next
  case (def_step x lab d t z k dd tt ds r)
  have parsed: "rd_def x = Some (lab,d,t,z)" by (simp only: mr_def def_step.hyps)
  have key: "(k,Target dd tt) = rd_entry lab d t" using def_step.hyps(2-4) mr_entry_iff by blast
  let ?rs = "rev (ref_entry (rd_entry lab d t)) @ rs"
  have cap: "length rs + length (ref_entry (rd_entry lab d t)) \<le> n" "length ?rs + length (ref_tape ds) \<le> n"
    using def_step.prems(2) by (simp_all add: key; arith)+
  have z: "length z \<le> n" using rd_def_lt[OF parsed] def_step.prems(1) by simp
  show ?case using def_loop_step[OF size(1) def_step.prems(1) parsed cap(1) def_step.IH[OF z cap(2)]]
    by (simp add: key)
qed

lemma definitions_spec:
  assumes defs: "spec_definitions xs ds r" and size: "2997 \<le> n" "length xs \<le> n"
    and space: "length rs + length (ref_tape ds) \<le> n"
  shows "derives n definitions (def_start xs rs) [] (def_start r (rev (ref_tape ds) @ rs))"
  unfolding definitions_def by (rule derives_seq0[OF def_attempt_derives[OF size] def_loop_spec[OF assms]])

theorem definitions_derives:
  assumes "read_defs xs = (ds,r)" "2997 \<le> n" "length xs \<le> n" "length rs + length (ref_tape ds) \<le> n"
  shows "derives n definitions (def_start xs rs) [] (def_start r (rev (ref_tape ds) @ rs))"
  by (rule definitions_spec[OF _ assms(2-4)]) (simp only: read_defs_iff assms(1) HOL.refl)

end
