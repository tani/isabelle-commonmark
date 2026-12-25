theory Reference_Definitions
  imports RTG.RTG_Syntax Link_Tail Entity Link_Target_Output
begin

section \<open>Collecting a paragraph's definitions\<close>

text \<open>The source-order archive is accumulated in reverse. Successful scans
  contribute a folded key and two decoded fields between separators, never
  an expanded citation. When a scan fails the remaining paragraph is intact.\<close>

type_synonym def_lane = "tl_lane + unit"
type_synonym def_sym = "scalar + ref_symbol"
type_synonym def_phrase = "(def_lane,def_sym,scalar) phrase"
type_synonym def_store = "(def_lane,def_sym) store"

abbreviation archive_lane :: def_lane where "archive_lane \<equiv> Inr ()"

fun def_char :: "def_sym \<Rightarrow> scalar" where
  "def_char (Inl c) = c" | "def_char _ = scalar_of 0"

definition def_at :: "source \<Rightarrow> source \<Rightarrow> source \<Rightarrow> source \<Rightarrow> source \<Rightarrow> ref_symbol list \<Rightarrow> def_store" where
  "def_at xs d t k f rs = mount Inl (\<lambda>_. map Inr rs) (tl_at xs d t k f [] [] [] [] [])"

abbreviation def_start where "def_start xs rs \<equiv> def_at xs [] [] [] [] rs"

rtg_fragment def_attempt :: def_phrase where
  "def_attempt" ::= \<open>relocate Inl Inl def_char tl_def\<close>
  rtg_end

rtg_fragment def_key :: def_phrase where
  "def_key" ::=
    \<open>route (Inl TlKey) archive_lane (\<lambda>x. [Inr (KeyChar (def_char x))])\<close>
    push "archive_lane" "Inr KeyEnd"
  rtg_end

rtg_fragment def_field :: "tl_lane \<Rightarrow> (scalar \<Rightarrow> ref_symbol) \<Rightarrow> def_phrase" where
  "def_field i code" ::=
    \<open>drain (Inl i) (Inl TlWork)\<close>
    \<open>translate (Inl TlWork) archive_lane def_char (Inr \<circ> code)\<close>
  rtg_end

rtg_fragment def_commit :: def_phrase where
  "def_commit" ::=
    pop "Inl TlFlag"
    def_key
    \<open>def_field TlDest DestChar\<close>
    \<open>def_field TlTitle TitleChar\<close>
    push "archive_lane" "Inr RefEnd"
  rtg_end

text \<open>Every committed definition lengthens the archive by at least its two separators.\<close>

rtg_fragment def_loop :: def_phrase where
  "def_loop" ::=
    while "\<lambda>v. v (Inl TlFlag) \<noteq> None" increases "archive_lane" (
      def_commit def_attempt)
  rtg_end

rtg_fragment definitions :: def_phrase where
  "definitions" ::= def_attempt def_loop
  rtg_end

lemma def_rows [simp]:
  "def_at xs d t k f rs (Inl TlSrc) = map Inl xs"
  "def_at xs d t k f rs (Inl TlDest) = map Inl d"
  "def_at xs d t k f rs (Inl TlTitle) = map Inl t"
  "def_at xs d t k f rs (Inl TlKey) = map Inl k"
  "def_at xs d t k f rs (Inl TlFlag) = map Inl f"
  "def_at xs d t k f rs (Inl TlWork) = []"
  "def_at xs d t k f rs archive_lane = map Inr rs"
  by (simp_all add: def_at_def mount_def)

lemma def_updates:
  "(def_at xs d t k f rs)(Inl TlDest := []) = def_at xs [] t k f rs"
  "(def_at xs d t k f rs)(Inl TlTitle := []) = def_at xs d [] k f rs"
  "(def_at xs d t k f rs)(Inl TlKey := []) = def_at xs d t [] f rs"
  "(def_at xs d t k f rs)(Inl TlFlag := []) = def_at xs d t k [] rs"
  "(def_at xs d t k f rs)(Inl TlWork := []) = def_at xs d t k f rs"
  "(def_at xs d t k f rs)(archive_lane := map Inr ys) = def_at xs d t k f ys"
  by (rule ext; case_tac x; simp add: def_at_def mount_def tl_at_def fun_eq_iff split: tl_lane.splits)+

lemma def_prepend:
  "(def_at xs d t k f rs)(archive_lane := rev (map (Inr \<circ> code) ys) @ map Inr rs) =
     def_at xs d t k f (rev (map code ys) @ rs)"
  "(def_at xs d t k f rs)(archive_lane := Inr x # map Inr rs) = def_at xs d t k f (x#rs)"
  using def_updates(6)[where xs=xs and d=d and t=t and k=k and f=f and rs=rs and ys="rev (map code ys) @ rs"]
    def_updates(6)[where xs=xs and d=d and t=t and k=k and f=f and rs=rs and ys="x#rs"]
  by (simp_all add: rev_map)

lemma def_put:
  assumes "length rs < n"
  shows "derives n (Store archive_lane (Inr x)) (def_at xs d t k f rs) [] (def_at xs d t k f (x#rs))"
  using scalar_put[where i=archive_lane and a="Inr x" and s="def_at xs d t k f rs" and n=n] assms
  by (simp add: def_prepend)

lemma def_key_derives:
  assumes "length rs + length k < n"
  shows "derives n def_key (def_at xs d t k f rs) [] (def_at xs d t [] f (KeyEnd # rev (map KeyChar k) @ rs))"
proof -
  let ?s = "def_at xs d t k f rs"
  let ?p = "\<lambda>x. [Inr (KeyChar (def_char x))] :: def_sym list"
  have eq: "concat (map ?p (?s (Inl TlKey))) = map (Inr \<circ> KeyChar) k"
    by (simp only: def_rows; induction k; simp_all)
  have a: "derives n (route (Inl TlKey) archive_lane ?p) ?s []
      (def_at xs d t [] f (rev (map KeyChar k) @ rs))"
    using route_derives[where s="?s" and src="Inl TlKey" and dst=archive_lane and f="?p" and n=n] assms
    by (simp only: eq, simp only: def_rows def_updates def_prepend length_map; simp)
  show ?thesis unfolding def_key_def by (rule derives_seq0[OF a def_put]) (use assms in \<open>simp add: add.commute\<close>)
qed

end
