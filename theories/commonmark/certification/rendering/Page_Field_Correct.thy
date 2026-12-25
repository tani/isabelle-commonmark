theory Page_Field_Correct
  imports CommonMark_Grammar.Page_Field CommonMark_Inlines.Inline_Pass_Correct
begin

lemma pg_scan_chars [simp]:
  "takeWhile pg_is_char (map (PgWord \<circ> PChar) xs @ PgWord PEnd # ys) = map (PgWord \<circ> PChar) xs"
  "dropWhile pg_is_char (map (PgWord \<circ> PChar) xs @ PgWord PEnd # ys) = PgWord PEnd # ys"
  by (induction xs) simp_all

lemma pg_unchar_word [simp]:
  "concat (map pg_unchar (map (PgWord \<circ> PChar) xs)) = map pg_char xs"
  by (induction xs) simp_all

lemma pg_normal_word [simp]:
  "concat (map pg_normal (map (pg_piece \<circ> DoneCell) w)) = map pg_put (normal_word w)"
  by (induction w) simp_all

lemma pg_normal_comp [simp]:
  "concat (map (pg_normal \<circ> (pg_piece \<circ> DoneCell)) w) = map pg_put (normal_word w)"
  by (induction w) simp_all

lemma pg_unchar_comp [simp]:
  "concat (map (pg_unchar \<circ> (PgWord \<circ> PChar)) xs) = map pg_char xs"
  by (induction xs) simp_all

lemma pg_normal_length: "length (normal_word w) \<le> length w"
proof (induction w)
  case Nil then show ?case by simp
next
  case (Cons a w)
  then show ?case by (cases a) simp_all
qed

lemma pg_field_lift:
  assumes run: "derives n inline_field (i_live xs None ar [] []) [] (i_at [] None ar [] [] now)"
  shows "derives n (relocate PgField PgInner pg_inner inline_field)
    (page_at ps ar xs [] out) [] (page_at ps ar [] now out)"
proof (rule relocate_shared[where f=PgField and enc=PgInner and dec=pg_inner, OF _ _ run])
  show "inj PgField" by (simp add: inj_def)
  show "pg_inner (PgInner x) = x" for x by simp
  show "page_at ps ar xs [] out (PgField i) = map PgInner (i_live xs None ar [] [] i)" for i
    by (simp add: page_at_def i_full_def)
  show "page_at ps ar [] now out (PgField i) = map PgInner (i_at [] None ar [] [] now i)" for i
    by (simp add: page_at_def i_full_def)
  fix j assume a: "\<And>i. j \<noteq> PgField i"
  then show "page_at ps ar [] now out j = page_at ps ar xs [] out j"
    by (simp add: page_at_def)
qed


lemma pg_prepare:
  assumes cap: "length (feed xs @ ps) \<le> n"
  shows "derives n (Discard PgPlan ;; scan_while PgPlan PgBack pg_is_char ;; Discard PgPlan ;;
      route PgBack pg_src pg_unchar)
    (page_live (feed xs @ ps) ar out) [] (page_at ps ar xs [] out)"
proof -
  let ?a = "page_live (feed xs @ ps) ar out"
  let ?b = "?a(PgPlan := map PgWord (map PChar xs @ [PEnd] @ ps))"
  let ?c = "?b(PgPlan := map PgWord (PEnd # ps), PgBack := rev (map (PgWord \<circ> PChar) xs))"
  let ?d = "?c(PgPlan := map PgWord ps)"
  have one: "derives n (Discard PgPlan) ?a [] ?b"
    by (rule derives.toss) simp
  have two: "derives n (scan_while PgPlan PgBack pg_is_char) ?b [] ?c"
    using scan_while_derives[of PgPlan PgBack ?b n pg_is_char] cap
    by simp
  have three: "derives n (Discard PgPlan) ?c [] ?d" by (rule derives.toss) simp
  have four: "derives n (route PgBack pg_src pg_unchar) ?d [] (page_at ps ar xs [] out)"
  proof -
    have room: "length (?d pg_src) + length (concat (map pg_unchar (?d PgBack))) \<le> n"
      using cap by (simp add: rev_map)
    have neq: "PgBack \<noteq> pg_src" by simp
    note r = route_derives[OF neq room]
    have eq: "?d(PgBack := [], pg_src := rev (concat (map pg_unchar (?d PgBack))) @ ?d pg_src) = page_at ps ar xs [] out"
      by (rule ext) (simp add: page_at_def rev_map o_def)
    show ?thesis unfolding eq[symmetric] by (rule r)
  qed
  show ?thesis by (rule derives_seq0[OF one derives_seq0[OF two derives_seq0[OF three four]]])
qed

lemma pg_output:
  assumes cap: "length out + length (normal_word w) \<le> n"
  shows "derives n (route pg_done PgOut pg_normal) (page_at ps ar [] (finished w) out) []
    (page_live ps ar (rev (normal_word w) @ out))"
proof -
  have room: "length (page_at ps ar [] (finished w) out PgOut) +
      length (concat (map pg_normal (page_at ps ar [] (finished w) out pg_done))) \<le> n"
    using cap by simp
  have neq: "pg_done \<noteq> PgOut" by simp
  note r = route_derives[OF neq room]
  have eq: "(page_at ps ar [] (finished w) out)(pg_done := [],
      PgOut := rev (concat (map pg_normal (page_at ps ar [] (finished w) out pg_done))) @
        page_at ps ar [] (finished w) out PgOut) = page_live ps ar (rev (normal_word w) @ out)"
    by (rule ext) (simp add: page_at_def rev_map)
  show ?thesis unfolding eq[symmetric] by (rule r)
qed

theorem page_field_derives:
  assumes plan: "length (feed xs @ ps) \<le> n" and archive: "length (ref_tape rs) \<le> n"
    and space: "8192 * (length xs + 1) \<le> n" and out: "length out + 6200 * length xs \<le> n"
  obtains ann packets where "cvi_field rs xs ann" "expands rs packets (inline_stream False ann)"
    "length (pack packets :: unit symbol list) \<le> 6200 * length xs"
    "derives n page_field (page_live (feed xs @ ps) (ref_tape rs) out) []
      (page_live ps (ref_tape rs) (rev (pack packets) @ out))"
proof -
  obtain ann w where field: "cvi_field rs xs ann" and paint: "paints rs w ann"
    and bound: "length w \<le> 6200 * length xs"
    and run: "derives n inline_field (i_live xs None (ref_tape rs) [] []) []
      (i_at [] None (ref_tape rs) [] [] (finished w))"
    by (rule inline_field_derives[OF space archive]) blast
  obtain packets where pack: "(pack packets :: unit symbol list) = normal_word w"
    and expand: "expands rs packets (inline_stream False ann)"
    using paint unfolding paints_def by blast
  have size: "length (normal_word w) \<le> 6200 * length xs"
    using pg_normal_length[of w] bound by arith
  have room: "length out + length (normal_word w) \<le> n" using out size by arith
  have pipeline: "derives n page_field (page_live (feed xs @ ps) (ref_tape rs) out) []
      (page_live ps (ref_tape rs) (rev (normal_word w) @ out))"
    unfolding page_field_def
    by (rule derives_seq0[OF pg_prepare[OF plan] derives_seq0[OF pg_field_lift[OF run] pg_output[OF room]]])
  show thesis by (rule that[OF field expand]) (use size pipeline pack in simp_all)
qed

end
