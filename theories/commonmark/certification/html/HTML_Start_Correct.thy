theory HTML_Start_Correct
  imports CommonMark_Grammar.HTML_Start HTML_Tag_Correct HTML_Prefix_Correct
begin

locale html_input =
  fixes i j u :: 'i and put :: "tag_state \<Rightarrow> 'a" and get :: "'a \<Rightarrow> tag_state"
    and enc :: "scalar \<Rightarrow> 'a" and dec :: "'a \<Rightarrow> scalar" and n :: nat and xs :: source
    and s :: "('i,'a) store"
  assumes dis: "distinct [i,j,u]" and inv: "\<And>q. get (put q) = q" and pos: "0 < n"
    and reg: "s u = []" "s j = []" and cap: "length xs \<le> n"
    and raw: "s i = map enc xs" and decode: "\<And>c. dec (enc c) = c"
begin

lemma whole_tag_observes:
  "observes n (whole_tag i j u put get dec close) s
     (case (if close then hx_close xs else hx_open xs) of None \<Rightarrow> False | Some z \<Rightarrow> list_all horizontal z)"
proof -
  let ?h = "if close then hx_close xs else hx_open xs"
  note scan = tag_scan_derives[where s=s and enc=enc and dec=dec and put=put and get=get and close=close,
    OF dis inv pos reg cap raw decode]
  show ?thesis
  proof (cases ?h)
    case None
    have src: "peek s j = None" using reg by (simp add: peek_def)
    show ?thesis unfolding whole_tag_def
      by (rule observesI, rule derives_seq0[OF scan[unfolded None option.case]], rule derives.inspect)
         (simp only: src None option.case if_True HOL.refl)
  next
    case (Some z)
    let ?p = "take (length xs - length z) xs"
    let ?t = "s(i := map enc z, j := rev (map enc ?p))"
    have rest: "tag_rest (TagStart close) xs = Some z" using Some
      by (cases close) (simp_all add: tag_close_agrees tag_open_agrees)
    from leftover_suffix[OF rest] have eq: "xs = ?p @ z" and lt: "length z < length xs" by auto
    have ti: "?t i = map enc z" and tj: "?t j = rev (map enc ?p)" and tu: "?t u = []" using dis reg by auto
    have size: "length (?t j) + length (?t i) \<le> n" using lt cap by (simp only: tj ti length_rev length_map length_take; simp)
    have full: "?t j \<noteq> []" using lt by (cases xs) auto
    have nonempty: "peek ?t j \<noteq> None" using full unfolding peek_def by (cases "?t j") auto
    have same: "?t(j := [], i := rev (?t j) @ ?t i) = s"
    proof -
      have recover: "rev (?t j) @ ?t i = s i" by (simp only: tj ti rev_rev_ident map_append[symmetric] eq[symmetric] raw)
      show ?thesis by (simp only: recover; use dis reg in \<open>auto simp: fun_eq_iff\<close>)
    qed
    have backtrack: "derives n (drain j i) ?t [] s"
      by (rule drain_derives[where src=j and dst=i and s="?t", OF _ size, unfolded same]) (use dis in auto)
    have iu: "i \<noteq> u" using dis by simp
    have fits: "length (?t i) \<le> n" using size by simp
    have yes: "list_all (\<lambda>a. horizontal (dec a)) (?t i) = list_all horizontal z"
      by (simp only: ti; simp add: list_all_iff decode)
    show ?thesis unfolding whole_tag_def
      apply (rule observesI, rule derives_seq0[OF scan[unfolded Some option.case]], rule derives.inspect)
      apply (simp only: nonempty if_False)
      apply (rule all_probe_derives[OF iu tu fits], rule derives_seq0[OF backtrack])
      by (simp only: yes Some option.case)
  qed
qed

lemma type_seven_observes:
  "observes n (type_seven i j u put get dec) s (hx_c7 xs)"
proof -
  have size: "length (s i) \<le> n" using cap by (simp add: raw)
  have word: "map dec (s i) = xs" by (simp add: raw comp_def decode)
  have r: "observes n (html_raw_name_probe i dec) s (hx_name_raw (hx_open_name xs))"
    using html_raw_name_probe_agreement[where s=s and i=i and dec=dec, OF size] by (simp only: word)
  have close: "observes n (whole_tag i j u put get dec True) s
     (case hx_close xs of None \<Rightarrow> False | Some z \<Rightarrow> list_all horizontal z)"
    using whole_tag_observes[of True] by simp
  have open_tag: "observes n (whole_tag i j u put get dec False) s
     (case hx_open xs of None \<Rightarrow> False | Some z \<Rightarrow> list_all horizontal z)"
    using whole_tag_observes[of False] by simp
  have other: "observes n (ask_then (html_raw_name_probe i dec) (\<lambda>b. if b then answer False
      else whole_tag i j u put get dec False)) s
     (case hx_open xs of Some z \<Rightarrow> list_all horizontal z \<and> \<not> hx_name_raw (hx_open_name xs) | None \<Rightarrow> False)"
    apply (rule ask_then_observes[OF r])
    using open_tag by (cases "hx_name_raw (hx_open_name xs)"; cases "hx_open xs"; simp add: immediate)
  show ?thesis unfolding type_seven_def hx_c7_def
    apply (rule ask_then_observes[OF close])
    using other by (cases "hx_close xs"; simp add: immediate split: if_splits)
qed

theorem html_start_observes:
  "observes n (html_start_probe i j u put get dec) s (html_start xs)"
proof -
  have size: "length (s i) \<le> n" using cap by (simp add: raw)
  have word: "map dec (s i) = xs" by (simp add: raw comp_def decode)
  have p: "observes n (html_prefix_probe i dec) s (html_prefix_start xs)"
    using html_prefix_probe_agreement[where s=s and i=i and dec=dec, OF size] by (simp only: word)
  show ?thesis unfolding html_start_probe_def html_start_prefix
    apply (rule ask_then_observes[OF p])
    by (cases "html_prefix_start xs"; simp only: option.case immediate; rule ask_then_observes[OF type_seven_observes], rule immediate)
qed

end

end
