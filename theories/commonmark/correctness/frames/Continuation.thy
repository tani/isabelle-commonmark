theory Continuation
  imports Markdown.Continue Closing_Fence HTML.Stop Items
begin

fun continued_decision :: "bc_leaf \<Rightarrow> bc_ln \<Rightarrow> continue_decision" where
  "continued_decision (BLIndent ls) (col,xs) =
     (if 4 \<le> bc_lead col xs \<or> bc_blank xs then Extend (bc_blank xs) else General)"
| "continued_decision (BLHtml ty ls) (col,xs) =
     (if html_end ty xs then (if ty \<le> 5 then ExtendAndClose else General) else Extend (bc_blank xs))"
| "continued_decision (BLFence c n a info ls) (col,xs) =
     (if bc_lead col xs \<le> 3 \<and> bc_fence_close c n (dropWhile horizontal xs)
      then FenceEnd else Extend False)"
| "continued_decision _ l = General"

fun continued_payload :: "bc_leaf \<Rightarrow> bc_ln \<Rightarrow> source" where
  "continued_payload (BLIndent ls) (col,xs) =
    (if 4 \<le> bc_lead col xs \<or> bc_blank xs then snd (bc_skip 4 (col,xs)) else xs)"
| "continued_payload (BLFence c n a info ls) (col,xs) =
    (if bc_lead col xs \<le> 3 \<and> bc_fence_close c n (dropWhile horizontal xs)
     then xs else snd (bc_skip a (col,xs)))"
| "continued_payload _ l = snd l"

fun continue_view :: "bc_leaf \<Rightarrow> continue_leaf option" where
  "continue_view (BLIndent ls) = Some ContinueIndent"
| "continue_view (BLHtml ty ls) = Some (ContinueHtml (scalar_of ty))"
| "continue_view (BLFence c m a info ls) = Some (ContinueFence c (scalar_of a))"
| "continue_view _ = None"

fun continue_valid :: "bc_leaf \<Rightarrow> nat \<Rightarrow> bool" where
  "continue_valid (BLIndent ls) run = True"
| "continue_valid (BLHtml ty ls) run = (ty \<le> 7)"
| "continue_valid (BLFence c m a info ls) run = (a \<le> 3 \<and> run = m)"
| "continue_valid _ run = False"

definition continue_effect :: "bc_cfg \<Rightarrow> nat \<Rightarrow> bc_ln \<Rightarrow> continue_decision \<Rightarrow> source \<Rightarrow> bc_cfg" where
  "continue_effect c k l d payload = (case c of BCfg fs lf rf \<Rightarrow>
    (case d of General \<Rightarrow> bc_general c k l
     | FenceEnd \<Rightarrow> bc_flag False (bc_close_leaf c)
     | Extend blank \<Rightarrow> (case lf of
          BLIndent ls \<Rightarrow> bc_flag blank (BCfg fs (BLIndent (payload # ls)) rf)
        | BLHtml ty ls \<Rightarrow> bc_flag blank (BCfg fs (BLHtml ty (payload # ls)) rf)
        | BLFence ch n a info ls \<Rightarrow> bc_flag blank (BCfg fs (BLFence ch n a info (payload # ls)) rf)
        | _ \<Rightarrow> c)
     | ExtendAndClose \<Rightarrow> (case lf of BLHtml ty ls \<Rightarrow>
          bc_flag False (bc_close_leaf (BCfg fs (BLHtml ty (payload # ls)) rf)) | _ \<Rightarrow> c)))"

lemma continue_effect_bc_line:
  assumes match: "bc_matchl (rev fs) lf (0,line) = (length fs, (col,xs))"
    and literal: "(\<exists>ls. lf = BLIndent ls) \<or> (\<exists>ty ls. lf = BLHtml ty ls) \<or>
                  (\<exists>ch n a info ls. lf = BLFence ch n a info ls)"
  shows "bc_line (BCfg fs lf rf) line =
    continue_effect (BCfg fs lf rf) (length fs) (col,xs)
      (continued_decision lf (col,xs)) (continued_payload lf (col,xs))"
  using literal match by (cases lf)
    (simp_all add: bc_line_def continue_effect_def bc_ind_def bc_rest_def split: if_splits)

context
  fixes i j u v b f :: 'i and s :: "('i,'a) store" and enc :: "scalar \<Rightarrow> 'a"
    and dec :: "'a \<Rightarrow> scalar" and n :: nat and xs :: source and col :: nat
  assumes dis: "distinct [i,j,u,v,b,f]" and empty: "s j = []" "s v = []" "s b = []" "s f = []"
    and inv: "\<And>x. dec (enc x) = x" and src: "s i = map enc xs"
    and room: "indent_weight xs \<le> n" and ur: "length (s u) \<le> n" and pos: "0 < n"
begin

lemma continue_cap: "length (s i) \<le> n"
  using room indent_weight_length[of xs] src by simp

lemma continue_blank:
  "observes n (all_probe i j (\<lambda>x. horizontal (dec x))) s (bc_blank xs)"
  by (rule blank_obs[where i=i and j=j and s=s and enc=enc and dec=dec and xs=xs and n=n])
     (use dis empty continue_cap inv src in auto)

lemma continue_lead:
  "observes n (indent_probe i dec (col mod 4) 4) s (min 4 (bc_lead col xs))"
  using lead_obs[where i=i and s=s and enc=enc and col=col and m=4, OF continue_cap inv src]
  unfolding indent_probe_def by (simp only: mod_mod_trivial)

lemma continue_skip:
  "derives n (skip_indent i enc dec (col mod 4) amount) s []
    (s(i := map enc (snd (bc_skip amount (col,xs)))))"
  by (rule skip_indent_bc_mod_derives[where dec=dec and enc=enc and s=s and i=i and xs=xs and n=n]) (rule inv src room)+

lemma continue_indent_derives:
  assumes call: "derives n (k (continued_decision (BLIndent ls) (col,xs)))
      (s(i := map enc (continued_payload (BLIndent ls) (col,xs)))) out t"
  shows "derives n (continue_line i j u v b f mark enc dec col ContinueIndent k) s out t"
proof -
  have same: "s(i := map enc xs) = s" using src by (auto simp: fun_eq_iff)
  have test: "(min 4 (bc_lead col xs) = 4 \<or> bc_blank xs) =
      (4 \<le> bc_lead col xs \<or> bc_blank xs)" by auto
  show ?thesis unfolding continue_line_def continue_leaf.case
    apply (rule observes_derives[OF continue_blank])
    apply (rule observes_derives[OF continue_lead])
    using call continue_skip[of 4] same
    by (cases "4 \<le> bc_lead col xs \<or> bc_blank xs")
       (auto simp: test intro: derives_seq0)
qed

lemma continue_html_derives:
  assumes ty: "ty \<le> 7"
    and call: "derives n (k (continued_decision (BLHtml ty ls) (col,xs)))
      (s(i := map enc (continued_payload (BLHtml ty ls) (col,xs)))) out t"
  shows "derives n (continue_line i j u v b f mark enc dec col (ContinueHtml (scalar_of ty)) k) s out t"
proof -
  have point: "point (scalar_of ty) = ty" using ty by (simp add: point_scalar_of scalar_valid_def)
  have same: "s(i := map enc xs) = s" using src by (auto simp: fun_eq_iff)
  have html: "observes n (html_end_probe i j f mark dec ty) s (html_end ty xs)"
    apply (rule observesI, rule html_end_probe_agreement[where i=i and j=j and f=f and s=s])
    using dis empty pos continue_cap src inv by (auto simp: o_def)
  show ?thesis unfolding continue_line_def continue_leaf.case point
  proof (rule observes_derives[OF html])
    show "derives n (if html_end ty xs then (if ty \<le> 5 then k ExtendAndClose else k General)
      else all_probe i j (\<lambda>x. horizontal (dec x)) (\<lambda>blank. k (Extend blank))) s out t"
    proof (cases "html_end ty xs")
      case True
      then show ?thesis using call same by (cases "ty \<le> 5") simp_all
    next
      case False
      have run: "derives n (k (Extend (bc_blank xs))) s out t"
        using call same False by simp
      have "derives n (all_probe i j (\<lambda>x. horizontal (dec x)) (\<lambda>blank. k (Extend blank))) s out t"
        by (rule observes_derives[OF continue_blank, where k="\<lambda>blank. k (Extend blank)"]) (rule run)
      then show ?thesis using False by simp
    qed
  qed
qed

lemma continue_fence_observes:
  "observes n (past_run i b (\<lambda>x. horizontal (dec x)) (closing_probe i j u v dec c)) s
    (bc_fence_close c (length (s u)) (dropWhile horizontal xs))"
proof -
  let ?p = "\<lambda>x. horizontal (dec x)"
  let ?r = "dropWhile horizontal xs"
  let ?z = "s(i := dropWhile ?p (s i), b := rev (takeWhile ?p (s i)))"
  have sub: "observes n (closing_probe i j u v dec c) ?z
      (bc_fence_close c (length (s u)) ?r)"
  proof (rule observesI)
    fix k out t
    assume call: "derives n (k (bc_fence_close c (length (s u)) ?r)) ?z out t"
    have input: "?z i = map enc ?r"
      using dis src inv by (simp add: dropWhile_map comp_def)
    have len: "length (?z i) \<le> n"
      apply (subst input, simp only: length_map)
      using length_dropWhile_le[of horizontal xs] continue_cap src by simp
    have uu: "?z u = s u" using dis by auto
    show "derives n (closing_probe i j u v dec c k) ?z out t"
      apply (rule closing_probe_agrees[where enc=enc and xs="?r"])
      using dis empty len ur inv input uu call by auto
  qed
  show ?thesis by (rule past_run_observes[where i=i and j=b and s=s, OF _ empty(3) continue_cap sub])
    (use dis in simp)
qed

lemma continue_fence_derives:
  assumes a: "a \<le> 3" and size: "length (s u) = m"
    and call: "derives n (k (continued_decision (BLFence c m a info ls) (col,xs)))
      (s(i := map enc (continued_payload (BLFence c m a info ls) (col,xs)))) out t"
  shows "derives n (continue_line i j u v b f mark enc dec col (ContinueFence c (scalar_of a)) k) s out t"
proof -
  have point: "point (scalar_of a) = a" using a by (simp add: point_scalar_of scalar_valid_def)
  have same: "s(i := map enc xs) = s" using src by (auto simp: fun_eq_iff)
  have lead: "(min 4 (bc_lead col xs) = 4) = (\<not> bc_lead col xs \<le> 3)" by auto
  have tail: "derives n (if bc_lead col xs \<le> 3 \<and> bc_fence_close c m (dropWhile horizontal xs)
      then k FenceEnd else skip_indent i enc dec (col mod 4) a ;; k (Extend False)) s out t"
    using call same continue_skip[of a]
    by (cases "bc_lead col xs \<le> 3 \<and> bc_fence_close c m (dropWhile horizontal xs)")
       (auto intro: derives_seq0)
  show ?thesis unfolding continue_line_def continue_leaf.case point
    apply (rule observes_derives[OF continue_lead])
    apply (simp only: lead)
    apply (cases "bc_lead col xs \<le> 3")
     apply (simp only: not_True_eq_False if_False)
     apply (rule observes_derives[OF continue_fence_observes, where k="\<lambda>close. if close then k FenceEnd else skip_indent i enc dec (col mod 4) a ;; k (Extend False)"])
     using tail size apply simp
    using tail by simp
qed

theorem continue_line_agreement:
  assumes view: "continue_view lf = Some tag" and valid: "continue_valid lf (length (s u))"
    and call: "derives n (k (continued_decision lf (col,xs)))
      (s(i := map enc (continued_payload lf (col,xs)))) out t"
  shows "derives n (continue_line i j u v b f mark enc dec col tag k) s out t"
  using view valid call
  by (cases lf) (auto intro: continue_indent_derives continue_html_derives continue_fence_derives)

corollary continue_line_preserves_opening:
  assumes "continue_view lf = Some tag" "continue_valid lf (length (s u))"
  shows "derives n (continue_line i j u v b f mark enc dec col tag (\<lambda>_. Silent)) s []
      (s(i := map enc (continued_payload lf (col,xs)))) \<and>
    (s(i := map enc (continued_payload lf (col,xs)))) u = s u"
proof
  show "derives n (continue_line i j u v b f mark enc dec col tag (\<lambda>_. Silent)) s []
      (s(i := map enc (continued_payload lf (col,xs))))"
    by (rule continue_line_agreement[OF assms]) (rule derives.skip)
  show "(s(i := map enc (continued_payload lf (col,xs)))) u = s u"
    using dis by auto
qed

theorem continue_line_bc_line:
  assumes match: "bc_matchl (rev fs) lf (0,line) = (length fs,(col,xs))"
    and view: "continue_view lf = Some tag" and valid: "continue_valid lf (length (s u))"
    and call: "derives n (k (continued_decision lf (col,xs)))
      (s(i := map enc (continued_payload lf (col,xs)))) out t"
  shows "derives n (continue_line i j u v b f mark enc dec col tag k) s out t \<and>
    bc_line (BCfg fs lf rf) line =
      continue_effect (BCfg fs lf rf) (length fs) (col,xs)
        (continued_decision lf (col,xs)) (continued_payload lf (col,xs))"
proof -
  have literal: "(\<exists>ls. lf = BLIndent ls) \<or> (\<exists>ty ls. lf = BLHtml ty ls) \<or>
      (\<exists>ch n a info ls. lf = BLFence ch n a info ls)"
    using view by (cases lf) auto
  have run: "derives n (continue_line i j u v b f mark enc dec col tag k) s out t"
    by (rule continue_line_agreement[where lf=lf]) (rule view valid call)+
  show ?thesis using run continue_effect_bc_line[OF match literal] by simp
qed

end

end
