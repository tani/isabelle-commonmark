theory Leaf_Classification_Correct
  imports CommonMark_Grammar.Leaf_Classification CommonMark_HTML.HTML_Start_Correct List_Item_Opening_Correct Fence_Correct Block_Quote_Marker_Correct
begin

section \<open>The first admissible leaf\<close>

fun leaf_view :: "bc_term \<Rightarrow> leaf_tag" where
  "leaf_view BTNone = EmptyLine"
| "leaf_view BTText = PlainLine"
| "leaf_view (BTAtx m _) = AtxLine (scalar_of m)"
| "leaf_view (BTFence c _ a _) = FenceLine c (scalar_of a)"
| "leaf_view (BTHtml t) = HtmlLine (scalar_of t)"
| "leaf_view BTThematic = ThematicLine"
| "leaf_view BTIndent = IndentLine"

definition after_fence :: "bool \<Rightarrow> source \<Rightarrow> leaf_tag option" where
  "after_fence ip xs = (case html_start xs of Some t \<Rightarrow>
      if ip \<and> t = 7 then None else Some (HtmlLine (scalar_of t))
    | None \<Rightarrow> if bc_thematic xs then Some ThematicLine else None)"

definition shallow_start :: "bool \<Rightarrow> nat \<Rightarrow> source \<Rightarrow> leaf_tag option" where
  "shallow_start ip a xs = (case bc_atx xs of Some (m,_) \<Rightarrow> Some (AtxLine (scalar_of m))
    | None \<Rightarrow> (case bc_fence_open xs of Some (c,_) \<Rightarrow> Some (FenceLine c (scalar_of a))
        | None \<Rightarrow> after_fence ip xs))"

definition final_leaf :: "bool \<Rightarrow> bc_ln \<Rightarrow> bc_term" where
  "final_leaf ip l = (case bc_term ip l of Some t \<Rightarrow> t
      | None \<Rightarrow> if bc_blank (snd l) then BTNone else BTText)"

lemma shallow_view:
  assumes "bc_lead col xs \<le> 3"
  shows "leaf_view (final_leaf ip (col,xs)) =
      (case shallow_start ip (bc_lead col xs) (dropWhile horizontal xs) of
         Some tag \<Rightarrow> tag | None \<Rightarrow> if bc_blank xs then EmptyLine else PlainLine)"
  using assms by (simp add: final_leaf_def bc_term_def bc_ind_def bc_rest_def Let_def shallow_start_def
      after_fence_def split: if_splits option.splits prod.splits)

lemma deep_view:
  assumes "\<not> bc_lead col xs \<le> 3"
  shows "leaf_view (final_leaf ip (col,xs)) =
    (if bc_blank xs then EmptyLine else if ip then PlainLine else IndentLine)"
  using assms by (simp add: final_leaf_def bc_term_def bc_ind_def split: if_splits)

context html_input
begin

lemma leaf_tail_observes: "observes n (leaf_tail i j u put get dec ip) s (after_fence ip xs)"
proof -
  have ij: "i \<noteq> j" and size: "length (s i) \<le> n" using dis raw cap by auto
  have th: "observes n (thematic_probe i j dec) s (bc_thematic xs)"
    by (rule observesI, rule thematic_probe_agrees[OF ij reg(2) raw size decode], assumption)
  show ?thesis unfolding leaf_tail_def after_fence_def
    apply (rule ask_then_observes[OF html_start_observes])
    by (cases "html_start xs"; simp only: option.case immediate; rule ask_then_observes[OF th], rule immediate)
qed

lemma leaf_start_observes:
  "observes n (leaf_start i j u put get dec ip a) s (shallow_start ip a xs)"
proof -
  have ij: "i \<noteq> j" and size: "length (s i) \<le> n" using dis raw cap by auto
  have atx: "observes n (atx_probe i dec) s (map_option fst (bc_atx xs))"
    by (rule observesI, rule atx_probe_agreement[where s=s and enc=enc and dec=dec and i=i,
        OF raw decode size], assumption)
  have fence: "observes n (fence_probe i j dec) s (map_option fst (bc_fence_open xs))"
    by (rule observesI, rule fence_probe_agreement[where s=s and enc=enc and dec=dec and i=i,
        OF raw decode ij reg(2) size], assumption)
  note r = select_first_observes[OF atx select_first_observes[OF fence leaf_tail_observes[of ip],
      where h="\<lambda>c. FenceLine c (scalar_of a)"], where h="AtxLine \<circ> scalar_of"]
  show ?thesis using r unfolding leaf_start_def shallow_start_def
    by (cases "bc_atx xs"; cases "bc_fence_open xs"; auto split: prod.splits)
qed

end

theorem leaf_observes:
  assumes dis: "distinct [i,j,u,b]" and inv: "\<And>q. get (put q) = q" and pos: "0 < n"
    and reg: "s u = []" "s j = []" "s b = []" and cap: "length (s i) \<le> n"
    and raw: "s i = map enc xs" and decode: "\<And>c. dec (enc c) = c"
  shows "observes n (leaf_probe i j u b put get dec col ip) s (leaf_view (final_leaf ip (col,xs)))"
proof -
  have ib: "i \<noteq> b" and ij: "i \<noteq> j" using dis by auto
  let ?r = "dropWhile horizontal xs"
  let ?p = "\<lambda>x. horizontal (dec x)"
  let ?v = "s(i := dropWhile ?p (s i), b := rev (takeWhile ?p (s i)))"
  have sub: "html_input i j u put get enc dec n ?r ?v"
    apply unfold_locales
           using dis apply simp
          apply (rule inv)
         apply (rule pos)
        using dis reg apply auto[1]
       using dis reg apply auto[1]
      using cap raw length_dropWhile_le[of horizontal xs] apply simp
     using ib raw apply (simp add: dropWhile_map comp_def decode)
    by (rule decode)
  have shallow: "observes n (past_run i b ?p (leaf_start i j u put get dec ip a)) s (shallow_start ip a ?r)" for a
    by (rule past_run_observes[OF ib reg(3) cap html_input.leaf_start_observes[OF sub]])
  note blank = blank_obs[OF ij reg(2) cap decode raw]
  note lead = lead_obs[where i=i and s=s, OF cap decode raw, of col 4]
  show ?thesis unfolding leaf_probe_def
    apply (rule ask_then_observes[OF blank], rule ask_then_observes[OF lead])
    apply (cases "bc_lead col xs \<le> 3")
     subgoal premises h
     proof -
       have val: "min 4 (bc_lead col xs) = bc_lead col xs" "bc_lead col xs \<noteq> 4" using h by auto
       show ?thesis by (simp only: val if_False shallow_view[OF h], rule ask_then_observes[OF shallow], rule immediate)
     qed
    subgoal premises h
    proof -
      have val: "min 4 (bc_lead col xs) = 4" using h by auto
      show ?thesis by (simp only: val if_True HOL.refl deep_view[OF h] immediate)
    qed
    done
qed

end
