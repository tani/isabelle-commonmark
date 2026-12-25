theory Delimiter_Reduction
  imports RTG.RTG_Syntax Delimiter_Stack
begin

section \<open>Local delimiter reduction\<close>

rtg_fragment e_hit_finish :: "bool \<Rightarrow> e_phrase" where
  "e_hit_finish strong" ::=
    inspect "v"
      ((case_top "v EStack"
          on "Some Bottom" (pop "EStack")
          on "_" (empty))
       push "EStack" "e_tag strong True"
       \<open>route EBack EStack settle\<close>
       push "EStack" "e_tag strong False"
       inspect "w"
         (case_top "w EPending"
            on "None" (pop "EReg")
            on "Some _" (empty)))
rtg_end

rtg_fragment e_hit :: e_phrase where
  "e_hit" ::=
    bind_top "window EStack 2" "os"
      (bind_top "window EPending 2" "ps"
         (let_top "strong"
            "case os of _ # OpenUnit _ _ _ # _ \<Rightarrow>
               (case ps of _ # RunUnit # _ \<Rightarrow> True | _ \<Rightarrow> False) | _ \<Rightarrow> False"
            (let_top "u" "if strong then 2 else 1"
               (\<open>discard EStack u\<close>
                \<open>discard EPending u\<close>
                \<open>e_hit_finish strong\<close>))))
rtg_end

lemma settle_short: "length (settle c) \<le> 1"
  by (cases c) simp_all

lemma settled_length: "length (settled xs) \<le> length xs"
proof (induction xs)
  case Nil then show ?case by simp
next
  case (Cons a xs)
  have "length (settle a) \<le> 1" by (rule settle_short)
  with Cons.IH show ?case by simp
qed

lemma settle_reverse [simp]: "rev (settle c) = settle c"
  by (cases c) simp_all

lemma settled_reverse: "rev (settled (rev xs)) = settled xs"
  by (induction xs) (simp_all add: rev_concat)

fun e_unbottom :: "piece_cell list \<Rightarrow> piece_cell list" where
  "e_unbottom (Bottom # xs) = xs"
| "e_unbottom xs = xs"

lemma e_unbottom_length: "length (e_unbottom xs) \<le> length xs"
  by (induction xs rule: e_unbottom.induct) simp_all

lemma e_finish_derives:
  assumes cap: "length q + length skipped + 2 \<le> n"
  shows "derives n (e_hit_finish strong) (e_at xs q p [reg] (rev skipped)) []
    (e_at xs (e_tag strong False # settled skipped @ e_tag strong True # e_unbottom q)
      p (if p = [] then [] else [reg]) [])"
proof -
  let ?q = "e_unbottom q"
  let ?s0 = "e_at xs q p [reg] (rev skipped)"
  let ?s1 = "e_at xs ?q p [reg] (rev skipped)"
  let ?s2 = "e_at xs (e_tag strong True # ?q) p [reg] (rev skipped)"
  let ?s3 = "e_at xs (settled skipped @ e_tag strong True # ?q) p [reg] []"
  let ?s4 = "e_at xs (e_tag strong False # settled skipped @ e_tag strong True # ?q) p [reg] []"
  have pop: "derives n (case peek ?s0 EStack of Some Bottom \<Rightarrow> Discard EStack | _ \<Rightarrow> Silent) ?s0 [] ?s1"
    using scalar_toss[where s="e_at xs (Bottom # tl q) p [reg] (rev skipped)" and i=EStack and a=Bottom and xs="tl q" and n=n]
    by (induction q rule: e_unbottom.induct) (auto simp: peek_def intro: derives.skip)
  have room: "length ?q + length skipped + 2 \<le> n"
    using cap e_unbottom_length[of q] by arith
  have put1: "derives n (Store EStack (e_tag strong True)) ?s1 [] ?s2"
    using scalar_put[where s="?s1" and i=EStack and a="e_tag strong True" and n=n] room by simp
  have route: "derives n (route EBack EStack settle) ?s2 [] ?s3"
    using route_derives[where src=EBack and dst=EStack and f=settle and s="?s2" and n=n]
      room settled_length[of "rev skipped"]
    by (simp add: settled_reverse)
  have put2: "derives n (Store EStack (e_tag strong False)) ?s3 [] ?s4"
    using scalar_put[where s="?s3" and i=EStack and a="e_tag strong False" and n=n]
      room settled_length[of skipped] by simp
  have reg: "derives n (case peek ?s4 EPending of None \<Rightarrow> Discard EReg | Some _ \<Rightarrow> Silent) ?s4 []
      (e_at xs (e_tag strong False # settled skipped @ e_tag strong True # ?q)
        p (if p = [] then [] else [reg]) [])"
    using scalar_toss[where s="e_at xs (e_tag strong False # settled skipped @ e_tag strong True # ?q) [] [reg] []" and i=EReg and a=reg and xs="[]" and n=n]
    by (cases p) (auto simp: peek_def intro: derives.skip)
  have reg_inspect: "derives n (Predict (\<lambda>w. case w EPending of None \<Rightarrow> Discard EReg | Some _ \<Rightarrow> Silent)) ?s4 []
      (e_at xs (e_tag strong False # settled skipped @ e_tag strong True # ?q)
        p (if p = [] then [] else [reg]) [])"
    by (rule derives.inspect) (rule reg)
  show ?thesis unfolding e_hit_finish_def
    by (rule derives.inspect) (rule derives_seq0[OF pop derives_seq0[OF put1 derives_seq0[OF route derives_seq0[OF put2 reg_inspect]]]])
qed

lemma e_unbottom_open [simp]:
  "e_unbottom (replicate j (OpenUnit d a cc) @ Bottom # s) =
    (if j = 0 then s else replicate j (OpenUnit d a cc) @ Bottom # s)"
  by (cases j) simp_all

lemma e_hit_window:
  assumes "0 < k" "0 < m"
  shows "(case take 2 (replicate k (OpenUnit d a cc) @ Bottom # s) of
      _ # OpenUnit _ _ _ # _ \<Rightarrow> (case take 2 (replicate m RunUnit) of
         _ # RunUnit # _ \<Rightarrow> True | _ \<Rightarrow> False) | _ \<Rightarrow> False) = (2 \<le> k \<and> 2 \<le> m)"
proof -
  obtain k0 where K: "k = Suc k0" using assms(1) by (cases k) auto
  obtain m0 where M: "m = Suc m0" using assms(2) by (cases m) auto
  show ?thesis by (cases k0; cases m0) (simp_all add: K M)
qed

lemma e_hit_derives:
  assumes k: "0 < k" and m: "0 < m"
    and cap: "length xs + (length skipped + (k + 1 + length s)) + (m + 1) \<le> n"
    and strong_def: "strong = (2 \<le> k \<and> 2 \<le> m)" and u_def: "u = (if strong then 2 else 1)"
    and w_def: "w = e_tag strong False # settled skipped @ e_tag strong True #
      (if u < k then replicate (k-u) (OpenUnit d a cc) @ Bottom # s else s)"
  shows "derives n e_hit
    (e_at xs (replicate k (OpenUnit d a cc) @ Bottom # s)
      (replicate m RunUnit) [RunHead (Desc d r co True)] (rev skipped)) []
    (if u < m then e_pending xs w d r (m-u) co else e_idle xs w)"
proof -
  let ?o = "OpenUnit d a cc"
  let ?reg = "RunHead (Desc d r co True)"
  let ?q = "replicate (k-u) ?o @ Bottom # s"
  let ?p = "replicate (m-u) RunUnit"
  let ?s0 = "e_at xs (replicate k ?o @ Bottom # s) (replicate m RunUnit) [?reg] (rev skipped)"
  let ?s1 = "e_at xs ?q (replicate m RunUnit) [?reg] (rev skipped)"
  let ?s2 = "e_at xs ?q ?p [?reg] (rev skipped)"
  have uk: "u \<le> k" and um: "u \<le> m" and up: "0 < u"
    using k m by (auto simp: u_def strong_def)
  have c: "length ?q + length skipped + 2 \<le> n"
    using cap uk up by simp
  have d1: "derives n (discard EStack u) ?s0 [] ?s1"
    using discard_take[where s="?s0" and i=EStack and k=u and n=n] uk
    by simp
  have d2: "derives n (discard EPending u) ?s1 [] ?s2"
    using discard_take[where s="?s1" and i=EPending and k=u and n=n] um
    by simp
  have result: "e_at xs (e_tag strong False # settled skipped @ e_tag strong True # e_unbottom ?q)
      ?p (if ?p = [] then [] else [?reg]) [] =
    (if u < m then e_pending xs w d r (m-u) co else e_idle xs w)"
    using uk um by (auto simp: w_def)
  have finish: "derives n (e_hit_finish strong) ?s2 []
    (if u < m then e_pending xs w d r (m-u) co else e_idle xs w)"
    using e_finish_derives[OF c, where xs=xs and p="?p" and reg="?reg" and strong=strong] result by simp
  have core: "derives n (discard EStack u ;; discard EPending u ;; e_hit_finish strong) ?s0 []
    (if u < m then e_pending xs w d r (m-u) co else e_idle xs w)"
    by (rule derives_seq0[OF d1 derives_seq0[OF d2 finish]])
  have os: "length (?s0 EStack) \<le> n" using cap by simp
  have ps: "length (?s0 EPending) \<le> n" using cap by simp
  show ?thesis unfolding e_hit_def
    apply (rule window_derives)
     apply (rule os)
    apply (rule window_derives)
     apply (rule ps)
    using core
    by (simp only: e_rows e_hit_window[OF k m] Let_def strong_def[symmetric] u_def[symmetric])
qed

lemma e_hit_budget:
  assumes "0 < k" "0 < m"
    and "strong = (2 \<le> k \<and> 2 \<le> m)" "u = (if strong then 2 else 1)"
    and "w = e_tag strong False # settled skipped @ e_tag strong True #
      (if u < k then replicate (k-u) (OpenUnit d a cc) @ Bottom # s else s)"
  shows "length xs + length w + (if u < m then m-u+1 else 0) \<le>
    length xs + (length skipped + (k+1+length s)) + (m+1)"
  using assms settled_length[of skipped]
  by (auto simp: algebra_simps)

end
