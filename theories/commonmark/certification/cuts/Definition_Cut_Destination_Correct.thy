theory Definition_Cut_Destination_Correct
  imports CommonMark_Grammar.Definition_Cut_Destination Destination_Correct
begin

definition cut_mid :: "source \<Rightarrow> source \<Rightarrow> source \<Rightarrow> source \<Rightarrow> bool \<Rightarrow> cut_store" where
  "cut_mid xs ys a c f = (cut_at xs ys f)(CutA := a, CutC := c)"

lemma dd_to_cut_inj: "inj dd_to_cut"
  by (rule injI) (case_tac x; case_tac y; simp)

lemma cut_dd_run:
  assumes "derives n (dd_dest True) (dd_init xs) [] (dd_store r a fl [])"
  shows "derives n (relocate dd_to_cut id id (dd_dest True)) (cut_at xs ys False) []
    ((cut_at r ys False)(CutA := a, CutFlag := fl))"
proof (rule relocate_shared[where f=dd_to_cut and enc=id and dec=id, OF dd_to_cut_inj _ assms])
  show "\<And>x. id (id x) = x" by simp
  show "\<And>i. cut_at xs ys False (dd_to_cut i) = map id (dd_init xs i)"
    by (case_tac i; simp add: dd_init_def)
  show "\<And>i. ((cut_at r ys False)(CutA := a, CutFlag := fl)) (dd_to_cut i) = map id (dd_store r a fl [] i)"
    by (case_tac i; simp)
  fix j assume h: "\<And>i. j \<noteq> dd_to_cut i"
  show "((cut_at r ys False)(CutA := a, CutFlag := fl)) j = cut_at xs ys False j"
    using h[of DdSrc] h[of DdOut] h[of DdFlag] by (cases j; simp add: cut_at_def)
qed


lemma cut_mid_rows [simp]:
  "cut_mid r ys a c f CutA = a" "cut_mid r ys a c f CutC = c"
  "cut_mid r ys a c f CutSaved = ys"
  by (simp_all add: cut_mid_def)

lemma cut_mid_empty [simp]: "cut_mid r ys [] [] f = cut_at r ys f"
  by (rule ext) (case_tac x; simp add: cut_mid_def cut_at_def)

lemma cut_drain_ac:
  assumes "length a + length c \<le> n"
  shows "derives n (drain CutA CutC) (cut_mid r ys a c f) [] (cut_mid r ys [] (rev a @ c) f)"
proof -
  have run: "derives n (drain CutA CutC) (cut_mid r ys a c f) []
      ((cut_mid r ys a c f)(CutA := [], CutC := rev a @ c))"
    using drain_derives[of CutA CutC "cut_mid r ys a c f" n] assms by simp
  have eq: "(cut_mid r ys a c f)(CutA := [], CutC := rev a @ c) = cut_mid r ys [] (rev a @ c) f"
    by (rule ext) (case_tac x; simp add: cut_mid_def cut_at_def)
  show ?thesis using run eq by simp
qed

lemma cut_drain_cs:
  assumes "length c + length ys \<le> n"
  shows "derives n (drain CutC CutSaved) (cut_mid r ys a c f) [] (cut_mid r (rev c @ ys) a [] f)"
proof -
  have run: "derives n (drain CutC CutSaved) (cut_mid r ys a c f) []
      ((cut_mid r ys a c f)(CutC := [], CutSaved := rev c @ ys))"
    using drain_derives[of CutC CutSaved "cut_mid r ys a c f" n] assms by simp
  have eq: "(cut_mid r ys a c f)(CutC := [], CutSaved := rev c @ ys) = cut_mid r (rev c @ ys) a [] f"
    by (rule ext) (case_tac x; simp add: cut_mid_def cut_at_def)
  show ?thesis using run eq by simp
qed

lemma cut_put_c:
  assumes "length c < n"
  shows "derives n (Store CutC x) (cut_mid r ys a c f) [] (cut_mid r ys a (x # c) f)"
  using scalar_put[of "cut_mid r ys a c f" CutC n x] assms
  by (simp add: cut_mid_def)

lemma cut_put_saved:
  assumes "length ys < n"
  shows "derives n (Store CutSaved x) (cut_mid r ys a c f) [] (cut_mid r (x # ys) a c f)"
proof -
  have eq: "(cut_mid r ys a c f)(CutSaved := x # ys) = cut_mid r (x # ys) a c f"
    by (rule ext) (case_tac xa; simp add: cut_mid_def cut_at_def)
  show ?thesis using scalar_put[of "cut_mid r ys a c f" CutSaved n x] assms eq by simp
qed

lemma cut_dest_finish_derives:
  assumes cap: "length d + length ys + (if angled then 2 else 0) \<le> n"
  shows "derives n (cut_dest_finish angled) (cut_mid r ys (rev d) [] True) []
    (cut_at r (rev (if angled then [scalar_of 60] @ d @ [scalar_of 62] else d) @ ys) True)"
proof (cases angled)
  case False
  have a: "derives n (drain CutA CutC) (cut_mid r ys (rev d) [] True) [] (cut_mid r ys [] d True)"
    using cut_drain_ac[of "rev d" "[]" n r ys True] cap False by simp
  have b: "derives n (drain CutC CutSaved) (cut_mid r ys [] d True) [] (cut_mid r (rev d @ ys) [] [] True)"
    using cut_drain_cs[of d ys n r "[]" True] cap False by simp
  show ?thesis using derives_seq0[OF derives.skip derives_seq0[OF a derives_seq0[OF b derives.skip]]] False
    by (simp add: cut_dest_finish_def)
next
  case True
  have p: "derives n (Store CutSaved (scalar_of 60)) (cut_mid r ys (rev d) [] True) []
      (cut_mid r (scalar_of 60 # ys) (rev d) [] True)"
    by (rule cut_put_saved) (use cap True in simp)
  have a: "derives n (drain CutA CutC) (cut_mid r (scalar_of 60 # ys) (rev d) [] True) []
      (cut_mid r (scalar_of 60 # ys) [] d True)"
    using cut_drain_ac[of "rev d" "[]" n r "scalar_of 60 # ys" True] cap True by simp
  have b: "derives n (drain CutC CutSaved) (cut_mid r (scalar_of 60 # ys) [] d True) []
      (cut_mid r (rev d @ scalar_of 60 # ys) [] [] True)"
    using cut_drain_cs[of d "scalar_of 60 # ys" n r "[]" True] cap True by simp
  have q: "derives n (Store CutSaved (scalar_of 62)) (cut_mid r (rev d @ scalar_of 60 # ys) [] [] True) []
      (cut_mid r (scalar_of 62 # rev d @ scalar_of 60 # ys) [] [] True)"
    by (rule cut_put_saved) (use cap True in simp)
  show ?thesis using derives_seq0[OF p derives_seq0[OF a derives_seq0[OF b q]]] True
    by (simp add: cut_dest_finish_def)
qed

lemma cut_dest_branch_failure:
  assumes "0 < n" "length xs + length ys \<le> n" "dd_spec True xs = None"
  shows "derives n (cut_dest_branch angled) (cut_at xs ys False) [] (cut_at xs ys False)"
proof -
  have len: "length xs \<le> n" using assms(2) by simp
  have fail: "derives n (dd_dest True) (dd_init xs) [] (dd_store xs [] [] [])"
    using dd_dest_failure[OF assms(1) len assms(3)] by (simp add: dd_init_def)
  have eq: "(cut_at xs ys False)(CutA := [], CutFlag := []) = cut_at xs ys False"
    by (rule ext) (case_tac x; simp add: cut_at_def)
  have scan: "derives n (relocate dd_to_cut id id (dd_dest True)) (cut_at xs ys False) [] (cut_at xs ys False)"
    using cut_dd_run[OF fail, of ys] eq by simp
  show ?thesis unfolding cut_dest_branch_def
    by (rule derives_seq0[OF scan], rule derives.inspect) (simp add: peek_def derives.skip)
qed

lemma cut_dest_branch_success:
  assumes pos: "0 < n" and cap: "length xs + length ys \<le> n"
    and spec: "dd_spec True xs = Some (d, r)"
  defines "u \<equiv> if dd_angled xs then [scalar_of 60] @ d @ [scalar_of 62] else d"
  shows "xs = u @ r \<and> derives n (cut_dest_branch (dd_angled xs)) (cut_at xs ys False) []
      (cut_at r (rev u @ ys) True)"
proof -
  have split: "xs = u @ r" using dd_spec_split[OF spec] by (simp add: u_def)
  have len: "length xs \<le> n" using cap by simp
  have le: "length u + length r + length ys \<le> n" using cap split by simp
  have lu: "length u = length d + (if dd_angled xs then 2 else 0)"
    by (cases "dd_angled xs") (simp_all add: u_def)
  have bound: "length d + length ys + (if dd_angled xs then 2 else 0) \<le> n"
    using le lu by linarith
  have eq: "((cut_at r ys False)(CutA := rev d, CutFlag := [scalar_of 1])) = cut_mid r ys (rev d) [] True"
    by (rule ext) (case_tac x; simp add: cut_mid_def cut_at_def)
  have scan: "derives n (relocate dd_to_cut id id (dd_dest True)) (cut_at xs ys False) [] (cut_mid r ys (rev d) [] True)"
    using cut_dd_run[OF dd_dest_success[OF pos len spec], of ys] eq by simp
  have finish: "derives n (cut_dest_finish (dd_angled xs)) (cut_mid r ys (rev d) [] True) []
      (cut_at r (rev u @ ys) True)"
    using cut_dest_finish_derives[OF bound, of r] by (simp add: u_def)
  have tail: "derives n (Predict (\<lambda>h. if h CutFlag = None then Silent else cut_dest_finish (dd_angled xs)))
      (cut_mid r ys (rev d) [] True) [] (cut_at r (rev u @ ys) True)"
    by (rule derives.inspect) (use finish in \<open>simp add: peek_def cut_mid_def\<close>)
  show ?thesis
    by (rule conjI[OF split]) (use derives_seq0[OF scan tail] in \<open>simp only: cut_dest_branch_def\<close>)
qed

lemma cut_dest_lift:
  assumes "derives n (cut_dest_branch (dd_angled xs)) (cut_at xs ys False) [] t"
  shows "derives n cut_dest (cut_at xs ys False) [] t"
  unfolding cut_dest_def
  by (rule derives.inspect) (use assms in \<open>cases xs; simp add: peek_def dd_angled_def\<close>)

theorem cut_dest_derives:
  assumes pos: "0 < n" and cap: "length xs + length ys \<le> n"
  shows "cuts n cut_dest xs ys (map_option snd (rd_def_dest xs))"
proof (cases "dd_spec True xs")
  case None
  have run: "derives n cut_dest (cut_at xs ys False) [] (cut_at xs ys False)"
    by (rule cut_dest_lift, rule cut_dest_branch_failure[OF pos cap None])
  have "cuts n cut_dest xs ys None"
    by (rule cuts_none[where u="[]" and r=xs]) (use run in simp_all)
  then show ?thesis using None by (simp add: dd_spec_def)
next
  case (Some v)
  obtain d r where v: "v = (d, r)" by (cases v)
  have spec: "dd_spec True xs = Some (d,r)" using Some v by simp
  let ?u = "if dd_angled xs then [scalar_of 60] @ d @ [scalar_of 62] else d"
  have branch: "xs = ?u @ r \<and> derives n (cut_dest_branch (dd_angled xs)) (cut_at xs ys False) []
      (cut_at r (rev ?u @ ys) True)"
    by (rule cut_dest_branch_success[OF pos cap spec])
  have "cuts n cut_dest xs ys (Some r)"
    by (rule cuts_some[OF conjunct1[OF branch]], rule cut_dest_lift[OF conjunct2[OF branch]])
  then show ?thesis using spec by (simp add: dd_spec_def)
qed
end
