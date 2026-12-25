theory Block_Quote_Marker_Correct
  imports CommonMark_Grammar.Block_Quote_Marker Indentation_Correct
begin

section \<open>Quote marker postcondition\<close>

lemma quote_info_bc:
  "quote_info col xs =
    (case bc_quote (col, xs) of
       None \<Rightarrow> None
     | Some _ \<Rightarrow> Some (bc_ind (col, xs),
         (case dropWhile horizontal xs of [] \<Rightarrow> False | _ # r \<Rightarrow> r \<noteq> [] \<and> horizontal (hd r))))"
proof -
  have cl: "capped_lead (col mod 4) 4 xs = min 4 (bc_lead col xs)"
    using capped_lead_mod[of col 4 xs] capped_lead_agreement[of col 4 xs] by simp
  have le: "min 4 (bc_lead col xs) \<le> 3 \<longleftrightarrow> bc_lead col xs \<le> 3" by (simp add: min_def)
  have eq: "bc_lead col xs \<le> 3 \<Longrightarrow> min 4 (bc_lead col xs) = bc_lead col xs" by (simp add: min_def)
  show ?thesis
  proof (cases "dropWhile horizontal xs")
    case Nil
    then show ?thesis by (simp add: quote_info_def bc_quote_def bc_rest_def cl Nil)
  next
    case (Cons c r)
    show ?thesis
      by (cases "bc_lead col xs \<le> 3"; cases "point c = 62"; cases "r \<noteq> [] \<and> horizontal (hd r)")
         (simp_all add: quote_info_def bc_quote_def bc_ind_def bc_rest_def cl le eq Let_def Cons)
  qed
qed

lemma quote_info_none_iff:
  "quote_info col xs = None \<longleftrightarrow> bc_quote (col, xs) = None"
  using quote_info_bc[of col xs] by (cases "bc_quote (col, xs)") auto

lemma quote_info_some_iff:
  "(\<exists>info. quote_info col xs = Some info) \<longleftrightarrow> (\<exists>l'. bc_quote (col, xs) = Some l')"
  using quote_info_bc[of col xs] by (cases "bc_quote (col, xs)") auto

lemma bc_skip_one_plain:
  assumes "\<not> (r \<noteq> [] \<and> horizontal (hd r))"
  shows "snd (bc_skip 1 (c, r)) = r"
proof (cases r)
  case Nil then show ?thesis by simp
next
  case (Cons x ys)
  then show ?thesis using assms by (simp add: horizontal_def)
qed

lemma bc_quote_shape:
  assumes "bc_quote (col, xs) = Some l'"
  obtains c r where "dropWhile horizontal xs = c # r" "point c = 62"
    "bc_ind (col, xs) \<le> 3" "snd l' = snd (bc_skip 1 (col + bc_ind (col, xs) + 1, r))"
proof -
  from assms obtain c r where r: "dropWhile horizontal xs = c # r" and c: "point c = 62"
    and i3: "bc_ind (col, xs) \<le> 3"
    unfolding bc_quote_def bc_rest_def by (auto split: if_splits list.splits)
  have l': "snd l' = snd (bc_skip 1 (col + bc_ind (col, xs) + 1, r))"
  proof (cases "r \<noteq> [] \<and> horizontal (hd r)")
    case True
    then show ?thesis using assms unfolding bc_quote_def bc_rest_def
      by (simp add: r c i3 Let_def)
  next
    case False
    then have "l' = (col + bc_ind (col, xs) + 1, r)"
      using assms unfolding bc_quote_def bc_rest_def by (simp add: r c i3 Let_def False)
    then show ?thesis using bc_skip_one_plain[OF False] by simp
  qed
  show thesis by (rule that[OF r c i3 l'])
qed

lemma indent_weight_dropWhile_tail:
  assumes "dropWhile p xs = c # r"
  shows "indent_weight r \<le> indent_weight xs"
proof -
  have eq: "xs = takeWhile p xs @ c # r" using assms by (metis takeWhile_dropWhile_id)
  have "indent_weight xs = indent_weight (takeWhile p xs) + indent_weight (c # r)"
    by (subst eq) (simp add: indent_weight_def)
  then show ?thesis by simp
qed

lemma enter_quote_bc_derives:
  assumes dec: "\<And>x. dec (enc x) = x" and input: "s i = map enc xs"
    and budget: "indent_weight xs \<le> n" and quote: "bc_quote (col, xs) = Some l'"
  shows "derives n (enter_quote i enc dec col (bc_ind (col, xs))) s [] (s(i := map enc (snd l')))"
proof -
  obtain c r where r: "dropWhile horizontal xs = c # r" and shape: "snd l' = snd (bc_skip 1 (col + bc_ind (col, xs) + 1, r))"
    by (rule bc_quote_shape[OF quote])
  have a: "derives n (toss_while i (\<lambda>a. horizontal (dec a)) ;; Discard i) s [] (s(i := map enc r))"
    by (rule enter_quote_prefix[where s=s and i=i and n=n and dec=dec and enc=enc and xs=xs and c=c and r=r, OF dec input r])
  have w: "indent_weight r \<le> n" using indent_weight_dropWhile_tail[OF r] budget by simp
  have b: "derives n (skip_indent i enc dec ((col + bc_ind (col, xs) + 1) mod 4) 1) (s(i := map enc r)) []
      (s(i := map enc (snd (bc_skip 1 (col + bc_ind (col, xs) + 1, r)))))"
    using skip_indent_bc_mod_derives[where dec=dec and enc=enc and s="s(i := map enc r)" and i=i and xs=r
        and n=n and col="col + bc_ind (col, xs) + 1" and amount=1] dec w by simp
  show ?thesis unfolding enter_quote_def shape
    by (rule derives_seq0[OF a b])
qed

lemma quote_probe_bc_observes:
  assumes "length (s i) \<le> n" "\<And>x. dec (enc x) = x" "s i = map enc xs"
  shows "observes n (quote_probe i dec col) s
    (case bc_quote (col, xs) of
       None \<Rightarrow> None
     | Some _ \<Rightarrow> Some (bc_ind (col, xs),
         (case dropWhile horizontal xs of [] \<Rightarrow> False | _ # r \<Rightarrow> r \<noteq> [] \<and> horizontal (hd r))))"
  using quote_probe_observes[where s=s and i=i and n=n and dec=dec and enc=enc and xs=xs and col=col,
    OF assms] by (simp only: quote_info_bc)

lemma quote_probe_bc_rejected:
  assumes "length (s i) \<le> n" "\<And>x. dec (enc x) = x" "s i = map enc xs"
    "bc_quote (col, xs) = None" "derives n (k None) s out t"
  shows "derives n (quote_probe i dec col k) s out t"
  by (rule quote_probe_rejected[where xs=xs and enc=enc])
     (use assms quote_info_none_iff in simp_all)

lemma quote_probe_bc_accepted:
  assumes room: "length (s i) \<le> n" and dec: "\<And>x. dec (enc x) = x"
    and input: "s i = map enc xs" and budget: "indent_weight xs \<le> n"
    and quote: "bc_quote (col, xs) = Some l'"
  shows "\<exists>info. observes n (quote_probe i dec col) s (Some info) \<and> fst info = bc_ind (col, xs) \<and>
    derives n (enter_quote i enc dec col (fst info)) s [] (s(i := map enc (snd l')))"
proof -
  have obs: "observes n (quote_probe i dec col) s (quote_info col xs)"
    by (rule quote_probe_observes[where s=s and i=i and n=n and dec=dec and enc=enc and xs=xs and col=col, OF room dec input])
  define info where "info = (bc_ind (col, xs),
    (case dropWhile horizontal xs of [] \<Rightarrow> False | _ # r \<Rightarrow> r \<noteq> [] \<and> horizontal (hd r)))"
  have info: "quote_info col xs = Some info" "fst info = bc_ind (col, xs)"
    unfolding info_def using quote quote_info_bc[of col xs] by simp_all
  have o2: "observes n (quote_probe i dec col) s (Some info)" using obs info(1) by simp
  have run: "derives n (enter_quote i enc dec col (bc_ind (col, xs))) s [] (s(i := map enc (snd l')))"
    by (rule enter_quote_bc_derives[where s=s and i=i and n=n and dec=dec and enc=enc and xs=xs and col=col and l'=l',
        OF dec input budget quote])
  show ?thesis by (rule exI[of _ info]) (simp only: info(2) o2 run conjI refl)
qed

end