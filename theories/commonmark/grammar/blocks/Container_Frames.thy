theory Container_Frames
  imports Track_Transfer
begin

section \<open>Finite summaries of open containers\<close>

text \<open>While completed children are stored elsewhere, an open container is
  represented on the frame stack by one symbol from a fixed finite alphabet.
  Numbers (list start, item indentation) are split into two scalars, so
  no symbol holds an unbounded natural. The innermost frame is the head of
  the stack. This theory fixes the finite algebra and its tape phrases; the
  correspondence with the converter's frames is in @{text Containers}.\<close>

definition enc_num :: "nat \<Rightarrow> scalar \<times> scalar" where
  "enc_num v = (scalar_of (v div 32768), scalar_of (v mod 32768))"

definition dec_num :: "scalar \<times> scalar \<Rightarrow> nat" where
  "dec_num p = point (fst p) * 32768 + point (snd p)"

lemma dec_enc_num:
  assumes "v < 55296 * 32768"
  shows "dec_num (enc_num v) = v"
proof -
  have hi: "v div 32768 < 55296" using assms by (simp add: less_mult_imp_div_less)
  have lo: "v mod 32768 < 32768" by simp
  have v1: "scalar_valid (v div 32768)" using hi by (simp add: scalar_valid_def)
  have v2: "scalar_valid (v mod 32768)" unfolding scalar_valid_def using lo by (intro conjI disjI1; linarith)
  show ?thesis
    using v1 v2 by (simp add: dec_num_def enc_num_def point_scalar_of)
qed

datatype fr_sym =
    FSDoc
  | FSQuote
  | FSItem scalar bool bool bool bool
  | FSList bool scalar "(scalar \<times> scalar) option" bool "(bool \<times> bool) option" bool

text \<open>@{text "FSItem need has_child any_gap newest_gap pending"}: the required
  indentation, whether a child exists, whether some child is followed by a
  blank line, whether the newest child is, and the pending blank-line flag.
  @{text "FSList ordered delimiter start older_ok newest pending"}: marker
  kind, start number, whether no older item has an internal or trailing gap,
  the internal and trailing gap of the newest item (none if no item yet),
  and the pending flag.\<close>

instance fr_sym :: finite
proof
  have "UNIV \<subseteq> {FSDoc, FSQuote} \<union> (\<lambda>(n, a, b, c, d). FSItem n a b c d) ` UNIV \<union>
      (\<lambda>(k, d, st, ol, nw, g). FSList k d st ol nw g) ` UNIV"
  proof
    fix x :: fr_sym
    show "x \<in> {FSDoc, FSQuote} \<union> (\<lambda>(n, a, b, c, d). FSItem n a b c d) ` UNIV \<union>
        (\<lambda>(k, d, st, ol, nw, g). FSList k d st ol nw g) ` UNIV"
      by (cases x) (force simp: image_def)+
  qed
  moreover have "finite ({FSDoc, FSQuote} \<union> (\<lambda>(n, a, b, c, d). FSItem n a b c d) ` UNIV \<union>
      (\<lambda>(k, d, st, ol, nw, g). FSList k d st ol nw g) ` UNIV)"
    by (intro finite_UnI finite_imageI) simp_all
  ultimately show "finite (UNIV :: fr_sym set)" by (rule finite_subset)
qed

section \<open>Algebra of summaries\<close>

text \<open>Adding a completed child, marking a gap between the newest child and a
  following block, setting the pending flag, and finishing the innermost
  frame into its parent. None of these look at the children themselves.\<close>

fun fr_add :: "fr_sym \<Rightarrow> fr_sym" where
  "fr_add (FSItem n ne a nw g) = FSItem n True a False g"
| "fr_add f = f"

fun fr_mark :: "fr_sym \<Rightarrow> fr_sym" where
  "fr_mark (FSItem n ne a nw g) =
     (if g \<and> ne then FSItem n ne True True g else FSItem n ne a nw g)"
| "fr_mark (FSList k d st ol nw g) =
     FSList k d st ol (case nw of None \<Rightarrow> None | Some (a, t) \<Rightarrow> if g then Some (a, True) else nw) g"
| "fr_mark f = f"

fun fr_setgap :: "bool \<Rightarrow> fr_sym \<Rightarrow> fr_sym" where
  "fr_setgap b (FSItem n ne a nw g) = FSItem n ne a nw b"
| "fr_setgap b (FSList k d st ol nw g) = FSList k d st ol nw b"
| "fr_setgap b f = f"

definition fr_older :: "bool \<Rightarrow> (bool \<times> bool) option \<Rightarrow> bool" where
  "fr_older ol nw = (case nw of None \<Rightarrow> True | Some (a, t) \<Rightarrow> ol \<and> \<not> a \<and> \<not> t)"

text \<open>The tightness of a finished list: no item has an internal gap and no
  item except the newest is followed by a gap.\<close>

fun fr_tight :: "fr_sym \<Rightarrow> bool" where
  "fr_tight (FSList k d st ol nw g) = (ol \<and> (case nw of None \<Rightarrow> True | Some (a, t) \<Rightarrow> \<not> a))"
| "fr_tight f = False"

fun fr_pop2 :: "fr_sym \<Rightarrow> fr_sym \<Rightarrow> fr_sym option" where
  "fr_pop2 FSQuote p = Some (fr_add p)"
| "fr_pop2 (FSItem n ne a nw g) (FSList k d st ol nl gl) =
     Some (FSList k d st (fr_older ol nl) (Some (a, g)) gl)"
| "fr_pop2 (FSList k d st ol nl g) p = Some (fr_add p)"
| "fr_pop2 f p = None"

fun fr_pop :: "fr_sym list \<Rightarrow> fr_sym list" where
  "fr_pop (f # p # fs) = (case fr_pop2 f p of Some q \<Rightarrow> q # fs | None \<Rightarrow> f # p # fs)"
| "fr_pop fs = fs"

definition fr_need :: "fr_sym \<Rightarrow> nat" where
  "fr_need f = (case f of FSItem n _ _ _ _ \<Rightarrow> point n | _ \<Rightarrow> 0)"

definition fr_has_child :: "fr_sym \<Rightarrow> bool" where
  "fr_has_child f = (case f of FSItem _ ne _ _ _ \<Rightarrow> ne | _ \<Rightarrow> False)"

definition fr_start :: "fr_sym \<Rightarrow> nat option" where
  "fr_start f = (case f of FSList _ _ st _ _ _ \<Rightarrow> map_option dec_num st | _ \<Rightarrow> None)"

definition fr_pending :: "fr_sym \<Rightarrow> bool" where
  "fr_pending f = (case f of FSItem _ _ _ _ g \<Rightarrow> g | FSList _ _ _ _ _ g \<Rightarrow> g | _ \<Rightarrow> False)"

lemma fr_setgap_pending [simp]: "fr_pending (fr_setgap b f) = (case f of FSItem _ _ _ _ _ \<Rightarrow> b | FSList _ _ _ _ _ _ \<Rightarrow> b | _ \<Rightarrow> False)"
  by (cases f) (simp_all add: fr_pending_def)

lemma fr_pop_length: "length (fr_pop fs) \<le> length fs"
  by (cases fs rule: fr_pop.cases) (auto split: option.splits)

section \<open>Productions on a frame track\<close>

text \<open>The frame stack lives on one track whose cells are the encodings of
  summary symbols, innermost frame at the head. All phrases below use only
  the visible head, constant lookahead and the generic transfer primitives.\<close>

lemma concat_singletons: "concat (map (\<lambda>x. [g x]) xs) = map g xs"
  by (induction xs) simp_all

lemma put_derives:
  "length (s A) < n \<Longrightarrow> t = s(A := a # s A) \<Longrightarrow> derives n (Store A a) s [] t"
  by (simp add: derives.put)

locale frame_codec =
  fixes enc :: "fr_sym \<Rightarrow> 'a" and dec :: "'a \<Rightarrow> fr_sym"
  assumes dec_enc [simp]: "dec (enc x) = x"
begin

definition top_update :: "'i \<Rightarrow> (fr_sym \<Rightarrow> fr_sym) \<Rightarrow> ('i,'a,scalar) phrase" where
  "top_update A h =
    Predict (\<lambda>v. case v A of None \<Rightarrow> Silent | Some a \<Rightarrow> Discard A ;; Store A (enc (h (dec a))))"

lemma top_update_derives:
  assumes "s A = map enc (x # xs)" "length xs < n"
  shows "derives n (top_update A h) s [] (s(A := map enc (h x # xs)))"
proof -
  have pop: "derives n (Discard A) s [] (s(A := map enc xs))"
    using assms(1) by (intro derives.toss) simp
  have put: "derives n (Store A (enc (h x))) (s(A := map enc xs)) []
      ((s(A := map enc xs))(A := enc (h x) # map enc xs))"
    using assms(2) by (intro put_derives) simp_all
  have both: "derives n (Discard A ;; Store A (enc (h x))) s [] (s(A := enc (h x) # map enc xs))"
    using derives_seq0[OF pop put] by simp
  show ?thesis
    unfolding top_update_def using both assms(1) by (intro derives.inspect) (simp add: peek_def)
qed

lemma top_update_empty:
  assumes "s A = []"
  shows "derives n (top_update A h) s [] s"
  unfolding top_update_def using assms by (intro derives.inspect) (simp add: peek_def derives.skip)

definition mark_top :: "'i \<Rightarrow> ('i,'a,scalar) phrase" where "mark_top A = top_update A fr_mark"
definition add_top :: "'i \<Rightarrow> ('i,'a,scalar) phrase" where "add_top A = top_update A fr_add"
definition setgap_top :: "bool \<Rightarrow> 'i \<Rightarrow> ('i,'a,scalar) phrase" where
  "setgap_top b A = top_update A (fr_setgap b)"

lemma mark_top_derives:
  "s A = map enc (x # xs) \<Longrightarrow> length xs < n \<Longrightarrow>
    derives n (mark_top A) s [] (s(A := map enc (fr_mark x # xs)))"
  unfolding mark_top_def by (rule top_update_derives)

lemma add_top_derives:
  "s A = map enc (x # xs) \<Longrightarrow> length xs < n \<Longrightarrow>
    derives n (add_top A) s [] (s(A := map enc (fr_add x # xs)))"
  unfolding add_top_def by (rule top_update_derives)

lemma setgap_top_derives:
  "s A = map enc (x # xs) \<Longrightarrow> length xs < n \<Longrightarrow>
    derives n (setgap_top b A) s [] (s(A := map enc (fr_setgap b x # xs)))"
  unfolding setgap_top_def by (rule top_update_derives)

text \<open>Finish the innermost frame: one or two frames are removed and at most
  one pushed. If no rule applies, the stack is restored.\<close>

definition pop_frame :: "'i \<Rightarrow> ('i,'a,scalar) phrase" where
  "pop_frame A = Predict (\<lambda>v. case v A of None \<Rightarrow> Silent | Some a \<Rightarrow>
     Discard A ;; Predict (\<lambda>w. case w A of None \<Rightarrow> Store A a | Some b \<Rightarrow>
       (case fr_pop2 (dec a) (dec b) of None \<Rightarrow> Store A a
        | Some q \<Rightarrow> Discard A ;; Store A (enc q))))"

lemma pop_frame_derives:
  assumes "s A = map enc xs" "length xs \<le> n"
  shows "derives n (pop_frame A) s [] (s(A := map enc (fr_pop xs)))"
proof (cases xs)
  case Nil
  then show ?thesis
    unfolding pop_frame_def using assms(1)
    by (intro derives.inspect) (simp add: peek_def derives.skip fun_upd_idem)
next
  case (Cons x r)
  have pop: "derives n (Discard A) s [] (s(A := map enc r))"
    using assms(1) Cons by (intro derives.toss) simp
  show ?thesis
  proof (cases r)
    case Nil
    have put: "derives n (Store A (enc x)) (s(A := [])) [] ((s(A := []))(A := [enc x]))"
      using Cons Nil assms(2) by (intro put_derives) simp_all
    have eq: "(s(A := []))(A := [enc x]) = s" using assms(1) Cons Nil by (auto simp: fun_eq_iff)
    have "derives n (Predict (\<lambda>w. case w A of None \<Rightarrow> Store A (enc x) | Some b \<Rightarrow>
       (case fr_pop2 (dec (enc x)) (dec b) of None \<Rightarrow> Store A (enc x)
        | Some q \<Rightarrow> Discard A ;; Store A (enc q)))) (s(A := [])) [] s"
      using put eq by (intro derives.inspect) (simp add: peek_def)
    then have "derives n (Discard A ;; Predict (\<lambda>w. case w A of None \<Rightarrow> Store A (enc x) | Some b \<Rightarrow>
       (case fr_pop2 (dec (enc x)) (dec b) of None \<Rightarrow> Store A (enc x)
        | Some q \<Rightarrow> Discard A ;; Store A (enc q)))) s [] s"
      using derives_seq0[OF pop[unfolded Nil, simplified]] by simp
    then show ?thesis
      unfolding pop_frame_def using assms(1) Cons Nil
      by (intro derives.inspect) (simp add: peek_def fun_upd_idem)
  next
    case (Cons p fs)
    have s1: "(s(A := map enc r)) A = enc p # map enc fs" using Cons by simp
    have rn: "length (map enc fs) < n" using assms(2) \<open>xs = x # r\<close> Cons by simp
    show ?thesis
    proof (cases "fr_pop2 x p")
      case None
      have put: "derives n (Store A (enc x)) (s(A := map enc r)) []
          ((s(A := map enc r))(A := enc x # map enc r))"
        using assms(2) \<open>xs = x # r\<close> Cons by (intro put_derives) simp_all
      have eq: "(s(A := map enc r))(A := enc x # map enc r) = s(A := map enc (fr_pop xs))"
        using None assms(1) \<open>xs = x # r\<close> Cons by (auto simp: fun_eq_iff)
      have in1: "derives n (Predict (\<lambda>w. case w A of None \<Rightarrow> Store A (enc x) | Some b \<Rightarrow>
          (case fr_pop2 (dec (enc x)) (dec b) of None \<Rightarrow> Store A (enc x)
           | Some q \<Rightarrow> Discard A ;; Store A (enc q)))) (s(A := map enc r)) [] (s(A := map enc (fr_pop xs)))"
        using put eq None s1 by (intro derives.inspect) (simp add: peek_def)
      show ?thesis
        unfolding pop_frame_def using derives_seq0[OF pop in1] assms(1) \<open>xs = x # r\<close>
        by (intro derives.inspect) (simp add: peek_def)
    next
      case (Some q)
      have pop2: "derives n (Discard A) (s(A := map enc r)) [] ((s(A := map enc r))(A := map enc fs))"
        using s1 by (intro derives.toss) simp
      have put: "derives n (Store A (enc q)) ((s(A := map enc r))(A := map enc fs)) []
          (((s(A := map enc r))(A := map enc fs))(A := enc q # map enc fs))"
        using rn by (intro put_derives) simp_all
      have eq: "((s(A := map enc r))(A := map enc fs))(A := enc q # map enc fs) = s(A := map enc (fr_pop xs))"
        using Some \<open>xs = x # r\<close> Cons by (auto simp: fun_eq_iff)
      have in1: "derives n (Predict (\<lambda>w. case w A of None \<Rightarrow> Store A (enc x) | Some b \<Rightarrow>
          (case fr_pop2 (dec (enc x)) (dec b) of None \<Rightarrow> Store A (enc x)
           | Some q \<Rightarrow> Discard A ;; Store A (enc q)))) (s(A := map enc r)) [] (s(A := map enc (fr_pop xs)))"
        using derives_seq0[OF pop2 put] eq Some s1 by (intro derives.inspect) (simp add: peek_def)
      show ?thesis
        unfolding pop_frame_def using derives_seq0[OF pop in1] assms(1) \<open>xs = x # r\<close>
        by (intro derives.inspect) (simp add: peek_def)
    qed
  qed
qed

text \<open>Applying a symbol map to every frame: move the stack to the scratch
  track A$\<rightarrow>$B while mapping, then move it back, which restores the original
  order. The scratch track must be empty; it is empty again at the end.\<close>

definition map_frames :: "'i \<Rightarrow> 'i \<Rightarrow> (fr_sym \<Rightarrow> fr_sym) \<Rightarrow> ('i,'a,scalar) phrase" where
  "map_frames A B h = route A B (\<lambda>a. [enc (h (dec a))]) ;; drain B A"

lemma map_frames_derives:
  assumes "A \<noteq> B" "s A = map enc xs" "s B = []" "length xs \<le> n"
  shows "derives n (map_frames A B h) s [] (s(A := map enc (map h xs)))"
proof -
  have conc: "concat (map (\<lambda>a. [enc (h (dec a))]) (s A)) = map (\<lambda>x. enc (h x)) xs"
    using assms(2) by (simp add: concat_singletons o_def)
  have r: "derives n (route A B (\<lambda>a. [enc (h (dec a))])) s []
      (s(A := [], B := rev (map (\<lambda>x. enc (h x)) xs) @ s B))"
    using route_derives[OF assms(1), of s "\<lambda>a. [enc (h (dec a))]" n] assms conc by simp
  define t where "t = s(A := [], B := rev (map (\<lambda>x. enc (h x)) xs))"
  have t': "s(A := [], B := rev (map (\<lambda>x. enc (h x)) xs) @ s B) = t"
    using assms(3) by (simp add: t_def)
  have d: "derives n (drain B A) t [] (t(B := [], A := rev (t B) @ t A))"
    by (rule drain_derives) (use assms in \<open>simp_all add: t_def\<close>)
  have eq: "t(B := [], A := rev (t B) @ t A) = s(A := map enc (map h xs))"
    using assms(1,2,3) by (auto simp: t_def fun_eq_iff rev_map)
  show ?thesis
    unfolding map_frames_def using derives_seq0[OF r[unfolded t'] d] eq by simp
qed

definition map_gap :: "'i \<Rightarrow> 'i \<Rightarrow> bool \<Rightarrow> ('i,'a,scalar) phrase" where
  "map_gap A B b = map_frames A B (fr_setgap b)"

lemma map_gap_derives:
  "A \<noteq> B \<Longrightarrow> s A = map enc xs \<Longrightarrow> s B = [] \<Longrightarrow> length xs \<le> n \<Longrightarrow>
    derives n (map_gap A B b) s [] (s(A := map enc (map (fr_setgap b) xs)))"
  unfolding map_gap_def by (rule map_frames_derives)

end

end
