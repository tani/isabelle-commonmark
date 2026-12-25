theory Destination
  imports Bare_Destination Delimited_Text Track_Relocation RTG.RTG_Syntax
begin

section \<open>One bank for inline and definition destinations\<close>

text \<open>The pointy scanner and the bare scanner are relocated, by program syntax
  only, onto four private scalar tracks. The source track holds the unread
  text, the output track the consumed destination in reverse order, the flag
  track the verdict and the spare track the parenthesis depth of the bare
  scan. A successful run leaves the remainder on the source track, the reversed
  destination on the output track and one marker on the flag track; a failed
  run restores the original text. The definition mode adds the single
  constant-lookahead rejection of an empty unpointed destination. The
  inverse phrase knows whether the destination was pointy and restores the
  original text from the successful store, without any copy of the input.\<close>

datatype dd_lane = DdSrc | DdOut | DdFlag | DdSpare

instance dd_lane :: finite
proof
  have "UNIV = set [DdSrc, DdOut, DdFlag, DdSpare]"
    by (auto; case_tac x; auto)
  then show "finite (UNIV :: dd_lane set)" by (metis finite_set)
qed

definition dd_store :: "source \<Rightarrow> source \<Rightarrow> scalar list \<Rightarrow> scalar list \<Rightarrow>
    (dd_lane, scalar) store" where
  "dd_store cs out fl sp i = (case i of
      DdSrc \<Rightarrow> cs | DdOut \<Rightarrow> out | DdFlag \<Rightarrow> fl | DdSpare \<Rightarrow> sp)"

definition dd_init :: "source \<Rightarrow> (dd_lane, scalar) store" where
  "dd_init xs = dd_store xs [] [] []"

rtg_predicate dd_angled :: "source \<Rightarrow> bool" where
  "dd_angled xs" ::=
    "(case xs of u # _ \<Rightarrow> point u = (ASCII ''<'') | [] \<Rightarrow> False)"
rtg_end

lemma dd_store_lanes [simp]:
  "dd_store cs out fl sp DdSrc = cs"
  "dd_store cs out fl sp DdOut = out"
  "dd_store cs out fl sp DdFlag = fl"
  "dd_store cs out fl sp DdSpare = sp"
  by (simp_all add: dd_store_def)

lemma dd_store_src: "(dd_store cs out fl sp)(DdSrc := x) = dd_store x out fl sp"
  by (rule ext) (simp add: dd_store_def split: dd_lane.splits)

lemma dd_store_out: "(dd_store cs out fl sp)(DdOut := x) = dd_store cs x fl sp"
  by (rule ext) (simp add: dd_store_def split: dd_lane.splits)

lemma dd_store_flag: "(dd_store cs out fl sp)(DdFlag := x) = dd_store cs out x sp"
  by (rule ext) (simp add: dd_store_def split: dd_lane.splits)

lemma dd_store_ext: "dd_store (s DdSrc) (s DdOut) (s DdFlag) (s DdSpare) = s"
  by (rule ext) (simp add: dd_store_def split: dd_lane.splits)

subsection \<open>Lane maps of the two relocated scanners\<close>

fun bare_to_dd :: "bare_lane \<Rightarrow> dd_lane" where
  "bare_to_dd BareSrc = DdSrc" | "bare_to_dd BareOut = DdOut"
| "bare_to_dd BareDepth = DdSpare" | "bare_to_dd BareFlag = DdFlag"

fun dd_to_bare :: "dd_lane \<Rightarrow> bare_lane" where
  "dd_to_bare DdSrc = BareSrc" | "dd_to_bare DdOut = BareOut"
| "dd_to_bare DdSpare = BareDepth" | "dd_to_bare DdFlag = BareFlag"

fun qd_to_dd :: "qd_lane \<Rightarrow> dd_lane" where
  "qd_to_dd QdSrc = DdSrc" | "qd_to_dd QdBody = DdOut"
| "qd_to_dd QdSpare = DdSpare" | "qd_to_dd QdFlag = DdFlag"

fun dd_to_qd :: "dd_lane \<Rightarrow> qd_lane" where
  "dd_to_qd DdSrc = QdSrc" | "dd_to_qd DdOut = QdBody"
| "dd_to_qd DdSpare = QdSpare" | "dd_to_qd DdFlag = QdFlag"

lemma bare_dd_pick: "Some (dd_to_bare j) = Some i \<longleftrightarrow> j = bare_to_dd i"
  by (cases j; cases i; simp)

lemma qd_dd_pick: "Some (dd_to_qd j) = Some i \<longleftrightarrow> j = qd_to_dd i"
  by (cases j; cases i; simp)

rtg_fragment dd_bare :: "(dd_lane, scalar,scalar) phrase" where
  "dd_bare" ::=
    \<open>relocate bare_to_dd id id bare_scan\<close>
rtg_end

rtg_fragment dd_angle :: "(dd_lane, scalar,scalar) phrase" where
  "dd_angle" ::=
    \<open>relocate qd_to_dd id id qd_angle_phrase\<close>
rtg_end

lemma dd_bare_derives:
  assumes "derives n bare_scan (bare_init xs) [] t"
  shows "derives n dd_bare (dd_init xs) [] (\<lambda>j. t (dd_to_bare j))"
proof -
  have start: "\<And>i. dd_init xs (bare_to_dd i) = map id (bare_init xs i)"
    by (case_tac i) (simp_all add: dd_init_def bare_init_def)
  have "derives n (relocate bare_to_dd id id bare_scan) (dd_init xs) []
      (place (\<lambda>j. Some (dd_to_bare j)) id (dd_init xs) t)"
    by (rule relocate_at[OF bare_dd_pick _ start assms]) simp
  moreover have "place (\<lambda>j. Some (dd_to_bare j)) id (dd_init xs) t = (\<lambda>j. t (dd_to_bare j))"
    by (rule ext) (simp add: place_def)
  ultimately show ?thesis unfolding dd_bare_def by simp
qed

lemma dd_angle_derives:
  assumes "derives n qd_angle_phrase (qd_input xs) [] t"
  shows "derives n dd_angle (dd_init xs) [] (\<lambda>j. t (dd_to_qd j))"
proof -
  have start: "\<And>i. dd_init xs (qd_to_dd i) = map id (qd_input xs i)"
    by (case_tac i) (simp_all add: dd_init_def qd_input_def qd_blank_def)
  have "derives n (relocate qd_to_dd id id qd_angle_phrase) (dd_init xs) []
      (place (\<lambda>j. Some (dd_to_qd j)) id (dd_init xs) t)"
    by (rule relocate_at[OF qd_dd_pick _ start assms]) simp
  moreover have "place (\<lambda>j. Some (dd_to_qd j)) id (dd_init xs) t = (\<lambda>j. t (dd_to_qd j))"
    by (rule ext) (simp add: place_def)
  ultimately show ?thesis unfolding dd_angle_def by simp
qed

subsection \<open>Merged destination scan\<close>

text \<open>In definition mode, a successful bare scan that consumed nothing is
  rejected. The consumed prefix is empty exactly when the output track is
  empty, so only the flag is removed.\<close>

rtg_fragment dd_nonempty :: "(dd_lane, scalar,scalar) phrase" where
  "dd_nonempty" ::=
    inspect "h" (
      case_top "h DdFlag"
        on "None" (empty)
        on "Some _" (
          case_top "h DdOut"
            on "None" (pop "DdFlag")
            on "Some _" (empty)))
rtg_end

rtg_fragment dd_bare_part :: "bool \<Rightarrow> (dd_lane, scalar,scalar) phrase" where
  "dd_bare_part defmode" ::=
    dd_bare (when_top "defmode" (dd_nonempty) otherwise_top (empty))
rtg_end

rtg_fragment dd_dest :: "bool \<Rightarrow> (dd_lane, scalar,scalar) phrase" where
  "dd_dest defmode" ::=
    inspect "h" (
      case_top "h DdSrc"
        on "None" (\<open>dd_bare_part defmode\<close>)
        on "Some u" (
          when_top "point u = (ASCII ''<'')" (dd_angle) otherwise_top (\<open>dd_bare_part defmode\<close>)))
rtg_end

lemma dd_nonempty_keep:
  assumes "s DdFlag = [] \<or> s DdOut \<noteq> []"
  shows "derives n dd_nonempty s [] s"
  unfolding dd_nonempty_def
proof (rule derives.inspect)
  show "derives n (case peek s DdFlag of None \<Rightarrow> Silent
      | Some _ \<Rightarrow> (case peek s DdOut of None \<Rightarrow> Discard DdFlag | Some _ \<Rightarrow> Silent)) s [] s"
    using assms by (cases "s DdFlag"; cases "s DdOut") (simp_all add: peek_def derives.skip)
qed

lemma dd_nonempty_drop:
  assumes "s DdFlag = f # fl" "s DdOut = []"
  shows "derives n dd_nonempty s [] (s(DdFlag := fl))"
  unfolding dd_nonempty_def
proof (rule derives.inspect)
  show "derives n (case peek s DdFlag of None \<Rightarrow> Silent
      | Some _ \<Rightarrow> (case peek s DdOut of None \<Rightarrow> Discard DdFlag | Some _ \<Rightarrow> Silent)) s [] (s(DdFlag := fl))"
    using assms by (simp add: peek_def derives.toss)
qed

lemma dd_bare_part_plain:
  assumes "derives n dd_bare s [] t"
  shows "derives n (dd_bare_part False) s [] t"
  unfolding dd_bare_part_def using derives_seq0[OF assms derives.skip] by simp

lemma dd_bare_part_keep:
  assumes "derives n dd_bare s [] t" "t DdFlag = [] \<or> t DdOut \<noteq> []"
  shows "derives n (dd_bare_part True) s [] t"
  unfolding dd_bare_part_def using derives_seq0[OF assms(1) dd_nonempty_keep[OF assms(2)]] by simp

lemma dd_bare_part_drop:
  assumes "derives n dd_bare s [] t" "t DdFlag = f # fl" "t DdOut = []"
  shows "derives n (dd_bare_part True) s [] (t(DdFlag := fl))"
  unfolding dd_bare_part_def using derives_seq0[OF assms(1) dd_nonempty_drop[OF assms(2,3)]] by simp

lemma dd_dest_angle:
  assumes "s DdSrc = u # cs" "point u = 60" "derives n dd_angle s [] t"
  shows "derives n (dd_dest dm) s [] t"
  unfolding dd_dest_def by (rule derives.inspect) (simp add: peek_def assms)

lemma dd_dest_nil:
  assumes "s DdSrc = []" "derives n (dd_bare_part dm) s [] t"
  shows "derives n (dd_dest dm) s [] t"
  unfolding dd_dest_def by (rule derives.inspect) (simp add: peek_def assms)

lemma dd_dest_bare:
  assumes "s DdSrc = u # cs" "point u \<noteq> 60" "derives n (dd_bare_part dm) s [] t"
  shows "derives n (dd_dest dm) s [] t"
  unfolding dd_dest_def by (rule derives.inspect) (simp add: peek_def assms)

subsection \<open>Restoring the original text\<close>

text \<open>With the pointy flag known, the source is rebuilt as
  @{text "(if angled then [<] @ d @ [>] else d) @ r"} by pushing the closing
  bracket, draining the output track onto the source and pushing the opening
  bracket, then dropping the flag. Every step moves or pushes one scalar and
  every track stays within the length of the original text.\<close>

rtg_fragment dd_undo :: "bool \<Rightarrow> (dd_lane, scalar,scalar) phrase" where
  "dd_undo angled" ::=
    (when_top "angled" (
       push "DdSrc" "scalar_of (ASCII ''>'')" \<open>drain DdOut DdSrc\<close> push "DdSrc" "scalar_of (ASCII ''<'')"
     ) otherwise_top (
       \<open>drain DdOut DdSrc\<close>))
    pop "DdFlag"
rtg_end

lemma dd_put_src:
  assumes "length cs < n"
  shows "derives n (Store DdSrc a) (dd_store cs out fl sp) [] (dd_store (a # cs) out fl sp)"
  using scalar_put[of "dd_store cs out fl sp" DdSrc n a] assms by (simp add: dd_store_src)

lemma dd_toss_flag:
  "derives n (Discard DdFlag) (dd_store cs out (f # fl) sp) [] (dd_store cs out fl sp)"
  using scalar_toss[of "dd_store cs out (f # fl) sp" DdFlag f fl n] by (simp add: dd_store_flag)

lemma dd_drain_out:
  assumes "length cs + length out \<le> n"
  shows "derives n (drain DdOut DdSrc) (dd_store cs out fl sp) [] (dd_store (rev out @ cs) [] fl sp)"
proof -
  have "derives n (drain DdOut DdSrc) (dd_store cs out fl sp) []
      ((dd_store cs out fl sp)(DdOut := [], DdSrc := rev out @ cs))"
    using drain_derives[of DdOut DdSrc "dd_store cs out fl sp" n] assms by simp
  moreover have "(dd_store cs out fl sp)(DdOut := [], DdSrc := rev out @ cs) =
      dd_store (rev out @ cs) [] fl sp"
    by (rule ext) (simp add: dd_store_def split: dd_lane.splits)
  ultimately show ?thesis by simp
qed

lemma dd_undo_derives:
  assumes "0 < n" "length xs \<le> n"
    "xs = (if angled then [scalar_of 60] @ d @ [scalar_of 62] else d) @ r"
  shows "derives n (dd_undo angled) (dd_store r (rev d) [scalar_of 1] []) [] (dd_init xs)"
proof (cases angled)
  case False
  have xs: "xs = d @ r" using assms(3) False by simp
  have dr: "derives n (drain DdOut DdSrc) (dd_store r (rev d) [scalar_of 1] []) []
      (dd_store (d @ r) [] [scalar_of 1] [])"
    using dd_drain_out[of r "rev d" n "[scalar_of 1]" "[]"] assms(2) xs by simp
  have "derives n (Discard DdFlag) (dd_store (d @ r) [] [scalar_of 1] []) [] (dd_init xs)"
    using dd_toss_flag[of n "d @ r" "[]" "scalar_of 1" "[]" "[]"] xs by (simp add: dd_init_def)
  from derives_seq0[OF dr this] show ?thesis using False unfolding dd_undo_def by simp
next
  case True
  have xs: "xs = scalar_of 60 # (d @ scalar_of 62 # r)" using assms(3) True by simp
  have len: "length d + length r + 2 \<le> n" using assms(2) xs by simp
  have p1: "derives n (Store DdSrc (scalar_of 62)) (dd_store r (rev d) [scalar_of 1] []) []
      (dd_store (scalar_of 62 # r) (rev d) [scalar_of 1] [])"
    by (rule dd_put_src) (use len in simp)
  have d1: "derives n (drain DdOut DdSrc) (dd_store (scalar_of 62 # r) (rev d) [scalar_of 1] []) []
      (dd_store (d @ scalar_of 62 # r) [] [scalar_of 1] [])"
    using dd_drain_out[of "scalar_of 62 # r" "rev d" n "[scalar_of 1]" "[]"] len by simp
  have p2: "derives n (Store DdSrc (scalar_of 60)) (dd_store (d @ scalar_of 62 # r) [] [scalar_of 1] []) []
      (dd_store (scalar_of 60 # (d @ scalar_of 62 # r)) [] [scalar_of 1] [])"
    by (rule dd_put_src) (use len in simp)
  have t: "derives n (Discard DdFlag) (dd_store xs [] [scalar_of 1] []) [] (dd_init xs)"
    using dd_toss_flag[of n xs "[]" "scalar_of 1" "[]" "[]"] by (simp add: dd_init_def)
  have "derives n (Store DdSrc (scalar_of 62) ;; drain DdOut DdSrc ;; Store DdSrc (scalar_of 60))
      (dd_store r (rev d) [scalar_of 1] []) [] (dd_store xs [] [scalar_of 1] [])"
    using derives_seq0[OF p1 derives_seq0[OF d1 p2]] xs by simp
  from derives_seq0[OF this t] show ?thesis using True unfolding dd_undo_def by simp
qed

end
