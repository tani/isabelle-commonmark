theory Link_Tail
  imports Destination Title_Closer Link_Label RTG.RTG_Syntax
begin

section \<open>Link and definition tails on one bank\<close>

text \<open>One bank of ten scalar tracks composes the destination bank and the
  closer bank by relocation. The source track holds the unread text, the
  destination, title and key tracks hold the outputs (the first two reversed),
  the flag track is the verdict, the lead track keeps the gap before the
  destination reversed, and the mid track keeps the destination bank's verdict
  while the closer runs. The gap, spare and work tracks belong to the closer and
  are blank at every endpoint. A failed run is rolled back by constant-width
  windows and moves, with no copy of the input.\<close>

datatype tl_lane = TlSrc | TlDest | TlTitle | TlKey | TlFlag | TlLead | TlMid | TlGap | TlSpare | TlWork

instance tl_lane :: finite
proof
  have e: "UNIV = {TlSrc, TlDest, TlTitle, TlKey, TlFlag, TlLead, TlMid, TlGap, TlSpare, TlWork}"
    by (rule UNIV_eq_I; case_tac x; simp)
  show "finite (UNIV :: tl_lane set)" by (subst e) simp
qed

definition tl_at :: "source \<Rightarrow> source \<Rightarrow> source \<Rightarrow> source \<Rightarrow> source \<Rightarrow> source \<Rightarrow>
    source \<Rightarrow> source \<Rightarrow> source \<Rightarrow> source \<Rightarrow> (tl_lane, scalar) store" where
  "tl_at xs dst ttl key fl lead mid gap sp wk = (\<lambda>i. case i of
      TlSrc \<Rightarrow> xs | TlDest \<Rightarrow> dst | TlTitle \<Rightarrow> ttl | TlKey \<Rightarrow> key | TlFlag \<Rightarrow> fl
    | TlLead \<Rightarrow> lead | TlMid \<Rightarrow> mid | TlGap \<Rightarrow> gap | TlSpare \<Rightarrow> sp | TlWork \<Rightarrow> wk)"

abbreviation tl_init :: "source \<Rightarrow> (tl_lane, scalar) store" where
  "tl_init xs \<equiv> tl_at xs [] [] [] [] [] [] [] [] []"

lemma tl_at_lanes [simp]:
  "tl_at xs dst ttl key fl lead mid gap sp wk TlSrc = xs"
  "tl_at xs dst ttl key fl lead mid gap sp wk TlDest = dst"
  "tl_at xs dst ttl key fl lead mid gap sp wk TlTitle = ttl"
  "tl_at xs dst ttl key fl lead mid gap sp wk TlKey = key"
  "tl_at xs dst ttl key fl lead mid gap sp wk TlFlag = fl"
  "tl_at xs dst ttl key fl lead mid gap sp wk TlLead = lead"
  "tl_at xs dst ttl key fl lead mid gap sp wk TlMid = mid"
  "tl_at xs dst ttl key fl lead mid gap sp wk TlGap = gap"
  "tl_at xs dst ttl key fl lead mid gap sp wk TlSpare = sp"
  "tl_at xs dst ttl key fl lead mid gap sp wk TlWork = wk"
  by (simp_all add: tl_at_def)

lemma tl_at_src: "(tl_at xs dst ttl key fl lead mid gap sp wk)(TlSrc := x) =
    tl_at x dst ttl key fl lead mid gap sp wk"
  by (rule ext) (simp add: tl_at_def split: tl_lane.splits)

lemma tl_at_lead: "(tl_at xs dst ttl key fl lead mid gap sp wk)(TlLead := x) =
    tl_at xs dst ttl key fl x mid gap sp wk"
  by (rule ext) (simp add: tl_at_def split: tl_lane.splits)

lemma tl_at_key: "(tl_at xs dst ttl key fl lead mid gap sp wk)(TlKey := x) =
    tl_at xs dst ttl x fl lead mid gap sp wk"
  by (rule ext) (simp add: tl_at_def split: tl_lane.splits)

lemma tl_at_mid: "(tl_at xs dst ttl key fl lead mid gap sp wk)(TlMid := x) =
    tl_at xs dst ttl key fl lead x gap sp wk"
  by (rule ext) (simp add: tl_at_def split: tl_lane.splits)

subsection \<open>Embedding the two banks\<close>

fun dd_to_tl :: "dd_lane \<Rightarrow> tl_lane" where
  "dd_to_tl DdSrc = TlSrc" | "dd_to_tl DdOut = TlDest"
| "dd_to_tl DdFlag = TlMid" | "dd_to_tl DdSpare = TlSpare"

fun tl_to_dd :: "tl_lane \<Rightarrow> dd_lane option" where
  "tl_to_dd TlSrc = Some DdSrc" | "tl_to_dd TlDest = Some DdOut"
| "tl_to_dd TlMid = Some DdFlag" | "tl_to_dd TlSpare = Some DdSpare"
| "tl_to_dd TlTitle = None" | "tl_to_dd TlKey = None" | "tl_to_dd TlFlag = None"
| "tl_to_dd TlLead = None" | "tl_to_dd TlGap = None" | "tl_to_dd TlWork = None"

fun cl_to_tl :: "cl_lane \<Rightarrow> tl_lane" where
  "cl_to_tl ClSrc = TlSrc" | "cl_to_tl ClTitle = TlTitle" | "cl_to_tl ClGap = TlGap"
| "cl_to_tl ClSpare = TlSpare" | "cl_to_tl ClFlag = TlFlag" | "cl_to_tl ClWork = TlWork"

fun tl_to_cl :: "tl_lane \<Rightarrow> cl_lane option" where
  "tl_to_cl TlSrc = Some ClSrc" | "tl_to_cl TlTitle = Some ClTitle" | "tl_to_cl TlGap = Some ClGap"
| "tl_to_cl TlSpare = Some ClSpare" | "tl_to_cl TlFlag = Some ClFlag" | "tl_to_cl TlWork = Some ClWork"
| "tl_to_cl TlDest = None" | "tl_to_cl TlKey = None" | "tl_to_cl TlLead = None"
| "tl_to_cl TlMid = None"

lemma tl_dd_pick: "tl_to_dd j = Some i \<longleftrightarrow> j = dd_to_tl i"
  by (cases j; cases i; simp)

lemma tl_cl_pick: "tl_to_cl j = Some i \<longleftrightarrow> j = cl_to_tl i"
  by (cases j; cases i; simp)

lemma tl_dd_run:
  assumes "derives n p (dd_store a b c e) out t"
  shows "derives n (relocate dd_to_tl id id p) (tl_at a b ttl key fl lead c gap e wk) out
    (tl_at (t DdSrc) (t DdOut) ttl key fl lead (t DdFlag) gap (t DdSpare) wk)"
proof -
  have start: "\<And>i. tl_at a b ttl key fl lead c gap e wk (dd_to_tl i) = map id (dd_store a b c e i)"
    by (case_tac i) simp_all
  have "derives n (relocate dd_to_tl id id p) (tl_at a b ttl key fl lead c gap e wk) out
      (place tl_to_dd id (tl_at a b ttl key fl lead c gap e wk) t)"
    by (rule relocate_at[OF tl_dd_pick _ start assms]) simp
  moreover have "place tl_to_dd id (tl_at a b ttl key fl lead c gap e wk) t =
      tl_at (t DdSrc) (t DdOut) ttl key fl lead (t DdFlag) gap (t DdSpare) wk"
    by (rule ext) (case_tac x, simp_all add: place_def)
  ultimately show ?thesis by simp
qed

lemma tl_cl_run:
  assumes "derives n p (cl_at a b g sp f w) out t"
  shows "derives n (relocate cl_to_tl id id p) (tl_at a dst b key f lead mid g sp w) out
    (tl_at (t ClSrc) dst (t ClTitle) key (t ClFlag) lead mid (t ClGap) (t ClSpare) (t ClWork))"
proof -
  have start: "\<And>i. tl_at a dst b key f lead mid g sp w (cl_to_tl i) = map id (cl_at a b g sp f w i)"
    by (case_tac i) (simp_all add: cl_at_def)
  have "derives n (relocate cl_to_tl id id p) (tl_at a dst b key f lead mid g sp w) out
      (place tl_to_cl id (tl_at a dst b key f lead mid g sp w) t)"
    by (rule relocate_at[OF tl_cl_pick _ start assms]) simp
  moreover have "place tl_to_cl id (tl_at a dst b key f lead mid g sp w) t =
      tl_at (t ClSrc) dst (t ClTitle) key (t ClFlag) lead mid (t ClGap) (t ClSpare) (t ClWork)"
    by (rule ext) (case_tac x, simp_all add: place_def)
  ultimately show ?thesis by simp
qed

subsection \<open>Destination, closer and rollback of the destination\<close>

rtg_fragment tl_core :: "bool \<Rightarrow> bool \<Rightarrow> (tl_lane, scalar,scalar) phrase" where
  "tl_core dm angled" ::=
    \<open>relocate dd_to_tl id id (dd_dest dm)\<close>
    inspect "h" (
      case_top "h TlMid"
        on "None" (empty)
        on "Some _" (
          \<open>relocate cl_to_tl id id (closer dm)\<close>
          inspect "h'" (
            case_top "h' TlFlag"
              on "None" (\<open>relocate dd_to_tl id id (dd_undo angled)\<close>)
              on "Some _" (pop "TlMid"))))
rtg_end

lemma tl_core_ok:
  assumes dd: "derives n (dd_dest dm) (dd_init x) [] (dd_store r (rev d) [scalar_of 1] [])"
    and cl: "derives n (closer dm) (cl_init r) [] (cl_store r' tt [scalar_of 1])"
  shows "derives n (tl_core dm angled) (tl_at x [] [] key [] lead [] [] [] []) []
    (tl_at r' (rev d) tt key [scalar_of 1] lead [] [] [] [])"
proof -
  have a: "derives n (relocate dd_to_tl id id (dd_dest dm)) (tl_at x [] [] key [] lead [] [] [] []) []
      (tl_at r (rev d) [] key [] lead [scalar_of 1] [] [] [])"
    using tl_dd_run[OF dd[unfolded dd_init_def], of "[]" key "[]" lead "[]" "[]"] by simp
  have b: "derives n (relocate cl_to_tl id id (closer dm)) (tl_at r (rev d) [] key [] lead [scalar_of 1] [] [] []) []
      (tl_at r' (rev d) tt key [scalar_of 1] lead [scalar_of 1] [] [] [])"
    using tl_cl_run[OF cl, of "rev d" key lead "[scalar_of 1]"] by (simp add: cl_at_def)
  have c: "derives n (Discard TlMid) (tl_at r' (rev d) tt key [scalar_of 1] lead [scalar_of 1] [] [] []) []
      (tl_at r' (rev d) tt key [scalar_of 1] lead [] [] [] [])"
    using scalar_toss[of "tl_at r' (rev d) tt key [scalar_of 1] lead [scalar_of 1] [] [] []" TlMid
      "scalar_of 1" "[]" n] by (simp add: tl_at_mid)
  have i2: "derives n (Predict (\<lambda>h'. case h' TlFlag of
             None \<Rightarrow> relocate dd_to_tl id id (dd_undo angled)
           | Some _ \<Rightarrow> Discard TlMid)) (tl_at r' (rev d) tt key [scalar_of 1] lead [scalar_of 1] [] [] []) []
      (tl_at r' (rev d) tt key [scalar_of 1] lead [] [] [] [])"
    by (rule derives.inspect, simp only: peek_def tl_at_lanes list.case option.case, rule c)
  have i1: "derives n (Predict (\<lambda>h. case h TlMid of
        None \<Rightarrow> Silent
      | Some _ \<Rightarrow> (relocate cl_to_tl id id (closer dm) ;;
          Predict (\<lambda>h'. case h' TlFlag of
             None \<Rightarrow> relocate dd_to_tl id id (dd_undo angled)
           | Some _ \<Rightarrow> Discard TlMid)))) (tl_at r (rev d) [] key [] lead [scalar_of 1] [] [] []) []
      (tl_at r' (rev d) tt key [scalar_of 1] lead [] [] [] [])"
    by (rule derives.inspect, simp only: peek_def tl_at_lanes list.case option.case, rule derives_seq0[OF b i2])
  show ?thesis unfolding tl_core_def by (rule derives_seq0[OF a i1])
qed

lemma tl_core_dd_fail:
  assumes dd: "derives n (dd_dest dm) (dd_init x) [] (dd_init x)"
  shows "derives n (tl_core dm angled) (tl_at x [] [] key [] lead [] [] [] []) []
    (tl_at x [] [] key [] lead [] [] [] [])"
proof -
  have a: "derives n (relocate dd_to_tl id id (dd_dest dm)) (tl_at x [] [] key [] lead [] [] [] []) []
      (tl_at x [] [] key [] lead [] [] [] [])"
    using tl_dd_run[OF dd[unfolded dd_init_def], of "[]" key "[]" lead "[]" "[]"] by simp
  have i1: "derives n (Predict (\<lambda>h. case h TlMid of
        None \<Rightarrow> Silent
      | Some _ \<Rightarrow> (relocate cl_to_tl id id (closer dm) ;;
          Predict (\<lambda>h'. case h' TlFlag of
             None \<Rightarrow> relocate dd_to_tl id id (dd_undo angled)
           | Some _ \<Rightarrow> Discard TlMid)))) (tl_at x [] [] key [] lead [] [] [] []) []
      (tl_at x [] [] key [] lead [] [] [] [])"
    by (rule derives.inspect) (simp add: peek_def derives.skip)
  show ?thesis unfolding tl_core_def by (rule derives_seq0[OF a i1])
qed

lemma tl_core_cl_fail:
  assumes dd: "derives n (dd_dest dm) (dd_init x) [] (dd_store r (rev d) [scalar_of 1] [])"
    and cl: "derives n (closer dm) (cl_init r) [] (cl_init r)"
    and undo: "derives n (dd_undo angled) (dd_store r (rev d) [scalar_of 1] []) [] (dd_init x)"
  shows "derives n (tl_core dm angled) (tl_at x [] [] key [] lead [] [] [] []) []
    (tl_at x [] [] key [] lead [] [] [] [])"
proof -
  have a: "derives n (relocate dd_to_tl id id (dd_dest dm)) (tl_at x [] [] key [] lead [] [] [] []) []
      (tl_at r (rev d) [] key [] lead [scalar_of 1] [] [] [])"
    using tl_dd_run[OF dd[unfolded dd_init_def], of "[]" key "[]" lead "[]" "[]"] by simp
  have b: "derives n (relocate cl_to_tl id id (closer dm)) (tl_at r (rev d) [] key [] lead [scalar_of 1] [] [] []) []
      (tl_at r (rev d) [] key [] lead [scalar_of 1] [] [] [])"
    using tl_cl_run[OF cl, of "rev d" key lead "[scalar_of 1]"] by (simp add: cl_at_def)
  have u: "derives n (relocate dd_to_tl id id (dd_undo angled)) (tl_at r (rev d) [] key [] lead [scalar_of 1] [] [] []) []
      (tl_at x [] [] key [] lead [] [] [] [])"
    using tl_dd_run[OF undo[unfolded dd_init_def], of "[]" key "[]" lead "[]" "[]"] by simp
  have i2: "derives n (Predict (\<lambda>h'. case h' TlFlag of
             None \<Rightarrow> relocate dd_to_tl id id (dd_undo angled)
           | Some _ \<Rightarrow> Discard TlMid)) (tl_at r (rev d) [] key [] lead [scalar_of 1] [] [] []) []
      (tl_at x [] [] key [] lead [] [] [] [])"
    by (rule derives.inspect, simp only: peek_def tl_at_lanes list.case option.case, rule u)
  have i1: "derives n (Predict (\<lambda>h. case h TlMid of
        None \<Rightarrow> Silent
      | Some _ \<Rightarrow> (relocate cl_to_tl id id (closer dm) ;;
          Predict (\<lambda>h'. case h' TlFlag of
             None \<Rightarrow> relocate dd_to_tl id id (dd_undo angled)
           | Some _ \<Rightarrow> Discard TlMid)))) (tl_at r (rev d) [] key [] lead [scalar_of 1] [] [] []) []
      (tl_at x [] [] key [] lead [] [] [] [])"
    by (rule derives.inspect, simp only: peek_def tl_at_lanes list.case option.case, rule derives_seq0[OF b i2])
  show ?thesis unfolding tl_core_def by (rule derives_seq0[OF a i1])
qed

subsection \<open>Gap before the destination and rollback of the gap\<close>

rtg_predicate tl_angled_head :: "(tl_lane, scalar) tops \<Rightarrow> bool" where
  "tl_angled_head h" ::=
    "(case h TlSrc of None \<Rightarrow> False | Some e \<Rightarrow> point e = (ASCII ''<''))"
rtg_end

text \<open>On failure, the gap returns to the source track and then the
  constant-width @{text restore} phrase puts back the consumed prefix.\<close>

rtg_fragment tl_finish :: "bool \<Rightarrow> (tl_lane, scalar,scalar) phrase \<Rightarrow> bool \<Rightarrow> (tl_lane, scalar,scalar) phrase" where
  "tl_finish dm restore angled" ::=
    \<open>tl_core dm angled\<close>
    inspect "h" (
      case_top "h TlFlag"
        on "Some _" (\<open>clear_stack TlLead\<close>)
        on "None" (\<open>drain TlLead TlSrc\<close> \<open>restore\<close>))
rtg_end

rtg_fragment tl_after_gap :: "bool \<Rightarrow> (tl_lane, scalar,scalar) phrase \<Rightarrow> (tl_lane, scalar,scalar) phrase" where
  "tl_after_gap dm restore" ::=
    \<open>shift_gap TlSrc TlLead id\<close>
    inspect "h" (\<open>tl_finish dm restore (tl_angled_head h)\<close>)
rtg_end

lemma tl_shift:
  assumes "length ys \<le> n"
  shows "derives n (shift_gap TlSrc TlLead id) (tl_at ys [] [] key [] [] [] [] [] []) []
    (tl_at (ws_gap_rest ys) [] [] key [] (rev (ws_gap_pre ys)) [] [] [] [])"
proof -
  have "derives n (shift_gap TlSrc TlLead id) (tl_at ys [] [] key [] [] [] [] [] []) []
    ((tl_at ys [] [] key [] [] [] [] [] [])(TlSrc := map id (ws_gap_rest ys),
      TlLead := rev (map id (ws_gap_pre ys)) @ []))"
    using shift_gap_derives[where s="tl_at ys [] [] key [] [] [] [] [] []" and n=n and i=TlSrc
      and j=TlLead and dec=id and enc=id and xs=ys] assms by simp
  then show ?thesis by (simp add: tl_at_src tl_at_lead)
qed

lemma tl_angled_head_peek:
  "tl_angled_head (peek (tl_at x dst ttl key fl lead mid gap sp wk)) = dd_angled x"
  by (cases x) (simp_all add: tl_angled_head_def peek_def dd_angled_def)

lemma tl_finish_ok:
  assumes dd: "derives n (dd_dest dm) (dd_init x) [] (dd_store r (rev d) [scalar_of 1] [])"
    and cl: "derives n (closer dm) (cl_init r) [] (cl_store r' tt [scalar_of 1])"
  shows "derives n (tl_finish dm restore angled) (tl_at x [] [] key [] lead [] [] [] []) []
    (tl_at r' (rev d) tt key [scalar_of 1] [] [] [] [] [])"
proof -
  have core: "derives n (tl_core dm angled) (tl_at x [] [] key [] lead [] [] [] []) []
      (tl_at r' (rev d) tt key [scalar_of 1] lead [] [] [] [])"
    by (rule tl_core_ok[OF dd cl])
  have clr: "derives n (clear_stack TlLead) (tl_at r' (rev d) tt key [scalar_of 1] lead [] [] [] []) []
      (tl_at r' (rev d) tt key [scalar_of 1] [] [] [] [] [])"
    using clear_stack_derives[of n TlLead "tl_at r' (rev d) tt key [scalar_of 1] lead [] [] [] []"]
    by (simp add: tl_at_lead)
  have insp: "derives n (Predict (\<lambda>h. case h TlFlag of
        Some _ \<Rightarrow> clear_stack TlLead
      | None \<Rightarrow> drain TlLead TlSrc ;; restore))
      (tl_at r' (rev d) tt key [scalar_of 1] lead [] [] [] []) []
      (tl_at r' (rev d) tt key [scalar_of 1] [] [] [] [] [])"
    by (rule derives.inspect, simp only: peek_def tl_at_lanes list.case option.case, rule clr)
  show ?thesis unfolding tl_finish_def by (rule derives_seq0[OF core insp])
qed

lemma tl_finish_rollback:
  assumes core: "derives n (tl_core dm angled) (tl_at x [] [] key [] lead [] [] [] []) []
      (tl_at x [] [] key [] lead [] [] [] [])"
    and cap: "length lead + length x \<le> n"
    and res: "derives n restore (tl_at (rev lead @ x) [] [] key [] [] [] [] [] []) [] F"
  shows "derives n (tl_finish dm restore angled) (tl_at x [] [] key [] lead [] [] [] []) [] F"
proof -
  have dr: "derives n (drain TlLead TlSrc) (tl_at x [] [] key [] lead [] [] [] []) []
      (tl_at (rev lead @ x) [] [] key [] [] [] [] [] [])"
    using drain_derives[of TlLead TlSrc "tl_at x [] [] key [] lead [] [] [] []" n] cap
    by (simp add: tl_at_src tl_at_lead)
  have insp: "derives n (Predict (\<lambda>h. case h TlFlag of
        Some _ \<Rightarrow> clear_stack TlLead
      | None \<Rightarrow> drain TlLead TlSrc ;; restore))
      (tl_at x [] [] key [] lead [] [] [] []) [] F"
    by (rule derives.inspect, simp only: peek_def tl_at_lanes list.case option.case, rule derives_seq0[OF dr res])
  show ?thesis unfolding tl_finish_def by (rule derives_seq0[OF core insp])
qed

lemma tl_after_gap_ok:
  assumes len: "length ys \<le> n" and x: "x = ws_gap_rest ys"
    and dd: "derives n (dd_dest dm) (dd_init x) [] (dd_store r (rev d) [scalar_of 1] [])"
    and cl: "derives n (closer dm) (cl_init r) [] (cl_store r' tt [scalar_of 1])"
  shows "derives n (tl_after_gap dm restore) (tl_at ys [] [] key [] [] [] [] [] []) []
    (tl_at r' (rev d) tt key [scalar_of 1] [] [] [] [] [])"
proof -
  have sh: "derives n (shift_gap TlSrc TlLead id) (tl_at ys [] [] key [] [] [] [] [] []) []
      (tl_at x [] [] key [] (rev (ws_gap_pre ys)) [] [] [] [])"
    using tl_shift[OF len, of key] by (simp add: x)
  have insp: "derives n (Predict (\<lambda>h. tl_finish dm restore (tl_angled_head h)))
      (tl_at x [] [] key [] (rev (ws_gap_pre ys)) [] [] [] []) []
      (tl_at r' (rev d) tt key [scalar_of 1] [] [] [] [] [])"
    by (rule derives.inspect, rule tl_finish_ok[OF dd cl])
  show ?thesis unfolding tl_after_gap_def by (rule derives_seq0[OF sh insp])
qed

lemma tl_after_gap_dd_fail:
  assumes len: "length ys \<le> n" and x: "x = ws_gap_rest ys"
    and dd: "derives n (dd_dest dm) (dd_init x) [] (dd_init x)"
    and res: "derives n restore (tl_at ys [] [] key [] [] [] [] [] []) [] F"
  shows "derives n (tl_after_gap dm restore) (tl_at ys [] [] key [] [] [] [] [] []) [] F"
proof -
  have sh: "derives n (shift_gap TlSrc TlLead id) (tl_at ys [] [] key [] [] [] [] [] []) []
      (tl_at x [] [] key [] (rev (ws_gap_pre ys)) [] [] [] [])"
    using tl_shift[OF len, of key] by (simp add: x)
  have bk: "rev (rev (ws_gap_pre ys)) @ x = ys" using x ws_gap_split[of ys] by simp
  have cap: "length (rev (ws_gap_pre ys)) + length x \<le> n"
    using len x ws_gap_pre_length[of ys] by simp
  have fin: "derives n (tl_finish dm restore (tl_angled_head h))
      (tl_at x [] [] key [] (rev (ws_gap_pre ys)) [] [] [] []) [] F" for h
    by (rule tl_finish_rollback[OF tl_core_dd_fail[OF dd] cap]) (use res bk in simp)
  show ?thesis unfolding tl_after_gap_def
    by (rule derives_seq0[OF sh], rule derives.inspect, rule fin)
qed

lemma tl_after_gap_cl_fail:
  assumes len: "length ys \<le> n" and x: "x = ws_gap_rest ys"
    and dd: "derives n (dd_dest dm) (dd_init x) [] (dd_store r (rev d) [scalar_of 1] [])"
    and cl: "derives n (closer dm) (cl_init r) [] (cl_init r)"
    and undo: "derives n (dd_undo (dd_angled x)) (dd_store r (rev d) [scalar_of 1] []) [] (dd_init x)"
    and res: "derives n restore (tl_at ys [] [] key [] [] [] [] [] []) [] F"
  shows "derives n (tl_after_gap dm restore) (tl_at ys [] [] key [] [] [] [] [] []) [] F"
proof -
  have sh: "derives n (shift_gap TlSrc TlLead id) (tl_at ys [] [] key [] [] [] [] [] []) []
      (tl_at x [] [] key [] (rev (ws_gap_pre ys)) [] [] [] [])"
    using tl_shift[OF len, of key] by (simp add: x)
  have bk: "rev (rev (ws_gap_pre ys)) @ x = ys" using x ws_gap_split[of ys] by simp
  have cap: "length (rev (ws_gap_pre ys)) + length x \<le> n"
    using len x ws_gap_pre_length[of ys] by simp
  have fin: "derives n (tl_finish dm restore (dd_angled x))
      (tl_at x [] [] key [] (rev (ws_gap_pre ys)) [] [] [] []) [] F"
    by (rule tl_finish_rollback[OF tl_core_cl_fail[OF dd cl undo] cap]) (use res bk in simp)
  show ?thesis unfolding tl_after_gap_def
    by (rule derives_seq0[OF sh], rule derives.inspect) (simp only: tl_angled_head_peek fin)
qed

subsection \<open>Inline tail\<close>

rtg_fragment tl_inline :: "(tl_lane, scalar,scalar) phrase" where
  "tl_inline" ::=
    inspect "h" (
      case_top "h TlSrc"
        on "None" (empty)
        on "Some u" (
          when_top "point u = (ASCII ''('')" (
            pop "TlSrc" \<open>tl_after_gap False (Store TlSrc (scalar_of (ASCII ''('')))\<close>
          ) otherwise_top (empty)))
rtg_end

lemma tl_inline_skip:
  assumes "xs = [] \<or> (\<exists>u ys. xs = u # ys \<and> point u \<noteq> 40)"
  shows "derives n tl_inline (tl_init xs) [] (tl_init xs)"
  unfolding tl_inline_def
proof (rule derives.inspect)
  show "derives n (case peek (tl_init xs) TlSrc of None \<Rightarrow> Silent
      | Some u \<Rightarrow> if point u = 40 then Discard TlSrc ;; tl_after_gap False (Store TlSrc (scalar_of 40))
          else Silent) (tl_init xs) [] (tl_init xs)"
    using assms by (auto simp: peek_def derives.skip)
qed

lemma tl_inline_post:
  assumes "xs = u # ys" "point u = 40"
    and "derives n (tl_after_gap False (Store TlSrc (scalar_of 40))) (tl_at ys [] [] [] [] [] [] [] [] []) [] F"
  shows "derives n tl_inline (tl_init xs) [] F"
  unfolding tl_inline_def
proof (rule derives.inspect)
  have tos: "derives n (Discard TlSrc) (tl_init xs) [] (tl_at ys [] [] [] [] [] [] [] [] [])"
    using scalar_toss[of "tl_init xs" TlSrc u ys n] assms(1) by (simp add: tl_at_src)
  show "derives n (case peek (tl_init xs) TlSrc of None \<Rightarrow> Silent
      | Some u \<Rightarrow> if point u = 40 then Discard TlSrc ;; tl_after_gap False (Store TlSrc (scalar_of 40))
          else Silent) (tl_init xs) [] F"
    using derives_seq0[OF tos assms(3)] assms(1,2) by (simp add: peek_def)
qed

lemma tl_restore_inline:
  assumes "xs = u # ys" "point u = 40" "length xs \<le> n"
  shows "derives n (Store TlSrc (scalar_of 40)) (tl_at ys [] [] [] [] [] [] [] [] []) [] (tl_init xs)"
proof -
  have u: "u = scalar_of 40" using assms(2) by (metis scalar_of_point)
  have "length ys < n" using assms(1,3) by simp
  then show ?thesis
    using scalar_put[of "tl_at ys [] [] [] [] [] [] [] [] []" TlSrc n "scalar_of 40"]
    by (simp add: tl_at_src assms(1) u)
qed

subsection \<open>Definition tail\<close>

text \<open>The label probe looks at a constant window of 1001 scalars and
  reports the folded key and the length of the bracketed label. A second
  window of exactly that length plus one is read back and restored, and
  it supplies the prefix that a failed run puts back.\<close>

rtg_fragment tl_def_body :: "source \<Rightarrow> nat \<Rightarrow> source \<Rightarrow> (tl_lane, scalar,scalar) phrase" where
  "tl_def_body key c w" ::=
    when_top "length w = Suc c \<and> point (last w) = (ASCII '':'')" (
      \<open>discard TlSrc (Suc c)\<close> \<open>pushes TlKey (rev key)\<close>
      \<open>tl_after_gap True (clear_stack TlKey ;; pushes TlSrc (rev w))\<close>
    ) otherwise_top (
      empty)
rtg_end

rtg_fragment tl_def :: "(tl_lane, scalar,scalar) phrase" where
  "tl_def" ::=
    bind_top "label_probe TlSrc id" "dec" (
      case_top "dec"
        on "None" (empty)
        on "Some (key, c)" (\<open>window TlSrc (Suc c) (tl_def_body key c)\<close>))
rtg_end

lemma tl_def_none:
  assumes "length xs \<le> n" "label_decision (take 1001 xs) = None"
  shows "derives n tl_def (tl_init xs) [] (tl_init xs)"
  unfolding tl_def_def
  by (rule label_probe_derives[where enc=id and xs=xs]) (use assms in \<open>simp_all add: derives.skip\<close>)

lemma tl_def_label:
  assumes "length xs \<le> n" "label_decision (take 1001 xs) = Some (key, c)"
    "derives n (window TlSrc (Suc c) (tl_def_body key c)) (tl_init xs) out t"
  shows "derives n tl_def (tl_init xs) out t"
  unfolding tl_def_def
  by (rule label_probe_derives[where enc=id and xs=xs]) (use assms in simp_all)

lemma tl_def_nocolon:
  assumes "length xs \<le> n" "label_decision (take 1001 xs) = Some (key, c)"
    "\<not> (length (take (Suc c) xs) = Suc c \<and> point (last (take (Suc c) xs)) = 58)"
  shows "derives n tl_def (tl_init xs) [] (tl_init xs)"
proof (rule tl_def_label[OF assms(1,2)], rule window_derives)
  show "length (tl_init xs TlSrc) \<le> n" using assms(1) by simp
  show "derives n (tl_def_body key c (take (Suc c) (tl_init xs TlSrc))) (tl_init xs) [] (tl_init xs)"
    by (simp only: tl_at_lanes tl_def_body_def if_not_P[OF assms(3)], rule derives.skip)
qed

lemma tl_def_post:
  assumes len: "length xs \<le> n" and dec: "label_decision (take 1001 xs) = Some (key, c)"
    and w: "length (take (Suc c) xs) = Suc c" "point (last (take (Suc c) xs)) = 58"
    and key: "length key \<le> n"
    and post: "derives n (tl_after_gap True (clear_stack TlKey ;; pushes TlSrc (rev (take (Suc c) xs))))
      (tl_at (drop (Suc c) xs) [] [] key [] [] [] [] [] []) [] F"
  shows "derives n tl_def (tl_init xs) [] F"
proof (rule tl_def_label[OF len dec], rule window_derives)
  show "length (tl_init xs TlSrc) \<le> n" using len by simp
  have dis: "derives n (discard TlSrc (Suc c)) (tl_init xs) []
      (tl_at (drop (Suc c) xs) [] [] [] [] [] [] [] [] [])"
    using discard_take[of "Suc c" "tl_init xs" TlSrc n] w(1) len by (simp add: tl_at_src)
  have psh: "derives n (pushes TlKey (rev key)) (tl_at (drop (Suc c) xs) [] [] [] [] [] [] [] [] []) []
      (tl_at (drop (Suc c) xs) [] [] key [] [] [] [] [] [])"
    using pushes_derives[of "tl_at (drop (Suc c) xs) [] [] [] [] [] [] [] [] []" TlKey "rev key" n] key
    by (simp add: tl_at_key)
  have body: "tl_def_body key c (take (Suc c) xs) =
      (discard TlSrc (Suc c) ;; pushes TlKey (rev key) ;;
        tl_after_gap True (clear_stack TlKey ;; pushes TlSrc (rev (take (Suc c) xs))))"
    using w by (simp add: tl_def_body_def)
  show "derives n (tl_def_body key c (take (Suc c) (tl_init xs TlSrc))) (tl_init xs) [] F"
    unfolding tl_at_lanes body using derives_seq0[OF dis derives_seq0[OF psh post]] .
qed

lemma tl_restore_def:
  assumes "xs = w @ ys" "length xs \<le> n"
  shows "derives n (clear_stack TlKey ;; pushes TlSrc (rev w)) (tl_at ys [] [] key [] [] [] [] [] []) []
    (tl_init xs)"
proof -
  have clr: "derives n (clear_stack TlKey) (tl_at ys [] [] key [] [] [] [] [] []) []
      (tl_at ys [] [] [] [] [] [] [] [] [])"
    using clear_stack_derives[of n TlKey "tl_at ys [] [] key [] [] [] [] [] []"] by (simp add: tl_at_key)
  have psh: "derives n (pushes TlSrc (rev w)) (tl_at ys [] [] [] [] [] [] [] [] []) []
      (tl_init xs)"
    using pushes_derives[of "tl_at ys [] [] [] [] [] [] [] [] []" TlSrc "rev w" n] assms
    by (simp add: tl_at_src)
  show ?thesis by (rule derives_seq0[OF clr psh])
qed

end
