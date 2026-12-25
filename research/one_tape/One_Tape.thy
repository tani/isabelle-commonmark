theory One_Tape
  imports RTG.RTG LBT.LBT
begin

section \<open>A certified grammar deciding whether a word is a mirror\<close>

text \<open>The input alphabet is @{typ "bool option"}; @{term None} is a
  separator. A word is a mirror when it is a left word, one or more
  separators, and the reverse of the left word. The grammar uses three
  lanes: the input, a second stack holding the left word, and a flag stack
  recording a mismatch. It has multiplier three and one repetition level.\<close>

datatype sym = Sep | Bit bool

instance sym :: finite
proof
  show "finite (UNIV :: sym set)"
    by (rule finite_subset[of _ "insert Sep (Bit ` UNIV)"])
      (rule subsetI, case_tac x, simp_all)
qed

datatype lane = Left | Stack | Flag

instance lane :: finite
proof
  show "finite (UNIV :: lane set)"
    by (rule finite_subset[of _ "{Left, Stack, Flag}"], rule subsetI, case_tac x, simp_all)
qed

definition code :: "bool option \<Rightarrow> sym" where
  "code w = (case w of None \<Rightarrow> Sep | Some b \<Rightarrow> Bit b)"

definition mirror_ok :: "bool option list \<Rightarrow> bool" where
  "mirror_ok w \<longleftrightarrow> (\<exists>x g. w = map Some x @ replicate (Suc g) None @ map Some (rev x))"

definition mirror :: "bool option list \<Rightarrow> bool list" where
  "mirror w = [mirror_ok w]"

abbreviation flag :: "(lane,sym,bool) phrase" where
  "flag \<equiv> Store Flag (Bit True)"

abbreviation push_guard :: "(lane,sym) tops \<Rightarrow> bool" where
  "push_guard v \<equiv> (\<exists>b. v Left = Some (Bit b))"

abbreviation push_body :: "(lane,sym,bool) phrase" where
  "push_body \<equiv> Predict (\<lambda>v. case v Left of Some (Bit b) \<Rightarrow>
    Discard Left ;; Store Stack (Bit b) | _ \<Rightarrow> Silent)"

abbreviation compare_body :: "(lane,sym,bool) phrase" where
  "compare_body \<equiv> Predict (\<lambda>v. case v Left of
    Some Sep \<Rightarrow> Discard Left ;; flag
  | Some (Bit b) \<Rightarrow>
      (case v Stack of
        Some (Bit c) \<Rightarrow> Discard Left ;; Discard Stack ;; (if b = c then Silent else flag)
      | _ \<Rightarrow> Discard Left ;; flag)
  | None \<Rightarrow> Silent)"

abbreviation finish :: "(lane,sym,bool) phrase" where
  "finish \<equiv> Predict (\<lambda>v. case v Stack of
    None \<Rightarrow> (case v Flag of None \<Rightarrow> Yield True | Some _ \<Rightarrow> Yield False)
  | Some _ \<Rightarrow> Yield False)"

abbreviation sep_loop :: "(lane,sym,bool) phrase" where
  "sep_loop \<equiv> Repeat (Consume Left) (\<lambda>v. v Left = Some Sep) (Discard Left)"

abbreviation compare_loop :: "(lane,sym,bool) phrase" where
  "compare_loop \<equiv> Repeat (Consume Left) (\<lambda>v. v Left \<noteq> None) compare_body"

abbreviation sep_phrase :: "(lane,sym,bool) phrase" where
  "sep_phrase \<equiv> Predict (\<lambda>v. case v Left of
    Some Sep \<Rightarrow> Discard Left ;; sep_loop ;; compare_loop ;; finish
  | _ \<Rightarrow> Yield False)"

abbreviation mirror_phrase :: "(lane,sym,bool) phrase" where
  "mirror_phrase \<equiv> Repeat (Consume Left) push_guard push_body ;; sep_phrase"

definition mirror_grammar :: "(unit,lane,sym,bool option,bool) grammar" where
  "mirror_grammar = Grammar 3 Left code () [((), inline_rhs mirror_phrase)]"

lemma mirror_well_formed: "well_formed mirror_grammar"
  by (simp add: well_formed_def mirror_grammar_def scoped.simps code_def inj_def
      split: option.splits sym.splits)

lemma mirror_start: "start_phrase mirror_grammar = mirror_phrase"
  by (simp add: mirror_grammar_def)

lemma mirror_lane: "raw_lane mirror_grammar = Left"
  by (simp add: mirror_grammar_def)

lemma mirror_code: "raw_code mirror_grammar = code"
  by (simp add: mirror_grammar_def)

lemma mirror_input: "input_attributes mirror_grammar xs =
  (\<lambda>i. if i = Left then map code xs else [])"
  by (simp only: input_attributes_def mirror_lane mirror_code)

section \<open>Derivations of the mirror phrase\<close>

text \<open>The store is written as a triple of the three lanes. The bound on
  pushes is @{term B}. Every phase is proved separately; the peak never
  exceeds the input length plus one.\<close>

definition st :: "sym list \<Rightarrow> sym list \<Rightarrow> sym list \<Rightarrow> (lane,sym) store" where
  "st l s f = (\<lambda>i. case i of Left \<Rightarrow> l | Stack \<Rightarrow> s | Flag \<Rightarrow> f)"

lemma st_simps [simp]:
  "st l s f Left = l" "st l s f Stack = s" "st l s f Flag = f"
  by (simp_all add: st_def)

lemma mirror_st_update [simp]:
  "(st l s f)(Left := l') = st l' s f"
  "(st l s f)(Stack := s') = st l s' f"
  "(st l s f)(Flag := f') = st l s f'"
  by (auto simp: st_def fun_eq_iff split: lane.splits)

lemma mirror_st_peek [simp]:
  "peek (st (a # l) s f) Left = Some a"
  "peek (st [] s f) Left = None"
  "peek (st l (a # s) f) Stack = Some a"
  "peek (st l [] f) Stack = None"
  "peek (st l s (a # f)) Flag = Some a"
  "peek (st l s []) Flag = None"
  by (simp_all add: peek_def)

lemma toss_left:
  "derives B (Discard Left) (st (a # ls) ss fs) [] (st ls ss fs)"
proof -
  have "derives B (Discard Left) (st (a # ls) ss fs) []
      ((st (a # ls) ss fs)(Left := ls))"
    by (rule derives.toss) simp
  then show ?thesis by simp
qed

lemma toss_stack:
  "derives B (Discard Stack) (st ls (a # ss) fs) [] (st ls ss fs)"
proof -
  have "derives B (Discard Stack) (st ls (a # ss) fs) []
      ((st ls (a # ss) fs)(Stack := ss))"
    by (rule derives.toss) simp
  then show ?thesis by simp
qed

lemma put_stack:
  assumes "length ss < B"
  shows "derives B (Store Stack a) (st ls ss fs) [] (st ls (a # ss) fs)"
proof -
  have h: "length ((st ls ss fs) Stack) < B" using assms by simp
  have "derives B (Store Stack a) (st ls ss fs) []
      ((st ls ss fs)(Stack := a # (st ls ss fs) Stack))"
    by (rule derives.put[where n=B and s="st ls ss fs" and i=Stack and a=a, OF h])
  then show ?thesis by simp
qed

lemma put_flag:
  assumes "length fs < B"
  shows "derives B (Store Flag a) (st ls ss fs) [] (st ls ss (a # fs))"
proof -
  have h: "length ((st ls ss fs) Flag) < B" using assms by simp
  have "derives B (Store Flag a) (st ls ss fs) []
      ((st ls ss fs)(Flag := a # (st ls ss fs) Flag))"
    by (rule derives.put[where n=B and s="st ls ss fs" and i=Flag and a=a, OF h])
  then show ?thesis by simp
qed

lemma flag_step:
  assumes "length fs < B"
  shows "derives B flag (st l s fs) [] (st l s (Bit True # fs))"
  using assms by (rule put_flag)

lemma push_step:
  assumes "length ss < B"
  shows "derives B push_body (st (Bit b # ls) ss fs) [] (st ls (Bit b # ss) fs)"
proof -
  have toss: "derives B (Discard Left) (st (Bit b # ls) ss fs) [] (st ls ss fs)"
    by (rule toss_left)
  have put: "derives B (Store Stack (Bit b)) (st ls ss fs) [] (st ls (Bit b # ss) fs)"
    using assms by (rule put_stack)
  show ?thesis
  proof (rule derives.inspect[where s="st (Bit b # ls) ss fs"])
    show "derives B (case peek (st (Bit b # ls) ss fs) Left of Some (Bit b) \<Rightarrow>
      Discard Left ;; Store Stack (Bit b) | _ \<Rightarrow> Silent) (st (Bit b # ls) ss fs) []
      (st ls (Bit b # ss) fs)"
      by (simp add: peek_def, rule derives_seq0[OF toss put])
  qed
qed

lemma push_loop:
  assumes stop: "rest = [] \<or> (\<exists>r. rest = Sep # r)"
    and room: "length x + length ss < B"
  shows "derives B (Repeat (Consume Left) push_guard push_body)
    (st (map Bit x @ rest) ss fs) [] (st rest (map Bit (rev x) @ ss) fs)"
  using stop room
proof (induction x arbitrary: ss)
  case Nil
  have stop: "\<not> push_guard (peek (st rest ss fs))"
    using Nil.prems(1) by (auto split: list.splits)
  have "derives B (Repeat (Consume Left) push_guard push_body) (st rest ss fs) [] (st rest ss fs)"
    by (rule derives.stop) (rule stop)
  then show ?case by simp
next
  case (Cons b x)
  have room1: "length ss < B" using Cons.prems(2) by simp
  have room2: "length x + length (Bit b # ss) < B" using Cons.prems(2) by simp
  have body: "derives B push_body (st (Bit b # map Bit x @ rest) ss fs) []
      (st (map Bit x @ rest) (Bit b # ss) fs)"
    by (rule push_step[OF room1])
  have rest: "derives B (Repeat (Consume Left) push_guard push_body)
      (st (map Bit x @ rest) (Bit b # ss) fs) [] (st rest (map Bit (rev x) @ Bit b # ss) fs)"
    by (rule Cons.IH[OF Cons.prems(1) room2])
  have guard: "push_guard (peek (st (Bit b # map Bit x @ rest) ss fs))"
    by (simp)
  have dec: "push_guard (peek (st (map Bit x @ rest) (Bit b # ss) fs)) \<Longrightarrow>
      decreases (Consume Left) (st (Bit b # map Bit x @ rest) ss fs)
        (st (map Bit x @ rest) (Bit b # ss) fs)"
    by (simp add: decreases.simps)
  have h0: "derives B (Repeat (Consume Left) push_guard push_body)
      (st (Bit b # map Bit x @ rest) ss fs) ([] @ []) (st rest (map Bit (rev x) @ Bit b # ss) fs)"
  proof (rule derives.more[where R="Consume Left" and g=push_guard and a=push_body
        and s="st (Bit b # map Bit x @ rest) ss fs"
        and t="st (map Bit x @ rest) (Bit b # ss) fs"
        and u="[]" and v="[]"])
    show "push_guard (peek (st (Bit b # map Bit x @ rest) ss fs))" by (rule guard)
    show "derives B push_body (st (Bit b # map Bit x @ rest) ss fs) []
        (st (map Bit x @ rest) (Bit b # ss) fs)" by (rule body)
    show "derives B (Repeat (Consume Left) push_guard push_body)
        (st (map Bit x @ rest) (Bit b # ss) fs) [] (st rest (map Bit (rev x) @ Bit b # ss) fs)"
      by (rule rest)
    show "push_guard (peek (st (map Bit x @ rest) (Bit b # ss) fs)) \<Longrightarrow>
        decreases (Consume Left) (st (Bit b # map Bit x @ rest) ss fs)
          (st (map Bit x @ rest) (Bit b # ss) fs)"
      by (rule dec)
  qed
  have h: "derives B (Repeat (Consume Left) push_guard push_body)
      (st (Bit b # map Bit x @ rest) ss fs) [] (st rest (map Bit (rev x) @ Bit b # ss) fs)"
    using h0 by simp
  then show ?case by (simp add: rev.simps append_assoc)
qed

lemma sep_loop:
  assumes stop: "rest = [] \<or> (\<exists>b r. rest = Bit b # r)"
  shows "derives B sep_loop (st (replicate g Sep @ rest) ss fs) [] (st rest ss fs)"
  using stop
proof (induction g)
  case 0
  have stop: "\<not> (peek (st rest ss fs) Left = Some Sep)"
    using 0 by (auto simp: peek_def split: list.splits)
  have "derives B sep_loop (st rest ss fs) [] (st rest ss fs)"
    by (rule derives.stop) (rule stop)
  then show ?case by simp
next
  case (Suc g)
  have body: "derives B (Discard Left) (st (Sep # replicate g Sep @ rest) ss fs) []
      (st (replicate g Sep @ rest) ss fs)"
    by (rule toss_left)
  have rest: "derives B sep_loop (st (replicate g Sep @ rest) ss fs) [] (st rest ss fs)"
    using Suc.IH Suc.prems by simp
  have guard: "peek (st (Sep # replicate g Sep @ rest) ss fs) Left = Some Sep" by simp
  have dec: "peek (st (replicate g Sep @ rest) ss fs) Left = Some Sep \<Longrightarrow>
      decreases (Consume Left) (st (Sep # replicate g Sep @ rest) ss fs)
        (st (replicate g Sep @ rest) ss fs)"
    by (simp)
  have h0: "derives B sep_loop (st (Sep # replicate g Sep @ rest) ss fs) ([] @ []) (st rest ss fs)"
  proof (rule derives.more[where R="Consume Left" and g="\<lambda>v. v Left = Some Sep"
        and a="Discard Left" and s="st (Sep # replicate g Sep @ rest) ss fs"
        and t="st (replicate g Sep @ rest) ss fs" and u="[]" and v="[]"])
    show "peek (st (Sep # replicate g Sep @ rest) ss fs) Left = Some Sep" by simp
    show "derives B (Discard Left) (st (Sep # replicate g Sep @ rest) ss fs) []
        (st (replicate g Sep @ rest) ss fs)" by (rule body)
    show "derives B sep_loop (st (replicate g Sep @ rest) ss fs) [] (st rest ss fs)" by (rule rest)
    show "peek (st (replicate g Sep @ rest) ss fs) Left = Some Sep \<Longrightarrow>
        decreases (Consume Left) (st (Sep # replicate g Sep @ rest) ss fs)
          (st (replicate g Sep @ rest) ss fs)"
      by (rule dec)
  qed
  have h: "derives B sep_loop (st (Sep # replicate g Sep @ rest) ss fs) [] (st rest ss fs)"
    using h0 by simp
  then show ?case by simp
qed

lemma peek_test: "peek (st (Bit b # ls) [] fs) Left = Some (Bit b)" by simp

lemma compare_sep_step:
  assumes room: "length fs < B"
  shows "derives B compare_body (st (Sep # ls) ss fs) [] (st ls ss (Bit True # fs))"
proof -
  have toss: "derives B (Discard Left) (st (Sep # ls) ss fs) [] (st ls ss fs)"
    by (rule toss_left)
  have put: "derives B flag (st ls ss fs) [] (st ls ss (Bit True # fs))"
    by (rule flag_step[OF room])
  show ?thesis
  proof (rule derives.inspect[where s="st (Sep # ls) ss fs"])
    show "derives B (case peek (st (Sep # ls) ss fs) Left of Some Sep \<Rightarrow> Discard Left ;; flag
      | Some (Bit b) \<Rightarrow> (case peek (st (Sep # ls) ss fs) Stack of Some (Bit c) \<Rightarrow>
          Discard Left ;; Discard Stack ;; (if b = c then Silent else flag)
        | _ \<Rightarrow> Discard Left ;; flag)
      | None \<Rightarrow> Silent) (st (Sep # ls) ss fs) [] (st ls ss (Bit True # fs))"
      by (simp add: peek_def, rule derives_seq0[OF toss put])
  qed
qed

lemma compare_bit_step:
  assumes room: "length fs < B"
  shows "derives B compare_body (st (Bit b # ls) (Bit c # ss) fs) []
    (st ls ss (if b = c then fs else Bit True # fs))"
proof -
  have toss1: "derives B (Discard Left) (st (Bit b # ls) (Bit c # ss) fs) []
      (st ls (Bit c # ss) fs)"
    by (rule toss_left)
  have toss2: "derives B (Discard Stack) (st ls (Bit c # ss) fs) [] (st ls ss fs)"
    by (rule toss_stack)
  have tail: "derives B (if b = c then Silent else flag) (st ls ss fs) []
      (st ls ss (if b = c then fs else Bit True # fs))"
  proof (cases "b = c")
    case True
    then show ?thesis by (simp add: derives.skip)
  next
    case False
    then show ?thesis using room by (simp add: flag_step)
  qed
  have body: "derives B (Discard Left ;; Discard Stack ;; (if b = c then Silent else flag))
      (st (Bit b # ls) (Bit c # ss) fs) [] (st ls ss (if b = c then fs else Bit True # fs))"
    by (rule derives_seq0[OF toss1 derives_seq0[OF toss2 tail]])
  show ?thesis
  proof (rule derives.inspect[where s="st (Bit b # ls) (Bit c # ss) fs"])
    show "derives B (case peek (st (Bit b # ls) (Bit c # ss) fs) Left of Some Sep \<Rightarrow> Discard Left ;; flag
      | Some (Bit b0) \<Rightarrow> (case peek (st (Bit b # ls) (Bit c # ss) fs) Stack of Some (Bit c0) \<Rightarrow>
          Discard Left ;; Discard Stack ;; (if b0 = c0 then Silent else flag)
        | _ \<Rightarrow> Discard Left ;; flag)
      | None \<Rightarrow> Silent) (st (Bit b # ls) (Bit c # ss) fs) []
      (st ls ss (if b = c then fs else Bit True # fs))"
      using body by (simp add: peek_def)
  qed
qed


lemma compare_bit_match_step:
  assumes room: "length fs < B"
  shows "derives B compare_body (st (Bit b # ls) (Bit b # ss) fs) [] (st ls ss fs)"
proof -
  have h: "derives B compare_body (st (Bit b # ls) (Bit b # ss) fs) []
      (st ls ss (if b = b then fs else Bit True # fs))"
    using room by (rule compare_bit_step[where b=b and c=b and ls=ls and ss=ss and fs=fs])
  then show ?thesis by simp
qed

lemma compare_bit_mismatch_step:
  assumes ne: "b \<noteq> c" and room: "length fs < B"
  shows "derives B compare_body (st (Bit b # ls) (Bit c # ss) fs) [] (st ls ss (Bit True # fs))"
proof -
  have h: "derives B compare_body (st (Bit b # ls) (Bit c # ss) fs) []
      (st ls ss (if b = c then fs else Bit True # fs))"
    using room by (rule compare_bit_step[where b=b and c=c and ls=ls and ss=ss and fs=fs])
  then show ?thesis using ne by simp
qed

lemma compare_empty_stack_step:
  assumes room: "length fs < B"
  shows "derives B compare_body (st (Bit b # ls) [] fs) []
    (st ls [] (Bit True # fs))"
proof -
  have toss: "derives B (Discard Left) (st (Bit b # ls) [] fs) [] (st ls [] fs)"
    by (rule toss_left)
  have put: "derives B flag (st ls [] fs) [] (st ls [] (Bit True # fs))"
    by (rule flag_step[OF room])
  have body: "derives B (Discard Left ;; flag) (st (Bit b # ls) [] fs) [] (st ls [] (Bit True # fs))"
    by (rule derives_seq0[OF toss put])
  show ?thesis
  proof (rule derives.inspect[where s="st (Bit b # ls) [] fs"])
    show "derives B (case peek (st (Bit b # ls) [] fs) Left of Some Sep \<Rightarrow> Discard Left ;; flag
      | Some (Bit b0) \<Rightarrow> (case peek (st (Bit b # ls) [] fs) Stack of Some (Bit c0) \<Rightarrow>
          Discard Left ;; Discard Stack ;; (if b0 = c0 then Silent else flag)
        | _ \<Rightarrow> Discard Left ;; flag)
      | None \<Rightarrow> Silent) (st (Bit b # ls) [] fs) [] (st ls [] (Bit True # fs))"
      using body by (simp add: peek_def)
  qed
qed


lemma compare_loop_step:
  assumes body: "derives B compare_body (st (a # rest) ss fs) [] (st rest ss' fs')"
    and rest: "derives B compare_loop (st rest ss' fs') [] t"
  shows "derives B compare_loop (st (a # rest) ss fs) [] t"
proof -
  have guard: "peek (st (a # rest) ss fs) Left \<noteq> None" by simp
  have dec: "peek (st rest ss' fs') Left \<noteq> None \<Longrightarrow>
      decreases (Consume Left) (st (a # rest) ss fs) (st rest ss' fs')"
    by (simp add: decreases.simps)
  have h0: "derives B compare_loop (st (a # rest) ss fs) ([] @ []) t"
  proof (rule derives.more[where R="Consume Left" and g="\<lambda>v. v Left \<noteq> None"
        and a=compare_body and s="st (a # rest) ss fs" and t="st rest ss' fs'"
        and u="[]" and v="[]"])
    show "peek (st (a # rest) ss fs) Left \<noteq> None" by (rule guard)
    show "derives B compare_body (st (a # rest) ss fs) [] (st rest ss' fs')" by (rule body)
    show "derives B compare_loop (st rest ss' fs') [] t" by (rule rest)
    show "peek (st rest ss' fs') Left \<noteq> None \<Longrightarrow>
        decreases (Consume Left) (st (a # rest) ss fs) (st rest ss' fs')" by (rule dec)
  qed
  then show ?thesis by simp
qed

lemma compare_loop_accept:
  assumes room: "length s < B"
  shows "derives B compare_loop (st (map Bit s) (map Bit s) []) [] (st [] [] [])"
  using room
proof (induction s)
  case Nil
  have stop: "\<not> (peek (st [] [] []) Left \<noteq> None)" by (simp add: peek_def)
  have "derives B compare_loop (st [] [] []) [] (st [] [] [])"
    by (rule derives.stop) (rule stop)
  then show ?case by simp
next
  case (Cons b s)
  have room1: "length [] < B" using Cons.prems by simp
  have room2: "length s < B" using Cons.prems by simp
  have body: "derives B compare_body (st (Bit b # map Bit s) (Bit b # map Bit s) []) []
      (st (map Bit s) (map Bit s) [])"
    by (rule compare_bit_match_step[where b=b and ls="map Bit s" and ss="map Bit s" and fs="[]", OF room1])
  have rest: "derives B compare_loop (st (map Bit s) (map Bit s) []) [] (st [] [] [])"
    by (rule Cons.IH[OF room2])
  have step: "derives B compare_loop (st (Bit b # map Bit s) (Bit b # map Bit s) []) []
      (st [] [] [])"
    by (rule compare_loop_step[OF body rest])
  then show ?case by simp
qed

lemma finish_true:
  "derives B finish (st [] [] []) [True] (st [] [] [])"
proof (rule derives.inspect[where s="st [] [] []"])
  show "derives B (case peek (st [] [] []) Stack of None \<Rightarrow>
      (case peek (st [] [] []) Flag of None \<Rightarrow> Yield True | Some _ \<Rightarrow> Yield False)
    | Some _ \<Rightarrow> Yield False) (st [] [] []) [True] (st [] [] [])"
    by (simp add: peek_def derives.send)
qed

lemma finish_reject:
  assumes bad: "f \<noteq> [] \<or> l \<noteq> []"
  shows "derives B finish (st x l f) [False] (st x l f)"
proof (rule derives.inspect[where s="st x l f"])
  show "derives B (case peek (st x l f) Stack of None \<Rightarrow>
      (case peek (st x l f) Flag of None \<Rightarrow> Yield True | Some _ \<Rightarrow> Yield False)
    | Some _ \<Rightarrow> Yield False) (st x l f) [False] (st x l f)"
    using bad by (cases l; cases f; simp add: peek_def derives.send)
qed

lemma compare_accept:
  assumes room: "length s < B"
  shows "\<exists>t. derives B (compare_loop ;; finish) (st (map Bit s) (map Bit s) []) [True] t"
proof -
  have loop: "derives B compare_loop (st (map Bit s) (map Bit s) []) [] (st [] [] [])"
    by (rule compare_loop_accept[OF room])
  have fin: "derives B finish (st [] [] []) [True] (st [] [] [])" by (rule finish_true)
  have "derives B (compare_loop ;; finish) (st (map Bit s) (map Bit s) []) [True] (st [] [] [])"
    by (rule derives_seq0[OF loop fin])
  then show ?thesis by blast
qed

lemma compare_loop_flag:
  assumes room: "length fresh + length tail < B"
    and ne: "fresh \<noteq> []"
  shows "\<exists>t. derives B compare_loop (st tail (map Bit s) fresh) [] t \<and> t Flag \<noteq> []"
  using room ne
proof (induction tail arbitrary: s fresh)
  case Nil
  have stop: "\<not> (peek (st [] (map Bit s) fresh) Left \<noteq> None)" by (simp add: peek_def)
  have d: "derives B compare_loop (st [] (map Bit s) fresh) [] (st [] (map Bit s) fresh)"
    by (rule derives.stop) (rule stop)
  show ?case
  proof (intro exI[of _ "st [] (map Bit s) fresh"] conjI)
    show "derives B compare_loop (st [] (map Bit s) fresh) [] (st [] (map Bit s) fresh)" by (rule d)
    show "st [] (map Bit s) fresh Flag \<noteq> []" using Nil.prems(2) by simp
  qed
next
  case (Cons a tail)
  have room: "length fresh + length (a # tail) < B" by (rule Cons.prems(1))
  have ne: "fresh \<noteq> []" by (rule Cons.prems(2))
  have room0: "length fresh < B" using room by simp
  show ?case
  proof (cases a)
    case Sep
    note ae = this
    have body: "derives B compare_body (st (Sep # tail) (map Bit s) fresh) []
        (st tail (map Bit s) (Bit True # fresh))"
      by (rule compare_sep_step[OF room0])
    have room1: "length (Bit True # fresh) + length tail < B" using room by simp
    have ne1: "Bit True # fresh \<noteq> []" by simp
    obtain t where t: "derives B compare_loop (st tail (map Bit s) (Bit True # fresh)) [] t"
      "t Flag \<noteq> []"
      using Cons.IH[OF room1 ne1] by blast
    have d: "derives B compare_loop (st (Sep # tail) (map Bit s) fresh) [] t"
      by (rule compare_loop_step[OF body t(1)])
    have da: "derives B compare_loop (st (a # tail) (map Bit s) fresh) [] t"
      using ae d by (simp add: ae)
    show ?thesis
    proof (intro exI[of _ t] conjI)
      show "derives B compare_loop (st (a # tail) (map Bit s) fresh) [] t" by (rule da)
      show "t Flag \<noteq> []" by (rule t(2))
    qed
  next
    case (Bit b)
    note ae = this
    show ?thesis
    proof (cases s)
      case Nil
      note se = this
      have body: "derives B compare_body (st (Bit b # tail) [] fresh) []
          (st tail [] (Bit True # fresh))"
        by (rule compare_empty_stack_step[OF room0])
      have room1: "length (Bit True # fresh) + length tail < B" using room by simp
      have ne1: "Bit True # fresh \<noteq> []" by simp
      obtain t where t: "derives B compare_loop (st tail [] (Bit True # fresh)) [] t"
        "t Flag \<noteq> []"
        using Cons.IH[OF room1 ne1, where s="[]", simplified] by auto
      have d: "derives B compare_loop (st (Bit b # tail) [] fresh) [] t"
        by (rule compare_loop_step[OF body t(1)])
      have da: "derives B compare_loop (st (a # tail) (map Bit s) fresh) [] t"
        using ae se d by (simp add: ae se)
      show ?thesis
      proof (intro exI[of _ t] conjI)
        show "derives B compare_loop (st (a # tail) (map Bit s) fresh) [] t" by (rule da)
        show "t Flag \<noteq> []" by (rule t(2))
      qed
    next
      case (Cons c s')
      note se = this
      have body: "derives B compare_body (st (Bit b # tail) (Bit c # map Bit s') fresh) []
          (st tail (map Bit s') (if b = c then fresh else Bit True # fresh))"
        using room0 by (rule compare_bit_step[where b=b and c=c and ls=tail and ss="map Bit s'" and fs=fresh])
      let ?fresh = "if b = c then fresh else Bit True # fresh"
      have room1: "length ?fresh + length tail < B" using room by simp
      have ne1: "?fresh \<noteq> []" using ne by simp
      obtain t where t: "derives B compare_loop (st tail (map Bit s') ?fresh) [] t"
        "t Flag \<noteq> []"
        using Cons.IH[OF room1 ne1, where s=s'] by blast
      have d: "derives B compare_loop (st (Bit b # tail) (Bit c # map Bit s') fresh) [] t"
        by (rule compare_loop_step[OF body t(1)])
      have da: "derives B compare_loop (st (a # tail) (map Bit s) fresh) [] t"
        using ae se d by (simp add: ae se)
      show ?thesis
      proof (intro exI[of _ t] conjI)
        show "derives B compare_loop (st (a # tail) (map Bit s) fresh) [] t" by (rule da)
        show "t Flag \<noteq> []" by (rule t(2))
      qed
    qed
  qed
qed

lemma store_st: "x = st (x Left) (x Stack) (x Flag)"
  by (auto simp: st_def fun_eq_iff split: lane.splits)

lemma compare_flag_false:
  assumes ne: "fresh \<noteq> []" and room: "length fresh + length tail < B"
  shows "\<exists>t. derives B (compare_loop ;; finish) (st tail (map Bit s) fresh) [False] t"
proof -
  obtain u where u: "derives B compare_loop (st tail (map Bit s) fresh) [] u"
    "u Flag \<noteq> []"
    using compare_loop_flag[OF room ne] by blast
  have fin0: "derives B finish (st (u Left) (u Stack) (u Flag)) [False] (st (u Left) (u Stack) (u Flag))"
    using u(2) by (auto intro: finish_reject)
  have fin: "derives B finish u [False] u"
    by (metis fin0 store_st)
  have "derives B (compare_loop ;; finish) (st tail (map Bit s) fresh) [False] u"
    by (rule derives_seq0[OF u(1) fin])
  then show ?thesis by blast
qed

lemma compare_loop_reject:
  assumes neq: "tail \<noteq> map Bit s" and room: "length tail < B"
  shows "\<exists>t. derives B compare_loop (st tail (map Bit s) []) [] t \<and> (t Flag \<noteq> [] \<or> t Stack \<noteq> [])"
  using neq room
proof (induction tail arbitrary: s)
  case Nil
  have neq: "[] \<noteq> map Bit s" by (rule Nil.prems(1))
  have sne: "s \<noteq> []" using neq by simp
  obtain c s' where se: "s = c # s'" using sne by (cases s) auto
  have stop: "\<not> (peek (st [] (map Bit s) []) Left \<noteq> None)" by (simp add: peek_def)
  have d: "derives B compare_loop (st [] (map Bit s) []) [] (st [] (map Bit s) [])"
    by (rule derives.stop) (rule stop)
  have stack: "st [] (map Bit s) [] Stack \<noteq> []" using se by simp
  show ?case
  proof (intro exI[of _ "st [] (map Bit s) []"] conjI)
    show "derives B compare_loop (st [] (map Bit s) []) [] (st [] (map Bit s) [])" by (rule d)
    show "st [] (map Bit s) [] Flag \<noteq> [] \<or> st [] (map Bit s) [] Stack \<noteq> []"
      using stack by blast
  qed
next
  case (Cons a tail)
  have neq: "a # tail \<noteq> map Bit s" by (rule Cons.prems(1))
  have room: "length (a # tail) < B" by (rule Cons.prems(2))
  have room0: "length ([]::sym list) < B" using room by simp
  show ?case
  proof (cases a)
    case Sep
    note ae = this
    have body: "derives B compare_body (st (Sep # tail) (map Bit s) []) []
        (st tail (map Bit s) (Bit True # []))"
      by (rule compare_sep_step[OF room0])
    have room1: "length (Bit True # ([]::sym list)) + length tail < B" using room by simp
    have ne1: "Bit True # ([]::sym list) \<noteq> []" by simp
    obtain u where u: "derives B compare_loop (st tail (map Bit s) (Bit True # [])) [] u"
      "u Flag \<noteq> []"
      using compare_loop_flag[OF room1 ne1, of s] by blast
    have d: "derives B compare_loop (st (Sep # tail) (map Bit s) []) [] u"
      by (rule compare_loop_step[OF body u(1)])
    have da: "derives B compare_loop (st (a # tail) (map Bit s) []) [] u"
      using ae d by (simp add: ae)
    show ?thesis
    proof (intro exI[of _ u] conjI)
      show "derives B compare_loop (st (a # tail) (map Bit s) []) [] u" by (rule da)
      show "u Flag \<noteq> [] \<or> u Stack \<noteq> []" using u(2) by blast
    qed
  next
    case (Bit b)
    note ae = this
    show ?thesis
    proof (cases s)
      case Nil
      note se = this
      have body: "derives B compare_body (st (Bit b # tail) [] []) []
          (st tail [] (Bit True # []))"
        by (rule compare_empty_stack_step[OF room0])
      have room1: "length (Bit True # ([]::sym list)) + length tail < B" using room by simp
      have ne1: "Bit True # ([]::sym list) \<noteq> []" by simp
      obtain u where u: "derives B compare_loop (st tail [] (Bit True # [])) [] u"
        "u Flag \<noteq> []"
        using compare_loop_flag[OF room1 ne1, of "[]", simplified] by auto
      have d: "derives B compare_loop (st (Bit b # tail) [] []) [] u"
        by (rule compare_loop_step[OF body u(1)])
      have da: "derives B compare_loop (st (a # tail) (map Bit s) []) [] u"
        using ae se d by (simp add: ae se)
      show ?thesis
      proof (intro exI[of _ u] conjI)
        show "derives B compare_loop (st (a # tail) (map Bit s) []) [] u" by (rule da)
        show "u Flag \<noteq> [] \<or> u Stack \<noteq> []" using u(2) by blast
      qed
    next
      case (Cons c s')
      note se = this
      show ?thesis
      proof (cases "b = c")
        case True
        note beq = this
        have body: "derives B compare_body (st (Bit b # tail) (Bit b # map Bit s') []) []
            (st tail (map Bit s') [])"
          using room0 by (rule compare_bit_match_step[where b=b and ls=tail and ss="map Bit s'" and fs="[]"])
        have neq': "tail \<noteq> map Bit s'" using neq ae se True by simp
        have room1: "length tail < B" using room by simp
        obtain t where t: "derives B compare_loop (st tail (map Bit s') []) [] t"
          "t Flag \<noteq> [] \<or> t Stack \<noteq> []"
          using Cons.IH[OF neq' room1] by blast
        have d: "derives B compare_loop (st (Bit b # tail) (Bit b # map Bit s') []) [] t"
          by (rule compare_loop_step[OF body t(1)])
        have da: "derives B compare_loop (st (a # tail) (map Bit s) []) [] t"
          using ae se beq d by (simp add: ae se beq)
        show ?thesis
        proof (intro exI[of _ t] conjI)
          show "derives B compare_loop (st (a # tail) (map Bit s) []) [] t" by (rule da)
          show "t Flag \<noteq> [] \<or> t Stack \<noteq> []" using t(2) by blast
        qed
      next
        case False
                have body: "derives B compare_body (st (Bit b # tail) (Bit c # map Bit s') []) []
            (st tail (map Bit s') (Bit True # []))"
          using False room0 by (rule compare_bit_mismatch_step[where b=b and c=c and ls=tail and ss="map Bit s'" and fs="[]"])
        have room1: "length (Bit True # ([]::sym list)) + length tail < B" using room by simp
        have ne1: "Bit True # ([]::sym list) \<noteq> []" by simp
        obtain u where u: "derives B compare_loop (st tail (map Bit s') (Bit True # [])) [] u"
          "u Flag \<noteq> []"
          using compare_loop_flag[OF room1 ne1, of s'] by blast
        have d: "derives B compare_loop (st (Bit b # tail) (Bit c # map Bit s') []) [] u"
          by (rule compare_loop_step[OF body u(1)])
        have da: "derives B compare_loop (st (a # tail) (map Bit s) []) [] u"
          using ae se d by (simp add: ae se)
        show ?thesis
        proof (intro exI[of _ u] conjI)
          show "derives B compare_loop (st (a # tail) (map Bit s) []) [] u" by (rule da)
          show "u Flag \<noteq> [] \<or> u Stack \<noteq> []" using u(2) by blast
        qed
      qed
    qed
  qed
qed

lemma compare_reject:
  assumes neq: "tail \<noteq> map Bit s" and room: "length tail < B"
  shows "\<exists>t. derives B (compare_loop ;; finish) (st tail (map Bit s) []) [False] t"
proof -
  obtain u where u: "derives B compare_loop (st tail (map Bit s) []) [] u"
    "u Flag \<noteq> [] \<or> u Stack \<noteq> []"
    using compare_loop_reject[OF assms] by blast
  have fin0: "derives B finish (st (u Left) (u Stack) (u Flag)) [False] (st (u Left) (u Stack) (u Flag))"
    using u(2) by (auto intro: finish_reject)
  have fin: "derives B finish u [False] u"
    by (metis fin0 store_st)
  have "derives B (compare_loop ;; finish) (st tail (map Bit s) []) [False] u"
    by (rule derives_seq0[OF u(1) fin])
  then show ?thesis by blast
qed

lemma sep_phrase_none:
  assumes shape: "l = [] \<or> (\<exists>b r. l = Bit b # r)"
  shows "derives B sep_phrase (st l ss fs) [False] (st l ss fs)"
proof (rule derives.inspect[where s="st l ss fs"])
  show "derives B (case peek (st l ss fs) Left of
      Some Sep \<Rightarrow> Discard Left ;; sep_loop ;; compare_loop ;; finish
    | _ \<Rightarrow> Yield False) (st l ss fs) [False] (st l ss fs)"
  proof (cases l)
    case Nil
    then show ?thesis by (simp add: peek_def derives.send)
  next
    case (Cons a l')
    then obtain b r where "a = Bit b" and "l' = r"
      using shape by (cases a) auto
    with Cons show ?thesis by (simp add: peek_def derives.send)
  qed
qed

lemma sep_phrase_some:
  fixes g :: nat and tl :: "sym list" and x :: "bool list"
  assumes gpos: "0 < g" and shape: "tl = [] \<or> (\<exists>b r. tl = Bit b # r)"
    and room: "length tl < B"
  shows "\<exists>t. derives B sep_phrase (st (replicate g Sep @ tl) (map Bit (rev x)) [])
    [tl = map Bit (rev x)] t"
proof -
  obtain g' where g: "g = Suc g'" using gpos by (cases g) auto
  have toss: "derives B (Discard Left) (st (Sep # replicate g' Sep @ tl) (map Bit (rev x)) []) []
      (st (replicate g' Sep @ tl) (map Bit (rev x)) [])"
    by (rule toss_left)
  have sep: "derives B sep_loop (st (replicate g' Sep @ tl) (map Bit (rev x)) []) []
      (st tl (map Bit (rev x)) [])"
    by (rule sep_loop[OF shape])
  have comp: "\<exists>t. derives B (compare_loop ;; finish) (st tl (map Bit (rev x)) [])
      [tl = map Bit (rev x)] t"
  proof (cases "tl = map Bit (rev x)")
    case True
    note eq = this
    have len: "length (rev x) < B" using room eq by simp
    obtain td where td: "derives B (compare_loop ;; finish) (st (map Bit (rev x)) (map Bit (rev x)) []) [True] td"
      using compare_accept[OF len] by blast
    show ?thesis
    proof (intro exI[of _ td])
      show "derives B (compare_loop ;; finish) (st tl (map Bit (rev x)) []) [tl = map Bit (rev x)] td"
        using td by (simp add: eq)
    qed
  next
    case False
    note eq = this
    obtain td where td: "derives B (compare_loop ;; finish) (st tl (map Bit (rev x)) []) [False] td"
      using compare_reject[OF eq room] by blast
    show ?thesis
    proof (intro exI[of _ td])
      show "derives B (compare_loop ;; finish) (st tl (map Bit (rev x)) []) [tl = map Bit (rev x)] td"
        using td by (simp add: eq)
    qed
  qed
  obtain t where t: "derives B (compare_loop ;; finish) (st tl (map Bit (rev x)) []) [tl = map Bit (rev x)] t"
    using comp by blast
  have tail: "derives B (sep_loop ;; (compare_loop ;; finish)) (st (replicate g' Sep @ tl) (map Bit (rev x)) [])
      [tl = map Bit (rev x)] t"
    by (rule derives_seq0[OF sep t])
  have whole: "derives B (Discard Left ;; sep_loop ;; compare_loop ;; finish)
      (st (Sep # replicate g' Sep @ tl) (map Bit (rev x)) []) [tl = map Bit (rev x)] t"
    by (rule derives_seq0[OF toss tail])
  have body: "derives B sep_phrase (st (Sep # replicate g' Sep @ tl) (map Bit (rev x)) [])
      [tl = map Bit (rev x)] t"
  proof (rule derives.inspect[where s="st (Sep # replicate g' Sep @ tl) (map Bit (rev x)) []"])
    show "derives B (case peek (st (Sep # replicate g' Sep @ tl) (map Bit (rev x)) []) Left of
        Some Sep \<Rightarrow> Discard Left ;; sep_loop ;; compare_loop ;; finish
      | _ \<Rightarrow> Yield False) (st (Sep # replicate g' Sep @ tl) (map Bit (rev x)) [])
      [tl = map Bit (rev x)] t"
      using whole by (simp add: peek_def)
  qed
  show ?thesis
  proof (intro exI[of _ t])
    show "derives B sep_phrase (st (replicate g Sep @ tl) (map Bit (rev x)) [])
        [tl = map Bit (rev x)] t"
    proof -
      have h1: "derives B sep_phrase (st (Sep # replicate g' Sep @ tl) (map Bit (rev x)) [])
          [tl = map Bit (rev x)] t" by (rule body)
      show ?thesis using g h1 by (simp add: g replicate_Suc)
    qed
  qed
qed


section \<open>Recognising the mirror language\<close>

fun lead :: "bool option list \<Rightarrow> bool list" where
  "lead [] = []"
| "lead (Some b # w) = b # lead w"
| "lead (None # w) = []"

definition rest_of :: "bool option list \<Rightarrow> bool option list" where
  "rest_of w = dropWhile (\<lambda>z. z \<noteq> None) w"

definition seps_of :: "bool option list \<Rightarrow> bool option list" where
  "seps_of w = takeWhile (\<lambda>z. z = None) (rest_of w)"

definition tail_of :: "bool option list \<Rightarrow> bool option list" where
  "tail_of w = dropWhile (\<lambda>z. z = None) (rest_of w)"

lemma length_lead_le: "length (lead w) \<le> length w"
proof (induction w)
  case Nil show ?case by simp
next
  case (Cons a w)
  show ?case by (cases a) (simp_all add: Cons.IH)
qed

lemma length_dropWhile_le: "length (dropWhile P xs) \<le> length xs"
  by (induction xs) (auto split: if_splits)

lemma length_rest_of_le: "length (rest_of w) \<le> length w"
  using length_dropWhile_le[of "\<lambda>z. z \<noteq> None" w] by (simp add: rest_of_def)

lemma length_tail_of_le: "length (tail_of w) \<le> length w"
  using length_dropWhile_le[of "\<lambda>z. z = None" "rest_of w"] length_rest_of_le[of w]
  by (simp add: tail_of_def; linarith)

lemma word_split: "w = map Some (lead w) @ rest_of w"
  by (induction w) (auto simp: rest_of_def split: option.splits)

lemma dropWhile_non_none_head:
  assumes "dropWhile (\<lambda>z. z \<noteq> None) w = a # z"
  shows "a = None"
  using assms
proof (induction w arbitrary: a z)
  case Nil
  then show ?case by simp
next
  case (Cons x w)
  show ?case
  proof (cases x)
    case None
    with Cons.prems show ?thesis by simp
  next
    case (Some b)
    with Cons.prems have "dropWhile (\<lambda>z. z \<noteq> None) w = a # z" by simp
    then show ?thesis using Cons.IH by blast
  qed
qed

lemma rest_nil_or_none: "rest_of w = [] \<or> (\<exists>z. rest_of w = None # z)"
proof (cases "rest_of w")
  case Nil then show ?thesis by simp
next
  case (Cons a z)
  have "a = None"
    by (rule dropWhile_non_none_head[of w a z]) (use Cons in \<open>simp add: rest_of_def\<close>)
  with Cons show ?thesis by simp
qed

lemma dropWhile_non_none_head':
  assumes "dropWhile (\<lambda>z. z = None) w = u # v"
  shows "u \<noteq> None"
  using assms
  by (induction w arbitrary: u v) (auto split: option.splits if_splits)

lemma tail_nil_or_some: "tail_of w = [] \<or> (\<exists>b r. tail_of w = Some b # r)"
proof (cases "tail_of w")
  case Nil then show ?thesis by simp
next
  case (Cons a z)
  have "a \<noteq> None"
    by (rule dropWhile_non_none_head'[of "rest_of w" a z])
      (use Cons in \<open>simp add: tail_of_def\<close>)
  then obtain b where a: "a = Some b" by (cases a) auto
  with Cons show ?thesis by blast
qed

lemma takeWhile_none_replicate:
  "takeWhile (\<lambda>z. z = None) xs = replicate (length (takeWhile (\<lambda>z. z = None) xs)) None"
proof (induction xs)
  case Nil show ?case by simp
next
  case (Cons a xs)
  show ?case
  proof (cases a)
    case None
    have h: "takeWhile (\<lambda>z. z = None) xs =
        replicate (length (takeWhile (\<lambda>z. z = None) xs)) None"
      by (rule Cons.IH)
    show ?thesis using None by (simp, subst h, simp)
  next
    case (Some b)
    then show ?thesis by simp
  qed
qed

lemma takeWhile_dropWhile_append:
  "takeWhile P xs @ dropWhile P xs = xs"
  by (induction xs) (auto split: if_splits)

lemma rest_decomp: "rest_of w = replicate (length (seps_of w)) None @ tail_of w"
proof -
  have "seps_of w @ tail_of w = rest_of w"
    by (simp add: seps_of_def tail_of_def takeWhile_dropWhile_append)
  moreover have "seps_of w = replicate (length (seps_of w)) None"
  proof -
    have h: "takeWhile (\<lambda>z. z = None) (rest_of w) =
        replicate (length (takeWhile (\<lambda>z. z = None) (rest_of w))) None"
      by (rule takeWhile_none_replicate)
    show ?thesis using h unfolding seps_of_def by assumption
  qed
  ultimately show ?thesis by simp
qed

lemma lead_map_some_none: "lead (map Some x @ None # z) = x"
  by (induction x) simp_all

lemma dropWhile_map_some:
  "dropWhile (\<lambda>z. z \<noteq> None) (map Some x @ z) = dropWhile (\<lambda>z. z \<noteq> None) z"
  by (induction x) simp_all

lemma dropWhile_none_rep:
  "dropWhile (\<lambda>z. z = None) (replicate n None @ z) = dropWhile (\<lambda>z. z = None) z"
  by (induction n) simp_all

lemma takeWhile_none_rep:
  "takeWhile (\<lambda>z. z = None) (replicate n None @ z) =
    replicate n None @ takeWhile (\<lambda>z. z = None) z"
  by (induction n) simp_all

lemma dropWhile_none_map_some:
  "dropWhile (\<lambda>z. z = None) (map Some y) = map Some y"
  by (induction y) simp_all

lemma takeWhile_none_map_some:
  "takeWhile (\<lambda>z. z = None) (map Some y) = []"
  by (induction y) simp_all

lemma dropWhile_nonnone_replicate_none:
  "dropWhile (\<lambda>z. z \<noteq> None) (replicate (Suc n) None @ z) =
    replicate (Suc n) None @ z"
  by simp

lemma rest_of_mirror_word:
  assumes "w = map Some x @ replicate (Suc g) None @ map Some (rev x)"
  shows "rest_of w = replicate (Suc g) None @ map Some (rev x)"
proof -
  let ?u = "map Some x @ replicate (Suc g) None @ map Some (rev x)"
  have h1: "rest_of ?u = dropWhile (\<lambda>z. z \<noteq> None) (replicate (Suc g) None @ map Some (rev x))"
    unfolding rest_of_def by (rule dropWhile_map_some)
  have h2: "dropWhile (\<lambda>z. z \<noteq> None) (replicate (Suc g) None @ map Some (rev x)) =
      replicate (Suc g) None @ map Some (rev x)"
    by (rule dropWhile_nonnone_replicate_none)
  have h: "rest_of ?u = replicate (Suc g) None @ map Some (rev x)"
    using h1 h2 by (metis)
  show ?thesis using assms h by (metis)
qed

lemma mirror_ok_split:
  "mirror_ok w \<longleftrightarrow> rest_of w \<noteq> [] \<and> tail_of w = map Some (rev (lead w))"
proof
  assume "mirror_ok w"
  then obtain x g where w: "w = map Some x @ replicate (Suc g) None @ map Some (rev x)"
    by (auto simp: mirror_ok_def)
  have lead: "lead w = x"
    using w by (simp add: lead_map_some_none append_assoc)
  have rest: "rest_of w = replicate (Suc g) None @ map Some (rev x)"
    by (rule rest_of_mirror_word[OF w])
  have seps: "seps_of w = replicate (Suc g) None"
    using rest by (simp add: seps_of_def takeWhile_none_rep takeWhile_none_map_some)
  have tail: "tail_of w = map Some (rev x)"
    using rest by (simp add: tail_of_def dropWhile_none_rep dropWhile_none_map_some)
  show "rest_of w \<noteq> [] \<and> tail_of w = map Some (rev (lead w))"
    using rest lead tail by simp
next
  assume h: "rest_of w \<noteq> [] \<and> tail_of w = map Some (rev (lead w))"
  have rne: "rest_of w \<noteq> []" and tail: "tail_of w = map Some (rev (lead w))"
    using h by simp_all
  obtain z where rest: "rest_of w = None # z" using rne rest_nil_or_none by blast
  have seps: "seps_of w = None # takeWhile (\<lambda>z. z = None) z"
    using rest by (simp add: seps_of_def)
  have gpos: "0 < length (seps_of w)" using seps by simp
  have decomp: "rest_of w = replicate (length (seps_of w)) None @ tail_of w"
    by (rule rest_decomp)
  have wsplit: "w = map Some (lead w) @ rest_of w" by (rule word_split)
  let ?g = "length (seps_of w) - 1"
  have "length (seps_of w) = Suc ?g" using gpos by simp
  then have rep: "replicate (length (seps_of w)) None = replicate (Suc ?g) None" by simp
  let ?x = "lead w"
  have w1: "w = map Some ?x @ (replicate (length (seps_of w)) None @ tail_of w)"
    using wsplit decomp by (simp add: append_assoc)
  have w2: "map Some ?x @ (replicate (length (seps_of w)) None @ tail_of w) =
      map Some ?x @ (replicate (Suc ?g) None @ map Some (rev ?x))"
    using rep tail by simp
  have w3: "map Some ?x @ (replicate (Suc ?g) None @ map Some (rev ?x)) =
      map Some ?x @ replicate (Suc ?g) None @ map Some (rev ?x)"
    by (simp only: append_assoc)
  show "mirror_ok w"
    unfolding mirror_ok_def
  proof (intro exI[of _ ?x] exI[of _ ?g] conjI)
    show "w = map Some ?x @ replicate (Suc ?g) None @ map Some (rev ?x)"
      using w1 w2 w3 by simp
  qed
qed

lemma map_code_map_some [simp]: "map code (map Some x) = map Bit x"
  by (simp add: code_def)

lemma map_code_replicate_none [simp]: "map code (replicate n None) = replicate n Sep"
  by (induction n) (simp_all add: code_def)

lemma map_code_eq_iff: "map code a = map code b \<longleftrightarrow> a = b"
proof (induction a arbitrary: b)
  case Nil
  then show ?case by (cases b) auto
next
  case (Cons x a)
  show ?case
  proof (cases b)
    case Nil
    then show ?thesis using Cons.IH by (cases x) (auto simp: code_def)
  next
    case (Cons y b')
    then show ?thesis using Cons.IH by (cases x; cases y) (auto simp: code_def)
  qed
qed

lemma mirror_input_st:
  "input_attributes mirror_grammar w = st (map code w) [] []"
  by (auto simp: mirror_input st_def fun_eq_iff split: lane.splits)

lemma mirror_semantics:
  "\<exists>t k. meaning mirror_grammar (input_attributes mirror_grammar w) (mirror w) t k \<and>
     k \<le> Suc (length w)"
proof -
  let ?B = "Suc (length w)"
  let ?x = "lead w"
  let ?rest = "rest_of w"
  let ?g = "length (seps_of w)"
  let ?tl = "tail_of w"
  have wsplit: "w = map Some ?x @ ?rest" by (rule word_split)
  have decomp: "?rest = replicate ?g None @ ?tl" by (rule rest_decomp)
  have stop: "map code ?rest = [] \<or> (\<exists>r. map code ?rest = Sep # r)"
  proof (cases "?rest = []")
    case True then show ?thesis by simp
  next
    case False
    then obtain z where "?rest = None # z" using rest_nil_or_none by blast
    then show ?thesis by (auto simp: code_def)
  qed
  have room: "length ?x + length ([]::sym list) < ?B"
    using length_lead_le[of w] by simp
  have push0: "derives ?B (Repeat (Consume Left) push_guard push_body)
      (st (map Bit ?x @ map code ?rest) [] []) [] (st (map code ?rest) (map Bit (rev ?x) @ []) [])"
  proof (rule push_loop)
    show "map code ?rest = [] \<or> (\<exists>r. map code ?rest = Sep # r)" by (rule stop)
    show "length ?x + length ([]::sym list) < ?B" by (rule room)
  qed
  have push: "derives ?B (Repeat (Consume Left) push_guard push_body)
      (st (map Bit ?x @ map code ?rest) [] []) [] (st (map code ?rest) (map Bit (rev ?x)) [])"
    using push0 by simp
  have code_rest: "map code ?rest = replicate ?g Sep @ map code ?tl"
    using decomp by (simp add: code_def)
  have code_w: "map code w = map Bit ?x @ (replicate ?g Sep @ map code ?tl)"
  proof -
    have h: "map code w = map code (map Some ?x @ ?rest)"
      by (subst wsplit) simp
    also have "... = map Bit ?x @ map code ?rest" by (simp add: code_def)
    also have "... = map Bit ?x @ (replicate ?g Sep @ map code ?tl)"
      using code_rest by (metis)
    finally show ?thesis .
  qed
  have st_eq: "st (map Bit ?x @ map code ?rest) [] [] = st (map code w) [] []"
    using code_w code_rest by (metis)
  have out_eq: "st (map code ?rest) (map Bit (rev ?x)) [] =
      st (replicate ?g Sep @ map code ?tl) (map Bit (rev ?x)) []"
    using code_rest by (metis)
  have push': "derives ?B (Repeat (Consume Left) push_guard push_body)
      (st (map code w) [] []) [] (st (replicate ?g Sep @ map code ?tl) (map Bit (rev ?x)) [])"
    using push st_eq out_eq by (metis)
  have sep: "\<exists>t. derives ?B sep_phrase
      (st (replicate ?g Sep @ map code ?tl) (map Bit (rev ?x)) []) [mirror_ok w] t"
  proof (cases ?g)
    case 0
    have restnil: "?rest = []"
    proof (rule ccontr)
      assume "?rest \<noteq> []"
      then obtain z where "?rest = None # z" using rest_nil_or_none by blast
      have "seps_of w = None # takeWhile (\<lambda>z. z = None) z"
        using \<open>?rest = None # z\<close> by (simp add: seps_of_def)
      then have "0 < ?g" by simp
      then show False using 0 by simp
    qed
    have tlnil: "?tl = []" using restnil decomp 0 by simp
    have mtl: "map code ?tl = []" using tlnil by simp
    have deriv: "derives ?B sep_phrase (st (map code ?tl) (map Bit (rev ?x)) []) [False] (st (map code ?tl) (map Bit (rev ?x)) [])"
    proof (rule sep_phrase_none)
      show "map code ?tl = [] \<or> (\<exists>b r. map code ?tl = Bit b # r)" using mtl by blast
    qed
    have nok: "\<not> mirror_ok w" using restnil mirror_ok_split by simp
    show ?thesis using 0 deriv nok mtl by (intro exI[of _ "st [] (map Bit (rev ?x)) []"]) simp
  next
    case (Suc g')
    have gpos: "0 < ?g" using Suc by simp
    have shape: "map code ?tl = [] \<or> (\<exists>b r. map code ?tl = Bit b # r)"
    proof (cases ?tl)
      case Nil then show ?thesis by simp
    next
      case (Cons a z)
      have "\<exists>b r. ?tl = Some b # r"
      proof -
        have "?tl = tail_of w" by simp
        with tail_nil_or_some[of w] have "?tl = [] \<or> (\<exists>b r. ?tl = Some b # r)" by simp
        with Cons show ?thesis by simp
      qed
      then obtain b r where shape': "?tl = Some b # r" by blast
      then have h: "map code ?tl = Bit b # map code r" by (simp add: code_def)
      show ?thesis by (intro disjI2 exI[of _ b] exI[of _ "map code r"]) (rule h)
    qed
    have room1: "length (map code ?tl) < ?B"
      using length_tail_of_le[of w] by simp
    obtain t where t: "derives ?B sep_phrase
        (st (replicate ?g Sep @ map code ?tl) (map Bit (rev ?x)) [])
        [map code ?tl = map Bit (rev ?x)] t"
      using sep_phrase_some[OF gpos shape room1, of ?x] by blast
    have eq: "map code ?tl = map Bit (rev ?x) \<longleftrightarrow> ?tl = map Some (rev ?x)"
    proof -
      have h1: "map Bit (rev ?x) = map code (map Some (rev ?x))"
        by (simp only: map_code_map_some)
      have h2: "map code ?tl = map code (map Some (rev ?x)) \<longleftrightarrow> ?tl = map Some (rev ?x)"
        by (simp only: map_code_eq_iff)
      show ?thesis using h1 h2 by metis
    qed
    have rne: "?rest \<noteq> []"
    proof
      assume "?rest = []"
      then have "seps_of w = []" by (simp add: seps_of_def)
      then show False using Suc by simp
    qed
    have ok: "mirror_ok w \<longleftrightarrow> ?tl = map Some (rev ?x)"
      using mirror_ok_split rne by simp
    have out: "[map code ?tl = map Bit (rev ?x)] = [mirror_ok w]"
      using eq ok by simp
    show ?thesis using t out by (intro exI[of _ t]) simp
  qed
  obtain t where t: "derives ?B sep_phrase
      (st (replicate ?g Sep @ map code ?tl) (map Bit (rev ?x)) []) [mirror_ok w] t"
    using sep by blast
  have whole: "derives ?B mirror_phrase (st (map code w) [] []) [mirror_ok w] t"
    by (rule derives_seq0[OF push' t])
  have mean: "meaning mirror_grammar = derive mirror_phrase"
  proof (rule trans)
    show "meaning mirror_grammar = derive (start_phrase mirror_grammar)"
      by (rule start_expansion)
    show "derive (start_phrase mirror_grammar) = derive mirror_phrase"
      by (rule arg_cong[OF mirror_start])
  qed
  obtain k where k: "k \<le> ?B" "derive mirror_phrase (st (map code w) [] []) [mirror_ok w] t k"
    using derives_iff[of ?B mirror_phrase "st (map code w) [] []" "[mirror_ok w]" t] whole by blast
  have "meaning mirror_grammar (input_attributes mirror_grammar w) (mirror w) t k"
    using k(2) by (simp add: mean mirror_input_st mirror_def)
  then show ?thesis using k(1) by blast
qed

lemma mirror_translates:
  fixes w :: "bool option list"
  shows "\<exists>b. translates mirror_grammar w (mirror w) b \<and> b + 2 \<le> 3 * (length w + 1)"
proof -
  obtain t k where k: "meaning mirror_grammar (input_attributes mirror_grammar w) (mirror w) t k"
    "k \<le> Suc (length w)" using mirror_semantics by blast
  let ?b = "max (length w) k"
  have b: "?b \<le> Suc (length w)" using k(2) by simp
  have transl: "translates mirror_grammar w (mirror w) ?b"
    unfolding translates_def using mirror_well_formed k by blast
  have bound: "?b + 2 \<le> 3 * (length w + 1)"
  proof -
    have h1: "?b + 2 \<le> Suc (length w) + 2" using b by simp
    have nle: "length w \<le> 3 * length w"
      by (induction "length w") simp_all
    have h2: "Suc (length w) + 2 \<le> 3 * (length w + 1)"
    proof -
      have "Suc (length w) + 2 = length w + 3" by simp
      also have "... \<le> 3 * length w + 3" using nle by linarith
      also have "... = 3 * (length w + 1)" by (simp add: algebra_simps)
      finally show ?thesis .
    qed
    show ?thesis using h1 h2 by linarith
  qed
  show ?thesis using transl bound by blast
qed

theorem mirror_certified:
  "certified mirror_grammar"
proof (unfold certified_def, intro conjI allI)
  show "well_formed mirror_grammar" by (rule mirror_well_formed)
  show "\<exists>ys b. translates mirror_grammar w ys b \<and>
      b + 2 \<le> multiplier mirror_grammar * (length w + 1)" for w
    using mirror_translates[of w] by (auto simp: mirror_grammar_def)
qed

theorem mirror_function:
  "generates mirror_grammar xs ys \<longleftrightarrow> ys = mirror xs"
proof
  assume "generates mirror_grammar xs ys"
  moreover have "generates mirror_grammar xs (mirror xs)"
    using mirror_translates[of xs] unfolding generates_def by blast
  ultimately show "ys = mirror xs" by (rule generates_unique)
next
  assume "ys = mirror xs"
  then show "generates mirror_grammar xs ys"
    using mirror_translates[of xs] unfolding generates_def by blast
qed

section \<open>Nesting depth of the mirror grammar\<close>

lemma max_range_zero:
  assumes le: "\<And>v. f v \<le> (0::nat)" and ex: "f v0 = (0::nat)"
  shows "Max (range f) = 0"
proof (rule order_antisym)
  have fin: "finite (range f)"
  proof (rule finite_subset[of _ "{0::nat}"])
    show "range f \<subseteq> {0::nat}"
    proof
      fix y assume "y \<in> range f"
      then obtain v where "y = f v" by auto
      then show "y \<in> {0::nat}" using le[of v] by simp
    qed
    show "finite {0::nat}" by simp
  qed
  show "Max (range f) \<le> 0"
    by (rule Max.boundedI) (use le fin in auto)
  show "0 \<le> Max (range f)"
  proof (rule Max_ge)
    show "0 \<in> range f" using ex by auto
    show "finite (range f)" by (rule fin)
  qed
qed

lemma max_range_one:
  assumes le: "\<And>v. f v \<le> (1::nat)" and ex: "f v0 = (1::nat)"
  shows "Max (range f) = 1"
proof (rule order_antisym)
  have sub: "range f \<subseteq> {0,1}"
  proof
    fix y assume "y \<in> range f"
    then obtain v where y: "y = f v" by auto
    have le1: "y \<le> 1" using le[of v] y by simp
    show "y \<in> {0,1}" using le1 by (cases y) auto
  qed
  have fin: "finite (range f)" by (rule finite_subset[OF sub]) simp
  show "Max (range f) \<le> 1"
    by (rule Max.boundedI) (use le fin in auto)
  show "1 \<le> Max (range f)"
  proof (rule Max_ge)
    show "1 \<in> range f"
    proof -
      have h: "f v0 \<in> range f" by (rule rangeI)
      then show ?thesis using ex by simp
    qed
    show "finite (range f)" by (rule fin)
  qed
qed

lemma push_body_nesting: "phrase_nesting push_body = 0"
proof -
  let ?f = "\<lambda>v. case v Left of Some (Bit b) => Discard Left ;; Store Stack (Bit b) | _ => Silent"
  have le: "\<And>v. phrase_nesting (?f v) \<le> 0" by (auto split: option.splits sym.splits)
  have ex: "phrase_nesting (?f (\<lambda>_. None)) = 0" by simp
  have "Max (range (\<lambda>v. phrase_nesting (?f v))) = 0"
  proof (rule max_range_zero)
    show "\<And>v. phrase_nesting (?f v) \<le> 0" by (rule le)
    show "phrase_nesting (?f (\<lambda>_. None)) = 0" by (rule ex)
  qed
  then show ?thesis by simp
qed

lemma finish_nesting_norm:
  "Max (range (\<lambda>v. phrase_nesting (case v Stack of
      None => (case v Flag of None => Yield True | Some _ => Yield False)
    | Some _ => Yield False))) = 0"
proof -
  let ?f = "\<lambda>v. case v Stack of
      None => (case v Flag of None => Yield True | Some _ => Yield False)
    | Some _ => Yield False"
  have le: "\<And>v. phrase_nesting (?f v) \<le> 0" by (auto split: option.splits)
  have ex: "phrase_nesting (?f (\<lambda>_. None)) = 0" by simp
  have "Max (range (\<lambda>v. phrase_nesting (?f v))) = 0"
  proof (rule max_range_zero)
    show "\<And>v. phrase_nesting (?f v) \<le> 0" by (rule le)
    show "phrase_nesting (?f (\<lambda>_. None)) = 0" by (rule ex)
  qed
  then show ?thesis by simp
qed

lemma finish_nesting: "phrase_nesting finish = 0"
  by (simp add: finish_nesting_norm)

lemma compare_body_nesting_norm:
  "Max (range (\<lambda>v. phrase_nesting (case v Left of
      None => Silent
    | Some Sep => Discard Left ;; flag
    | Some (Bit b) => (case v Stack of
          None => Discard Left ;; flag
        | Some Sep => Discard Left ;; flag
        | Some (Bit c) =>
            Discard Left ;; Discard Stack ;; (if b = c then Silent else flag))))) = 0"
proof -
  let ?f = "\<lambda>v. case v Left of
      None => Silent
    | Some Sep => Discard Left ;; flag
    | Some (Bit b) => (case v Stack of
          None => Discard Left ;; flag
        | Some Sep => Discard Left ;; flag
        | Some (Bit c) =>
            Discard Left ;; Discard Stack ;; (if b = c then Silent else flag))"
  have le: "\<And>v. phrase_nesting (?f v) \<le> 0"
    by (auto split: option.splits sym.splits)
  have ex: "phrase_nesting (?f (\<lambda>_. None)) = 0" by simp
  have "Max (range (\<lambda>v. phrase_nesting (?f v))) = 0"
  proof (rule max_range_zero)
    show "\<And>v. phrase_nesting (?f v) \<le> 0" by (rule le)
    show "phrase_nesting (?f (\<lambda>_. None)) = 0" by (rule ex)
  qed
  then show ?thesis by simp
qed

lemma compare_body_nesting: "phrase_nesting compare_body = 0"
  by (simp add: compare_body_nesting_norm)

lemma sep_loop_nesting: "phrase_nesting sep_loop = 1"
  by simp

lemma compare_loop_nesting: "phrase_nesting compare_loop = 1"
  by (simp add: compare_body_nesting compare_body_nesting_norm)

lemma sep_phrase_nesting: "phrase_nesting sep_phrase = 1"
proof -
  let ?f = "\<lambda>v. case v Left of Some Sep => Discard Left ;; sep_loop ;; compare_loop ;; finish
    | _ => Yield False"
  let ?w = "\<lambda>i. if i = Left then Some Sep else None"
  have le: "\<And>v. phrase_nesting (?f v) \<le> 1"
    by (auto simp: sep_loop_nesting compare_loop_nesting finish_nesting finish_nesting_norm
      compare_body_nesting_norm split: option.splits sym.splits)
  have ex: "phrase_nesting (?f ?w) = 1"
    by (simp add: sep_loop_nesting compare_loop_nesting finish_nesting finish_nesting_norm
      compare_body_nesting_norm)
  have "Max (range (\<lambda>v. phrase_nesting (?f v))) = 1"
  proof (rule max_range_one)
    show "\<And>v. phrase_nesting (?f v) \<le> 1" by (rule le)
    show "phrase_nesting (?f ?w) = 1" by (rule ex)
  qed
  then show ?thesis by simp
qed

lemma mirror_phrase_nesting: "phrase_nesting mirror_phrase = 1"
  using sep_phrase_nesting push_body_nesting by simp

theorem mirror_depth:
  "grammar_nesting mirror_grammar = 1"
proof -
  have h: "start_phrase mirror_grammar = mirror_phrase" by (rule mirror_start)
  show ?thesis using h mirror_phrase_nesting by (simp add: grammar_nesting_def)
qed


section \<open>The quadratic lower bound for mirror recognition\<close>

definition doc :: "bool list \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> bool option list" where
  "doc x g y = map Some x @ replicate g None @ map Some (rev y)"

lemma mirror_doc_length: "length (doc x g y) = length x + g + length y"
  by (simp add: doc_def)

lemma map_some_eq_iff: "map Some a = map Some b \<longleftrightarrow> a = b"
proof (induction a arbitrary: b)
  case Nil then show ?case by (cases b) auto
next
  case (Cons x a)
  show ?case by (cases b) (auto simp: Cons.IH)
qed

lemma rev_eq_iff: "(rev a = rev b) \<longleftrightarrow> a = b"
proof
  assume "rev a = rev b"
  then have "rev (rev a) = rev (rev b)" by simp
  then show "a = b" by simp
qed simp

lemma lead_doc: "0 < g \<Longrightarrow> lead (doc x g y) = x"
proof -
  assume gpos: "0 < g"
  obtain g' where g: "g = Suc g'" using gpos by (cases g) auto
  show ?thesis using g by (simp add: doc_def lead_map_some_none)
qed

lemma rest_of_doc: "0 < g \<Longrightarrow> rest_of (doc x g y) = replicate g None @ map Some (rev y)"
proof -
  assume gpos: "0 < g"
  obtain g' where g: "g = Suc g'" using gpos by (cases g) auto
  have doc_eq: "doc x g y = map Some x @ (None # (replicate g' None @ map Some (rev y)))"
    using g by (simp add: doc_def)
  have h: "dropWhile (\<lambda>z. z \<noteq> None) (map Some x @ (None # (replicate g' None @ map Some (rev y)))) =
      dropWhile (\<lambda>z. z \<noteq> None) (None # (replicate g' None @ map Some (rev y)))"
    by (rule dropWhile_map_some)
  show ?thesis
    using doc_eq h g by (simp add: rest_of_def)
qed

lemma tail_doc: "0 < g \<Longrightarrow> tail_of (doc x g y) = map Some (rev y)"
proof -
  assume gpos: "0 < g"
  have r: "rest_of (doc x g y) = replicate g None @ map Some (rev y)"
    by (rule rest_of_doc[OF gpos])
  show ?thesis using r by (simp add: tail_of_def dropWhile_none_rep dropWhile_none_map_some)
qed

lemma mirror_doc:
  assumes gpos: "0 < g"
  shows "mirror (doc x g y) = [y = x]"
proof -
  have lead: "lead (doc x g y) = x" by (rule lead_doc[OF gpos])
  have rest: "rest_of (doc x g y) = replicate g None @ map Some (rev y)"
    by (rule rest_of_doc[OF gpos])
  have rne: "rest_of (doc x g y) \<noteq> []" using rest gpos by simp
  have tail: "tail_of (doc x g y) = map Some (rev y)" by (rule tail_doc[OF gpos])
  have ok: "mirror_ok (doc x g y) \<longleftrightarrow> y = x"
  proof -
    have "mirror_ok (doc x g y) \<longleftrightarrow> tail_of (doc x g y) = map Some (rev (lead (doc x g y)))"
      using mirror_ok_split rne by simp
    also have "... \<longleftrightarrow> rev y = rev x"
      using lead tail by (simp add: map_some_eq_iff)
    also have "... \<longleftrightarrow> y = x" by (simp add: rev_eq_iff)
    finally show ?thesis .
  qed
  show ?thesis by (simp add: mirror_def ok)
qed

lemma cut_splice_doc:
  fixes M :: "('q,'t,bool option,bool) lbt"
  assumes wx: "crossing_walk False (tableL M) (initialL M (doc x g x)) ex"
    and wy: "crossing_walk False (tableL M) (initialL M (doc y g y)) ey"
    and lx: "length x = m" and ly: "length y = m"
    and cut: "i \<in> {Suc m..<Suc m + g}"
    and equal: "seqAt i ex = seqAt i ey"
  shows "passes False (tableL M) (initialL M (doc x g y))"
proof -
  let ?E = "encodeL M"
  let ?j = "i - Suc m"
  let ?L = "\<lambda>u. leftL M # map ?E (map Some u) @ replicate ?j (?E None)"
  let ?R = "\<lambda>v. replicate (g - ?j) (?E None) @ map ?E (map Some (rev v)) @ paddingL M (2 * m + g)"
  have jle: "?j \<le> g"
  proof -
    have hi: "i \<le> g + Suc m" using cut by simp
    have lo: "Suc m \<le> i" using cut by simp
    show ?thesis using hi lo by linarith
  qed
  have join: "initialL M (doc u g v) = Conf (startL M) [] (?L u @ ?R v) []"
    if "length u = m" "length v = m" for u v
  proof -
    have len: "length (doc u g v) = 2 * m + g"
      using that by (simp add: mirror_doc_length; linarith)
    have gap: "replicate ?j (?E None) @ replicate (g - ?j) (?E None) = replicate g (?E None)"
      using jle by (simp add: replicate_add[symmetric])
    have len': "length (map Some u @ replicate g None @ map Some (rev v)) = 2 * m + g"
      using that by (simp add: doc_def[symmetric] mirror_doc_length; linarith)
    show ?thesis
      unfolding initialL_def raw_def doc_def map_append map_replicate
      by (simp only: append_Cons append_assoc len'; metis append_assoc gap)
  qed
  have l: "length (?L u) = i" if "length u = m" for u
    using cut that by (simp add: mirror_doc_length; linarith)
  have r: "?R v \<noteq> []" for v by (simp add: paddingL_def)
  have pos: "0 < i" using cut by simp
  show ?thesis
    unfolding join[OF lx ly]
    by (rule passes_splice[OF wx[unfolded join[OF lx lx]] wy[unfolded join[OF ly ly]]
          l[OF lx] l[OF ly] pos r r equal])
qed

lemma run_walk:
  fixes M :: "('q,'t,'i,'o) lbt"
  assumes valid: "validL M" and runs: "computesL M s w" and clean: "c \<notin> set w"
  shows "\<exists>es. crossing_walk c (tableL M) (initialL M s) es \<and>
    snd ` set es \<subseteq> statesL M \<and> timeL M s (length es) w"
proof -
  obtain t k where t: "stepsL (tableL M) k (initialL M s) t" "acceptingL M t" "result t = w"
    using runs unfolding computesL_time timeL_def by blast
  have fc: "finite_control (statesL M) UNIV UNIV (tableL M)" using valid by (simp add: validL_def)
  have walk: "crossing_walk c (tableL M) t []"
    by (rule crossing_walk.stop) (use t clean in \<open>auto simp: acceptingL_def\<close>)
  obtain es where es: "crossing_walk c (tableL M) (initialL M s) es"
    "length es = k" "snd ` set es \<subseteq> statesL M"
    using walk_backward[OF fc initialL_alphabet[OF valid] t(1) walk] by auto
  show ?thesis by (intro exI[of _ es] conjI es(1,3)) (use es(2) t in \<open>auto simp: timeL_def\<close>)
qed

lemma passes_clean:
  fixes M :: "('q,'t,'i,'o) lbt"
  assumes ok: "computesL M s w" and p: "passes c (tableL M) (initialL M s)"
  shows "c \<notin> set w"
proof -
  obtain k t where t: "stepsL (tableL M) k (initialL M s) t" "result t = w"
    using ok unfolding computesL_time timeL_def by blast
  show ?thesis using walk_forward[OF t(1) p] t(2) pristine unfolding passes_def by metis
qed


lemma scale_square: "(2 * A * k)^2 = (4 * A^2) * (k*k)" for A k :: nat
  by (simp add: power_mult_distrib power2_eq_square)
lemma scale_double: "(4 * A^2) * (2 * l) = 8 * A^2 * l" for A l :: nat
  by (simp add: ac_simps)

theorem mirror_quadratic:
  fixes M :: "('q,'t,bool option,bool) lbt" and N :: nat
  assumes valid: "validL M"
    and computes: "\<And>x y. computesL M x y \<longleftrightarrow> y = mirror x"
    and big: "13 + 14 * (2 * (card (statesL M) + 1) + 1) \<le> N"
  shows "\<exists>s t. length s = N \<and> timeL M s t (mirror s) \<and>
    N^2 \<le> 8 * (2 * (card (statesL M) + 1) + 1)^2 * t"
proof -
  let ?Q = "statesL M"
  let ?A = "2 * (card ?Q + 1) + 1"
  let ?k = "(N - 13) div ?A"
  let ?r = "(N - 13) mod ?A"
  let ?m = "dimension ?Q ?k"
  let ?g = "?k + 11 + ?r"
  have Apos: "0 < ?A" by simp
  have A1: "1 \<le> ?A" by simp
  have div: "?k * ?A + ?r = N - 13" by (rule div_mult_mod_eq)
  have rlt: "?r < ?A" by (rule mod_less_divisor[OF Apos])
  have Nfull: "N = 13 + ?A * ?k + ?r"
  proof -
    have h: "13 \<le> N" using big by simp
    have d: "?A * ?k + ?r = N - 13" using div by (simp add: mult.commute)
    have "N = 13 + (N - 13)" using h by simp
    also have "... = 13 + (?A * ?k + ?r)" using d by simp
    finally show ?thesis by simp
  qed
  have mdef: "?m = (card ?Q + 1) * ?k + 1" by (simp add: dimension_def)
  have N_eq_m: "N = 2 * ?m + ?g"
  proof -
    have h2m: "2 * ?m = 2 * (card ?Q + 1) * ?k + 2"
      by (simp add: dimension_def algebra_simps)
    have hAk: "?A * ?k = 2 * (card ?Q + 1) * ?k + ?k"
      by (simp add: algebra_simps)
    show ?thesis using Nfull h2m hAk by (simp add: algebra_simps)
  qed
  have kbig: "14 \<le> ?k"
  proof (rule ccontr)
    assume "\<not> 14 \<le> ?k"
    then have kle: "?k \<le> 13" by simp
    have lt: "?A * ?k + ?r < ?A * 14"
    proof -
      have "?A * ?k \<le> ?A * 13" using kle by (rule mult_le_mono2)
      with rlt have "?A * ?k + ?r < ?A * 13 + ?A" by linarith
      also have "... = ?A * 14" by (simp add: algebra_simps)
      finally show ?thesis .
    qed
    have h: "14 * ?A \<le> N - 13" using big by simp
    have d: "?A * ?k + ?r = N - 13" using div by (simp add: mult.commute)
    have b1: "14 * ?A \<le> ?A * ?k + ?r" using h d by simp
    have lt2: "14 * ?A < ?A * 14" using b1 lt by linarith
    have comm: "?A * 14 = 14 * ?A" by (simp add: mult.commute)
    with lt2 show False by simp
  qed
  have kpos: "0 < ?k" using kbig by simp
  have gpos: "0 < ?g" by simp
  have gk: "?k \<le> ?g" by simp
  have N_le: "N \<le> 2 * ?A * ?k"
  proof -
    have h13: "13 \<le> 13 * ?A"
      using A1 by (metis mult_1_right mult_le_mono2)
    have h14: "?A * 14 = ?A + 13 * ?A" by (simp add: algebra_simps)
    have hA: "13 + ?A \<le> ?A * 14" using h13 h14 by linarith
    have Ak: "?A * 14 \<le> ?A * ?k" using kbig by (rule mult_le_mono2)
    have "13 + ?A \<le> ?A * ?k" using hA Ak by linarith
    with Nfull rlt have "N < ?A * ?k + ?A * ?k" by linarith
    then show ?thesis by (simp add: algebra_simps)
  qed
  have fin: "finite ?Q" using valid by (simp add: validL_def finite_control_def)
  let ?I = "{Suc ?m..<Suc ?m + ?g}"
  have cardI: "card ?I = ?g" by simp
  let ?s = "\<lambda>x. doc x ?g x"
  have choose: "\<forall>x\<in>bits ?m. \<exists>es. crossing_walk False (tableL M) (initialL M (?s x)) es \<and>
    snd ` set es \<subseteq> ?Q \<and> timeL M (?s x) (length es) [True]"
  proof (intro ballI)
    fix x assume x: "x \<in> bits ?m"
    have md: "mirror (?s x) = [True]"
      using mirror_doc[OF gpos, of x x] by simp
    have runs: "computesL M (?s x) [True]"
      using computes[of "?s x" "[True]"] md by simp
    have "\<exists>es. crossing_walk False (tableL M) (initialL M (?s x)) es \<and>
      snd ` set es \<subseteq> ?Q \<and> timeL M (?s x) (length es) [True]"
    proof (rule run_walk[where M=M and s="?s x" and w="[True]" and c=False])
      show "validL M" by (rule valid)
      show "computesL M (?s x) [True]" by (rule runs)
      show "False \<notin> set ([True]::bool list)" by simp
    qed
    then show "\<exists>es. crossing_walk False (tableL M) (initialL M (?s x)) es \<and>
      snd ` set es \<subseteq> ?Q \<and> timeL M (?s x) (length es) [True]" .
  qed
  then obtain E where E: "\<And>x. x \<in> bits ?m \<Longrightarrow>
      crossing_walk False (tableL M) (initialL M (?s x)) (E x) \<and>
      snd ` set (E x) \<subseteq> ?Q \<and> timeL M (?s x) (length (E x)) [True]"
    by (metis bchoice)
  have ok: "\<And>xs. xs \<in> bits ?m \<Longrightarrow> snd ` set (E xs) \<subseteq> ?Q"
    using E by blast
  have inj: "\<And>i. i \<in> ?I \<Longrightarrow> inj_on (\<lambda>x. seqAt i (E x)) (bits ?m)"
  proof -
    fix i assume cut: "i \<in> ?I"
    show "inj_on (\<lambda>x. seqAt i (E x)) (bits ?m)"
    proof (rule inj_onI)
      fix x y
      assume x: "x \<in> bits ?m" and y: "y \<in> bits ?m" and eq: "seqAt i (E x) = seqAt i (E y)"
      have lx: "length x = ?m" using bits_len[OF x] .
      have ly: "length y = ?m" using bits_len[OF y] .
      have wx: "crossing_walk False (tableL M) (initialL M (?s x)) (E x)"
        using E[OF x] by blast
      have wy: "crossing_walk False (tableL M) (initialL M (?s y)) (E y)"
        using E[OF y] by blast
      have pass: "passes False (tableL M) (initialL M (doc x ?g y))"
        by (rule cut_splice_doc[OF wx wy lx ly cut eq])
      show "x = y"
      proof (rule ccontr)
        assume ne: "x \<noteq> y"
        have md: "mirror (doc x ?g y) = [False]"
          using mirror_doc[OF gpos, of x y] ne by simp
        have runs: "computesL M (doc x ?g y) (mirror (doc x ?g y))"
          by (simp add: computes)
        have bad: "False \<notin> set (mirror (doc x ?g y))"
          using passes_clean[OF runs pass] .
        have "False \<in> set (mirror (doc x ?g y))" using md by simp
        with bad show False by contradiction
      qed
    qed
  qed
  have ex_cut: "\<exists>xs\<in>bits ?m. ?k * card ?I \<le> 2 * length (E xs)"
  proof (rule crossing_lower_bound[where Q="?Q" and k="?k" and m="?m" and I="?I" and E=E])
    show "finite ?Q" by (rule fin)
    show "0 < ?k" by (rule kpos)
    show "?m = dimension ?Q ?k" by simp
    show "\<And>xs. xs \<in> bits ?m \<Longrightarrow> snd ` set (E xs) \<subseteq> ?Q" using E by blast
    show "\<And>i. i \<in> ?I \<Longrightarrow> inj_on (\<lambda>xs. seqAt i (E xs)) (bits ?m)" by (rule inj)
    show "finite ?I" by simp
  qed
  obtain x where x: "x \<in> bits ?m" "?k * card ?I \<le> 2 * length (E x)"
    using ex_cut by blast
  have cut_bound: "?k * ?g \<le> 2 * length (E x)"
    using x(2) cardI by (simp add: algebra_simps)
  have kg: "?k * ?k \<le> ?k * ?g" using gk by (rule mult_left_mono) simp
  have k2: "?k * ?k \<le> 2 * length (E x)" using kg cut_bound by linarith
  have lower: "N^2 \<le> 8 * ?A^2 * length (E x)"
  proof -
    have "N^2 \<le> (2 * ?A * ?k)^2" by (rule power_mono[OF N_le]) simp
    also have "... = (4 * ?A^2) * (?k * ?k)" by (rule scale_square)
    also have "... \<le> (4 * ?A^2) * (2 * length (E x))" by (rule mult_left_mono[OF k2]) simp
    also have "... = 8 * ?A^2 * length (E x)" by (rule scale_double)
    finally show ?thesis .
  qed
  have lenx: "length x = ?m" using bits_len[OF x(1)] .
  have len_s: "length (?s x) = N"
    using N_eq_m lenx by (simp add: mirror_doc_length; linarith)
  have md: "mirror (?s x) = [True]"
    using mirror_doc[OF gpos, of x x] by simp
  have time: "timeL M (?s x) (length (E x)) (mirror (?s x))"
    using E[OF x(1)] md by (simp add: md)
  show ?thesis
  proof (intro exI[of _ "?s x"] exI[of _ "length (E x)"] conjI)
    show "length (?s x) = N" by (rule len_s)
    show "timeL M (?s x) (length (E x)) (mirror (?s x))" by (rule time)
    show "N^2 \<le> 8 * ?A^2 * length (E x)" by (rule lower)
  qed
qed


theorem mirror_compiled:
  "validL (as_lbt (compile_grammar mirror_grammar)) \<and>
   (\<forall>xs. \<exists>t. timeL (as_lbt (compile_grammar mirror_grammar)) xs t (mirror xs) \<and>
      t \<le> grammar_coefficient mirror_grammar * (length xs + 1)^2)"
proof -
  let ?G = mirror_grammar
  let ?N = "compile_grammar ?G"
  have cert: "certified ?G" by (rule mirror_certified)
  have proper: "proper ?N" and timed:
    "\<forall>xs. \<exists>m z. m \<le> grammar_coefficient ?G * (length xs + 1) ^ grammar_degree ?G \<and>
      stepsL (local_table ?N) m (initial ?N xs) z \<and> control z = Accept \<and>
      stepL (local_table ?N) z = None \<and> generates ?G xs (result z)"
    using grammar_resources[OF cert] by blast+
  have deg: "grammar_degree ?G = 2" by (simp add: grammar_degree_def mirror_depth)
  have validL: "validL (as_lbt ?N)" using as_lbt_valid[OF proper] .
  have timed': "\<forall>xs. \<exists>t. timeL (as_lbt ?N) xs t (mirror xs) \<and>
      t \<le> grammar_coefficient ?G * (length xs + 1)^2"
  proof (intro allI)
    fix xs
    obtain m z where m: "m \<le> grammar_coefficient ?G * (length xs + 1) ^ grammar_degree ?G"
      "stepsL (local_table ?N) m (initial ?N xs) z" "control z = Accept"
      "stepL (local_table ?N) z = None" "generates ?G xs (result z)"
      using timed by blast
    have m2: "m \<le> grammar_coefficient ?G * (length xs + 1)^2"
      using m(1) deg by simp
    have gen: "result z = mirror xs"
      using m(5) mirror_function by auto
    have steps: "stepsL (tableL (as_lbt ?N)) m (initialL (as_lbt ?N) xs) z"
      using as_lbt_initial[OF proper] m(2) by (simp add: as_lbt_def)
    have acc: "acceptingL (as_lbt ?N) z"
      using m(3,4) by (simp add: acceptingL_def as_lbt_def)
    have "timeL (as_lbt ?N) xs m (mirror xs)"
      unfolding timeL_def using steps acc gen by blast
    then show "\<exists>t. timeL (as_lbt ?N) xs t (mirror xs) \<and>
        t \<le> grammar_coefficient ?G * (length xs + 1)^2"
      using m2 by blast
  qed
  show ?thesis using validL timed' by simp
qed

theorem one_tape_loss:
  fixes M :: "('q,'t,bool option,bool) lbt"
  shows "certified mirror_grammar \<and> grammar_nesting mirror_grammar = 1 \<and>
    (validL M \<longrightarrow> (\<forall>x y. computesL M x y \<longleftrightarrow> y = mirror x) \<longrightarrow>
       (\<forall>C. \<exists>s t. timeL M s t (mirror s) \<and> C * (length s + 1) < t)) \<and>
    (\<exists>C. \<forall>xs. \<exists>t. timeL (as_lbt (compile_grammar mirror_grammar)) xs t (mirror xs) \<and>
       t \<le> C * (length xs + 1)^2)"
proof -
  have cert: "certified mirror_grammar" by (rule mirror_certified)
  have depth: "grammar_nesting mirror_grammar = 1" by (rule mirror_depth)
  have lower: "validL M \<longrightarrow> (\<forall>x y. computesL M x y \<longleftrightarrow> y = mirror x) \<longrightarrow>
      (\<forall>C. \<exists>s t. timeL M s t (mirror s) \<and> C * (length s + 1) < t)"
  proof (intro impI allI)
    assume valid: "validL M"
      and comp: "\<forall>x y. computesL M x y \<longleftrightarrow> y = mirror x"
    fix C
    let ?A = "2 * (card (statesL M) + 1) + 1"
    let ?K = "8 * ?A^2 * C"
    let ?N = "max (13 + 14 * ?A) (?K * ?K + 4)"
    have bigN: "13 + 14 * ?A \<le> ?N" by simp
    have Nge: "?K * ?K + 4 \<le> ?N" by simp
    have comp': "\<And>x y. computesL M x y \<longleftrightarrow> y = mirror x" using comp by simp
    obtain s t where s: "length s = ?N" "timeL M s t (mirror s)"
      "?N^2 \<le> 8 * ?A^2 * t"
      using mirror_quadratic[OF valid comp' bigN] by blast
    have N4: "4 \<le> ?N" using Nge by simp
    have Npos: "0 < ?N" using N4 by linarith
    have N1: "1 \<le> ?N" using N4 by linarith
    have Ngt: "?K * (?N + 1) < ?N^2"
    proof (cases "?K \<le> 1")
      case True
      have h1: "?K * (?N + 1) \<le> 1 * (?N + 1)" using True by (rule mult_le_mono1)
      have h2: "?N + 1 < 4 * ?N"
      proof -
        have a: "?N + 1 \<le> ?N + ?N" using N1 by linarith
        have b: "?N + ?N < (?N + ?N) + (?N + ?N)" using Npos by linarith
        show ?thesis using a b by (simp add: algebra_simps)
      qed
      have h3: "4 * ?N \<le> ?N * ?N" using N4 by (metis mult_le_mono2 mult.commute)
      have "?K * (?N + 1) < ?N * ?N"
      proof -
        have "?K * (?N + 1) \<le> ?N + 1" using h1 by simp
        also have "... < 4 * ?N" by (rule h2)
        also have "... \<le> ?N * ?N" by (rule h3)
        finally show ?thesis .
      qed
      then show ?thesis by (simp add: power2_eq_square)
    next
      case False
      have Kge: "2 \<le> ?K" using False by linarith
      have Nsq: "?K * ?K + 1 \<le> ?N" using Nge by simp
      have hKN: "?N + 1 \<le> ?K * ?N"
      proof -
        have a: "2 * ?N \<le> ?K * ?N" using Kge by (rule mult_le_mono1)
        have b0: "?N + 1 \<le> ?N + ?N" by (rule add_le_mono[OF order_refl N1])
        have b: "?N + 1 \<le> 2 * ?N" using b0 by (simp add: algebra_simps)
        show ?thesis using a b by linarith
      qed
      have h1a: "?K * (?N + 1) \<le> ?K * (?K * ?N)" using hKN by (rule mult_le_mono2)
      have h1: "?K * (?N + 1) \<le> ?K * ?K * ?N" using h1a by (simp add: algebra_simps)
      have Klt: "?K * ?K < ?N" using Nsq by linarith
      have h2: "?K * ?K * ?N < ?N * ?N"
        using Klt Npos by (metis mult_strict_left_mono mult.commute)
      have "?K * (?N + 1) < ?N * ?N" by (rule le_less_trans[OF h1 h2])
      then show ?thesis by (simp add: power2_eq_square)
    qed
    have I1: "?K * (?N + 1) < 8 * ?A^2 * t"
    proof -
      have "?K * (?N + 1) < ?N^2" by (rule Ngt)
      also have "... \<le> 8 * ?A^2 * t" by (rule s(3))
      finally show ?thesis .
    qed
    have I2: "(8 * ?A^2) * (C * (?N + 1)) < (8 * ?A^2) * t"
      using I1 by (simp add: algebra_simps)
    have pos: "0 < 8 * ?A^2" by simp
    have "C * (?N + 1) < t"
    proof (rule ccontr)
      assume "\<not> C * (?N + 1) < t"
      then have ge: "t \<le> C * (?N + 1)" by simp
      have h: "(8 * ?A^2) * t \<le> (8 * ?A^2) * (C * (?N + 1))"
        using ge by (rule mult_le_mono2)
      have lt: "(8 * ?A^2) * t < (8 * ?A^2) * t"
        by (rule le_less_trans[OF h I2])
      then show False by simp
    qed
    then have lt: "C * (length s + 1) < t" using s(1) by simp
    show "\<exists>s t. timeL M s t (mirror s) \<and> C * (length s + 1) < t"
      by (intro exI[of _ s] exI[of _ t] conjI s(2) lt)
  qed
  have up: "\<exists>C. \<forall>xs. \<exists>t. timeL (as_lbt (compile_grammar mirror_grammar)) xs t (mirror xs) \<and>
      t \<le> C * (length xs + 1)^2"
  proof -
    obtain ok timed where h: "validL (as_lbt (compile_grammar mirror_grammar))"
      "\<forall>xs. \<exists>t. timeL (as_lbt (compile_grammar mirror_grammar)) xs t (mirror xs) \<and>
        t \<le> grammar_coefficient mirror_grammar * (length xs + 1)^2"
      using mirror_compiled by blast
    show ?thesis using h(2) by blast
  qed
  show ?thesis using cert depth lower up by blast
qed

ML \<open>
  val endpoints = @{thms mirror_certified mirror_function mirror_depth mirror_quadratic one_tape_loss}
  val _ = if null (Thm_Deps.all_oracles endpoints) andalso forall (null o Thm.hyps_of) endpoints
          then () else error "Unexpected proof dependency"
\<close>

end
