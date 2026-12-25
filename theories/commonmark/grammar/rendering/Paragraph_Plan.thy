theory Paragraph_Plan
  imports Block_Skeleton RTG.RTG_Syntax
begin

section \<open>Right-to-left resolution of paragraph wrappers\<close>

datatype plank = PEvent event | PBegin | PChar scalar | PEnd

instance plank :: finite
proof
  have eq: "UNIV = {PBegin,PEnd} \<union> range PChar \<union> range PEvent" by (rule UNIV_eq_I; case_tac x; auto)
  show "finite (UNIV :: plank set)" by (subst eq) simp
qed

abbreviation fixed where "fixed es \<equiv> map PEvent es"
abbreviation feed where "feed xs \<equiv> PBegin # map PChar xs @ [PEnd]"
abbreviation linefeed where "linefeed \<equiv> Verbatim (scalar_of 10)"

fun disclose :: "beam \<Rightarrow> bool \<Rightarrow> plank list" where
  "disclose (BPrint e) _ = [PEvent e]"
| "disclose (BSource c) _ = [PChar c]"
| "disclose BParaStart tight = (if tight then [] else fixed [FreshLine, Mark POpen]) @ [PBegin]"
| "disclose BParaEnd tight = PEnd # (if tight then [] else fixed [Mark PClose,linefeed])"
| "disclose (BHeadStart h) _ = fixed ([FreshLine, Mark HeadingOpen] @ map Verbatim (event_digits (point h)) @ [Mark TagEnd]) @ [PBegin]"
| "disclose (BHeadEnd h) _ = PEnd # fixed ([Mark HeadingClose] @ map Verbatim (event_digits (point h)) @ [Mark TagEnd,linefeed])"
| "disclose BQuoteStart _ = fixed [FreshLine,Mark QuoteOpen,linefeed]"
| "disclose BQuoteEnd _ = fixed [FreshLine,Mark QuoteClose,linefeed]"
| "disclose BItemStart _ = fixed [Mark ItemOpen]"
| "disclose BItemEnd _ = fixed [Mark ItemClose,linefeed]"
| "disclose (BListStart st) _ = fixed (FreshLine # list_open_events (map_option dec_num st))"
| "disclose (BListEnd ord _) _ = fixed [FreshLine,Mark (if ord then OlClose else UlClose),linefeed]"

datatype nesting = StayLevel | LeaveLevel | EnterLevel bool

fun level :: "beam \<Rightarrow> nesting" where
  "level BQuoteStart = LeaveLevel"
| "level BQuoteEnd = EnterLevel False"
| "level (BListStart _) = LeaveLevel"
| "level (BListEnd _ t) = EnterLevel t"
| "level _ = StayLevel"

fun above :: "nesting \<Rightarrow> bool list \<Rightarrow> bool list" where
  "above StayLevel s = s" | "above LeaveLevel s = tl s" | "above (EnterLevel t) s = t#s"

fun current_tight :: "bool list \<Rightarrow> bool" where
  "current_tight [] = False" | "current_tight (b#bs) = b"

fun resolve_beams :: "beam list \<Rightarrow> bool list \<Rightarrow> plank list \<times> bool list" where
  "resolve_beams [] s = ([],s)"
| "resolve_beams (x#xs) s = (case resolve_beams xs s of (ps,u) \<Rightarrow>
     (disclose x (current_tight u) @ ps, above (level x) u))"

lemma resolve_append:
  "resolve_beams (xs @ ys) s = (case resolve_beams ys s of (ps,u) \<Rightarrow>
      (case resolve_beams xs u of (qs,v) \<Rightarrow> (qs @ ps,v)))"
  by (induction xs; simp_all split: prod.splits)

lemma resolve_fixed: "resolve_beams (map BPrint es) s = (fixed es,s)"
  by (induction es; simp_all)

lemma resolve_source: "resolve_beams (map BSource xs) s = (map PChar xs,s)"
  by (induction xs; simp_all)

locale plan_codec =
  fixes read_beam :: "'a \<Rightarrow> beam" and put_beam :: "beam \<Rightarrow> 'a"
    and read_flag :: "'a \<Rightarrow> bool" and put_flag :: "bool \<Rightarrow> 'a" and put_plan :: "plank \<Rightarrow> 'a"
  assumes rb [simp]: "read_beam (put_beam x) = x" and rf [simp]: "read_flag (put_flag b) = b"
begin

definition shift_context :: "'i \<Rightarrow> nesting \<Rightarrow> ('i,'a,scalar) phrase" where
  "shift_context j a = (case a of StayLevel \<Rightarrow> Silent | LeaveLevel \<Rightarrow> Predict (\<lambda>v. if v j = None then Silent else Discard j)
    | EnterLevel t \<Rightarrow> Store j (put_flag t))"

rtg_fragment plan_step :: "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> ('i,'a,scalar) phrase" where
  "plan_step i j k" ::=
    inspect "v" (
      case_top "v i"
        on "None" (empty)
        on "Some a" (
          let_top "x" "read_beam a" (
            let_top "t" "case v j of None \<Rightarrow> False | Some b \<Rightarrow> read_flag b" (
              pop "i"
              \<open>pushes k (rev (map put_plan (disclose x t)))\<close>
              \<open>shift_context j (level x)\<close>))))
rtg_end

rtg_fragment make_plan :: "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> ('i,'a,scalar) phrase" where
  "make_plan i j k" ::=
    while "\<lambda>v. v i \<noteq> None" decreases "i" (\<open>plan_step i j k\<close>)
rtg_end

lemma shift_context_derives:
  assumes src: "s j = map put_flag bs" and room: "length bs < n"
  shows "derives n (shift_context j a) s [] (s(j := map put_flag (above a bs)))"
proof (cases a)
  case StayLevel then show ?thesis by (simp add: shift_context_def src[symmetric] fun_upd_idem derives.skip)
next
  case (EnterLevel t)
  then show ?thesis using scalar_put[where s=s and i=j and a="put_flag t" and n=n] room src by (simp add: shift_context_def)
next
  case LeaveLevel
  show ?thesis unfolding LeaveLevel shift_context_def nesting.case
    apply (rule derives.inspect)
    using src by (cases bs; simp add: peek_def derives.skip fun_upd_idem derives.toss)
qed

lemma plan_step_derives:
  assumes dis: "distinct [i,j,k]" and inp: "s i = put_beam x # xs" and stack: "s j = map put_flag bs"
    and space: "length bs < n" and out: "length (s k) + length (disclose x (current_tight bs)) \<le> n"
  shows "derives n (plan_step i j k) s []
     (s(i := xs, k := map put_plan (disclose x (current_tight bs)) @ s k,
        j := map put_flag (above (level x) bs)))"
proof -
  let ?ws = "map put_plan (disclose x (current_tight bs))"
  let ?t = "s(i := xs, k := ?ws @ s k)"
  have a: "derives n (Discard i) s [] (s(i := xs))" by (rule scalar_toss[where a="put_beam x"], rule inp)
  have b: "derives n (pushes k (rev ?ws)) (s(i := xs)) [] ?t"
    using pushes_derives[where s="s(i := xs)" and dst=k and xs="rev ?ws" and n=n] dis out by auto
  have c: "derives n (shift_context j (level x)) ?t [] (?t(j := map put_flag (above (level x) bs)))"
    by (rule shift_context_derives) (use stack dis space in auto)
  have e: "(case peek s j of None \<Rightarrow> False | Some b \<Rightarrow> read_flag b) = current_tight bs"
    by (simp only: peek_def stack; cases bs; simp)
  have p: "peek s i = Some (put_beam x)" by (simp add: peek_def inp)
  show ?thesis unfolding plan_step_def by (rule derives.inspect)
    (simp only: p option.case Let_def rb e derives_seq0[OF a derives_seq0[OF b c]])
qed

theorem make_plan_derives:
  assumes dis: "distinct [i,j,k]" and inp: "s i = rev (map put_beam xs)" and stack: "s j = map put_flag bs"
    and space: "length bs + length xs \<le> n" and out: "length (s k) + length ps \<le> n"
    and fold: "resolve_beams xs bs = (ps,cs)"
  shows "derives n (make_plan i j k) s [] (s(i := [], k := map put_plan ps @ s k, j := map put_flag cs))"
  using inp stack space out fold
proof (induction xs arbitrary: s bs ps rule: rev_induct)
  case Nil
  have e: "s(i := [], k := map put_plan ps @ s k, j := map put_flag cs) = s"
    using Nil.prems dis by (auto simp: fun_eq_iff)
  show ?case unfolding make_plan_def e by (rule derives.stop) (use Nil.prems in \<open>simp add: peek_def\<close>)
next
  case (snoc x xs)
  let ?w = "disclose x (current_tight bs)"
  let ?b = "above (level x) bs"
  let ?a = "rev (map put_beam xs)"
  let ?t = "s(i := ?a, k := map put_plan ?w @ s k, j := map put_flag ?b)"
  obtain qs where rec: "resolve_beams xs ?b = (qs,cs)" "ps=qs @ ?w"
    using snoc.prems(5) by (auto simp: resolve_append split: prod.splits)
  have cap: "length bs < n" "length (s k) + length ?w \<le> n"
    using snoc.prems(3,4) rec(2) by (simp_all; arith)+
  have src: "s i = put_beam x # ?a" using snoc.prems(1) by simp
  have one: "derives n (plan_step i j k) s [] ?t" by (rule plan_step_derives[OF dis src snoc.prems(2) cap])
  have space': "length ?b + length xs \<le> n" using snoc.prems(3) by (cases "level x"; simp_all)
  have room: "length (?t k) + length qs \<le> n" using dis snoc.prems(4) rec(2) by (auto; arith)
  have tail: "derives n (make_plan i j k) ?t [] (?t(i := [], k := map put_plan qs @ ?t k, j := map put_flag cs))"
    by (rule snoc.IH[of "?t" "?b" qs]) (use dis space' room rec(1) in auto)
  have e: "?t(i := [], k := map put_plan qs @ ?t k, j := map put_flag cs) =
       s(i := [], k := map put_plan ps @ s k, j := map put_flag cs)" using dis rec(2) by (auto simp: fun_eq_iff)
  show ?case unfolding make_plan_def by (rule derives_more0[OF _ one tail[unfolded e make_plan_def]])
    (use dis src in \<open>simp_all add: peek_def\<close>)
qed

end

end
