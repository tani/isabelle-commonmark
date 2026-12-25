theory Container_Matching
  imports RTG.RTG_Syntax Container_Frames Leaf_Classification Two_Sided_Trimming
begin

section \<open>Matching open containers, outermost first\<close>

text \<open>Unmatched and matched frames reside on opposite stacks, so the
  split between them records the match depth. A frame is moved only
  after a successful prefix test. The next frame and the open-leaf bit
  suffice to distinguish an empty item from a nonempty one.\<close>

datatype match_lane = MLine | MWork | MOuter | MInner | MCursor
datatype match_sym = MChar scalar | MFrame fr_sym | MPos bool scalar

instance match_lane :: finite
proof
  have e: "UNIV = {MLine,MWork,MOuter,MInner,MCursor}" by (rule UNIV_eq_I; case_tac x; simp)
  show "finite (UNIV :: match_lane set)" by (subst e) simp
qed

instance match_sym :: finite
proof
  have e: "UNIV = range MChar \<union> range MFrame \<union> range (\<lambda>(a,b). MPos a b)"
    by (rule UNIV_eq_I; case_tac x; auto simp: image_iff)
  show "finite (UNIV :: match_sym set)" by (subst e) simp
qed

type_synonym match_phrase = "(match_lane,match_sym,scalar) phrase"
type_synonym match_store = "(match_lane,match_sym) store"

fun mchar :: "match_sym \<Rightarrow> scalar" where
  "mchar (MChar c) = c"
| "mchar _ = scalar_of 0"

definition position :: "bool \<Rightarrow> nat \<Rightarrow> match_sym" where
  "position active col = MPos active (scalar_of (col mod 4))"

rtg_fragment mark_position :: "bool \<Rightarrow> nat \<Rightarrow> match_phrase" where
  "mark_position active col" ::=
    inspect "v" (
      push "MCursor" "position active (if v MLine = None then 0 else col)")
  rtg_end

rtg_fragment commit_match :: "nat \<Rightarrow> match_phrase" where
  "commit_match col" ::= \<open>move1 MOuter MInner\<close> \<open>mark_position True col\<close>
  rtg_end

rtg_fragment reject_match :: "nat \<Rightarrow> match_phrase" where
  "reject_match col" ::= \<open>mark_position False col\<close>
  rtg_end

rtg_fragment match_quote :: "nat \<Rightarrow> match_phrase" where
  "match_quote col" ::=
    bind_top "quote_probe MLine mchar col" "z" (
      case_top "z"
        on "None" (\<open>reject_match col\<close>)
        on "Some (a,pad)" (
          \<open>enter_quote MLine MChar mchar col a\<close>
          \<open>commit_match (col + a + 1 + (if pad then 1 else 0))\<close>))
  rtg_end

rtg_fragment match_item :: "nat \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> match_phrase" where
  "match_item col need hc" ::=
    bind_top "all_probe MLine MWork (\<lambda>a. horizontal (mchar a))" "blank" (
      when_top "blank" (
        when_top "hc" (\<open>clear_stack MLine\<close> \<open>commit_match 0\<close>)
        otherwise_top (\<open>reject_match col\<close>))
      otherwise_top (
        bind_top "indent_probe MLine mchar col need" "a" (
          when_top "a = need" (
            \<open>skip_indent MLine MChar mchar col need\<close>
            \<open>commit_match (col + need)\<close>)
          otherwise_top (\<open>reject_match col\<close>))))
  rtg_end

fun match_frame :: "nat \<Rightarrow> bool \<Rightarrow> fr_sym \<Rightarrow> match_phrase" where
  "match_frame col hc FSQuote = match_quote col"
| "match_frame col hc (FSItem k ne _ _ _) = match_item col (point k) (hc \<or> ne)"
| "match_frame col _ _ = commit_match col"

rtg_fragment match_turn :: "bool \<Rightarrow> nat \<Rightarrow> match_phrase" where
  "match_turn leaf col" ::=
    bind_top "window MOuter 2" "w" (
      case_top "w"
        on "MFrame f # fs" (\<open>match_frame col (fs \<noteq> [] \<or> leaf) f\<close>)
        on "_" (\<open>reject_match col\<close>))
  rtg_end

rtg_fragment match_body :: "bool \<Rightarrow> match_phrase" where
  "match_body leaf" ::=
    inspect "v" (
      case_top "v MCursor"
        on "Some (MPos True c)" (
          pop "MCursor"
          \<open>match_turn leaf (point c)\<close>)
        on "_" (empty))
  rtg_end

fun match_active :: "match_sym option \<Rightarrow> bool" where
  "match_active (Some (MPos True _)) = True"
| "match_active _ = False"

rtg_fragment match_loop :: "bool \<Rightarrow> match_phrase" where
  "match_loop leaf" ::=
    while "\<lambda>v. match_active (v MCursor)" decreases "MOuter" (\<open>match_body leaf\<close>)
  rtg_end

rtg_fragment match_containers :: "bool \<Rightarrow> match_phrase" where
  "match_containers leaf" ::=
    push "MCursor" "position True 0"
    \<open>match_loop leaf\<close>
  rtg_end

end
