theory Tape_Match
  imports Tape_Frames Tape_Terminal Tape_Trim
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

type_synonym match_script = "(match_lane,match_sym) script"
type_synonym match_store = "(match_lane,match_sym) store"

fun mchar :: "match_sym \<Rightarrow> scalar" where
  "mchar (MChar c) = c"
| "mchar _ = scalar_of 0"

definition position :: "bool \<Rightarrow> nat \<Rightarrow> match_sym" where
  "position active col = MPos active (scalar_of (col mod 4))"

definition mark_position :: "bool \<Rightarrow> nat \<Rightarrow> match_script" where
  "mark_position active col = Inspect (\<lambda>v. Put MCursor
      (position active (if v MLine = None then 0 else col)))"

definition commit_match :: "nat \<Rightarrow> match_script" where
  "commit_match col = (move1 MOuter MInner ;; mark_position True col)"

definition reject_match :: "nat \<Rightarrow> match_script" where
  "reject_match col = mark_position False col"

definition match_quote :: "nat \<Rightarrow> match_script" where
  "match_quote col = quote_probe MLine mchar col (\<lambda>z. case z of None \<Rightarrow> reject_match col
     | Some (a,pad) \<Rightarrow> enter_quote MLine MChar mchar col a ;;
          commit_match (col + a + 1 + (if pad then 1 else 0)))"

definition match_item :: "nat \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> match_script" where
  "match_item col need hc = all_probe MLine MWork (\<lambda>a. horizontal (mchar a)) (\<lambda>blank.
     if blank then (if hc then clear_stack MLine ;; commit_match 0 else reject_match col)
     else indent_probe MLine mchar col need (\<lambda>a. if a = need
        then skip_indent MLine MChar mchar col need ;; commit_match (col + need)
        else reject_match col))"

fun match_frame :: "nat \<Rightarrow> bool \<Rightarrow> fr_sym \<Rightarrow> match_script" where
  "match_frame col hc FSQuote = match_quote col"
| "match_frame col hc (FSItem k ne _ _ _) = match_item col (point k) (hc \<or> ne)"
| "match_frame col _ _ = commit_match col"

definition match_turn :: "bool \<Rightarrow> nat \<Rightarrow> match_script" where
  "match_turn leaf col = window MOuter 2 (\<lambda>w. case w of
     MFrame f # fs \<Rightarrow> match_frame col (fs \<noteq> [] \<or> leaf) f | _ \<Rightarrow> reject_match col)"

definition match_body :: "bool \<Rightarrow> match_script" where
  "match_body leaf = Inspect (\<lambda>v. case v MCursor of Some (MPos True c) \<Rightarrow>
      Toss MCursor ;; match_turn leaf (point c) | _ \<Rightarrow> Skip)"

fun match_active :: "match_sym option \<Rightarrow> bool" where
  "match_active (Some (MPos True _)) = True"
| "match_active _ = False"

definition match_loop :: "bool \<Rightarrow> match_script" where
  "match_loop leaf = Loop (Consume MOuter) (\<lambda>v. match_active (v MCursor)) (match_body leaf)"

definition match_containers :: "bool \<Rightarrow> match_script" where
  "match_containers leaf = (Put MCursor (position True 0) ;; match_loop leaf)"

end
