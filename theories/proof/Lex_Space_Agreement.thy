theory Lex_Space_Agreement
  imports CommonMark_Tape.Tape_Lex_Space CommonMark_Convert.Convert_Inline
begin

section \<open>The whitespace pass against the converter's lexeme reader\<close>

text \<open>The machine pass @{const lex_space} implements the branch of
  @{const cvi_lex} taken when the lexeme starts with a horizontal blank or a
  line feed.  The converter's pieces and previous scalar are functions of the
  finite result left on the result lane and of the first scalar.\<close>

definition lex_space_pieces :: "scalar \<Rightarrow> space_result \<Rightarrow> piece list" where
  "lex_space_pieces c r = (case r of
      Space_End \<Rightarrow> []
    | Space_Hard \<Rightarrow> [Node HardBreak]
    | Space_Soft \<Rightarrow> [Node SoftBreak]
    | Space_Literal \<Rightarrow> [cvi_text [c]])"

lemma point_cvi_scalar [simp]:
  "point cvi_tick = 96" "point cvi_bslash = 92" "point cvi_amp = 38" "point cvi_lt = 60"
  "point cvi_star = 42" "point cvi_under = 95" "point cvi_lf = 10" "point cvi_sp = 32"
  by (simp_all add: cvi_tick_def cvi_bslash_def cvi_amp_def cvi_lt_def cvi_star_def
      cvi_under_def cvi_lf_def cvi_sp_def point_scalar_of scalar_valid_def)

lemma cvi_lf_iff: "d = cvi_lf \<longleftrightarrow> point d = 10"
  by (simp add: point_inject[symmetric])

lemma cvi_sp_iff: "d = cvi_sp \<longleftrightarrow> point d = 32"
  by (simp add: point_inject[symmetric])

lemma cvi_hard_space_hard: "cvi_hard h = space_hard h"
proof (cases "rev h")
  case Nil then show ?thesis by (simp add: cvi_hard_def space_hard_def space_pair_def)
next
  case (Cons a l)
  show ?thesis
  proof (cases l)
    case Nil then show ?thesis using Cons by (simp add: cvi_hard_def space_hard_def space_pair_def)
  next
    case (Cons b l')
    then show ?thesis using \<open>rev h = a # l\<close>
      by (simp add: cvi_hard_def space_hard_def space_pair_def cvi_sp_iff numeral_2_eq_2)
  qed
qed

lemma lex_space_prev_cvi [simp]:
  "lex_space_prev c Space_Hard = cvi_lf" "lex_space_prev c Space_Soft = cvi_lf"
  "lex_space_prev c Space_End = c" "lex_space_prev c Space_Literal = c"
  by (simp_all add: lex_space_prev_def cvi_lf_def)

lemma lex_space_cvi_lex:
  assumes lead: "horizontal c \<or> c = cvi_lf"
  shows "cvi_lex q (c # r) =
    (lex_space_pieces c (fst (lex_space_of (c # r))),
     Some (lex_space_prev c (fst (lex_space_of (c # r)))),
     snd (lex_space_of (c # r)))"
proof -
  have pc: "point c = 32 \<or> point c = 9 \<or> point c = 10"
    using lead by (auto simp: horizontal_def)
  have ne: "c \<noteq> cvi_tick" "c \<noteq> cvi_bslash" "c \<noteq> cvi_amp" "c \<noteq> cvi_lt"
      "c \<noteq> cvi_star" "c \<noteq> cvi_under"
    using pc by (auto simp: point_inject[symmetric])
  have unf: "cvi_lex q (c # r) = (case dropWhile horizontal (c # r) of
      [] \<Rightarrow> ([], Some c, [])
    | d # r' \<Rightarrow> if d = cvi_lf
        then ([Node (if cvi_hard (takeWhile horizontal (c # r)) then HardBreak else SoftBreak)],
              Some cvi_lf, dropWhile horizontal r')
        else ([cvi_text [c]], Some c, r))"
    using lead ne by (simp add: cvi_lex_def Let_def del: entity_at.simps)
  show ?thesis
  proof (cases "dropWhile horizontal (c # r)")
    case Nil
    then show ?thesis using unf
      by (simp add: lex_space_of_def lex_space_pieces_def)
  next
    case (Cons d t)
    show ?thesis
    proof (cases "point d = 10")
      case True
      then show ?thesis using unf Cons
        by (simp add: lex_space_of_def lex_space_pieces_def cvi_lf_iff
            cvi_hard_space_hard del: dropWhile.simps takeWhile.simps split: if_splits)
    next
      case False
      then show ?thesis using unf Cons
        by (simp add: lex_space_of_def lex_space_pieces_def cvi_lf_iff
            del: dropWhile.simps takeWhile.simps)
    qed
  qed
qed

text \<open>The end-to-end statement: from the encoded text on lane @{text i}, the pass
  leaves on @{text u} the code of one finite result and on @{text i} exactly the
  text that @{const cvi_lex} leaves; the converter's pieces and previous scalar
  are determined by that result.  The rest is strictly shorter, so the caller's
  measure decreases.\<close>

theorem lex_space_cvi_lex_runs:
  assumes lead: "horizontal c \<or> c = cvi_lf"
    and dis: "i \<noteq> j" "i \<noteq> u" "j \<noteq> u"
    and dec: "\<And>x. dec (enc x) = x"
    and input: "s i = map enc (c # r)" and work: "s j = []" and out: "s u = []"
    and room: "length (s i) \<le> n" and pos: "0 < n"
  obtains res rest where
    "cvi_lex q (c # r) = (lex_space_pieces c res, Some (lex_space_prev c res), rest)"
    "length rest < length (c # r)"
    "runs n (lex_space i j u dec code) s []
      (s(i := map enc rest, u := [code res]))"
proof -
  show thesis
    by (rule that[of "fst (lex_space_of (c # r))" "snd (lex_space_of (c # r))"])
       (rule lex_space_cvi_lex[OF lead], rule lex_space_of_shorter, simp,
        rule lex_space_runs[OF dis dec input work out room pos])
qed

end