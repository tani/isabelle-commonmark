theory Block_Bank
  imports Record_Chain Shared_Track_Relocation Line_Opening Container_Matching Leaf_Continuation
          Reference_Definitions Leaf_Lines
begin

section \<open>A single bank for the line pass\<close>

text \<open>The line and its candidate openings stay separate from an unfinished leaf.
  The matched frames are innermost first; the unmatched part faces the other
  way. A pending cut is unary. Only the skeleton and definition archive will
  survive the end of the last line.\<close>

datatype bk_lane = BkLine | BkTag | BkStarts | BkOpens | BkCursor | BkFrames | BkOuter | BkDebt | BkTree | BkDefs | BkKind | BkBody | BkWait | BkRun | BkInfo | BkText | BkA | BkB | BkC | BkD | BkE | BkF | BkG | BkH | BkI | BkJ | BkK | BkStream | BkFeed

datatype bk_cell = BkChar scalar | BkFr fr_sym | BkBeam beam | BkRef ref_symbol
  | BkLeaf leaf_tag | BkCh chain_sym | BkMat match_sym | BkToken line_token

instance bk_lane :: finite
proof
  have u: "UNIV = set [BkLine,BkTag,BkStarts,BkOpens,BkCursor,BkFrames,BkOuter,BkDebt,BkTree,BkDefs,BkKind,BkBody,BkWait,BkRun,BkInfo,BkText,BkA,BkB,BkC,BkD,BkE,BkF,BkG,BkH,BkI,BkJ,BkK,BkStream,BkFeed]"
    by (rule UNIV_eq_I; case_tac x; simp)
  show "finite (UNIV :: bk_lane set)" by (subst u) simp
qed

instance bk_cell :: finite
proof
  have u: "UNIV = range BkChar \<union> range BkFr \<union> range BkBeam \<union> range BkRef \<union>
      range BkLeaf \<union> range BkCh \<union> range BkMat \<union> range BkToken"
    by (rule UNIV_eq_I; case_tac x; simp add: image_iff)
  show "finite (UNIV :: bk_cell set)" by (subst u) simp
qed

type_synonym bk_phrase = "(bk_lane,bk_cell,scalar) phrase"
type_synonym bk_store = "(bk_lane,bk_cell) store"
type_synonym bk_tops = "(bk_lane,bk_cell) tops"

abbreviation bk_tick where "bk_tick \<equiv> BkChar (scalar_of 1)"
abbreviation bk_open where "bk_open x \<equiv> BkCh (COpen x)"
fun bk_char :: "bk_cell \<Rightarrow> scalar" where "bk_char (BkChar c) = c" | "bk_char _ = scalar_of 0"
fun bk_frame :: "bk_cell \<Rightarrow> fr_sym" where "bk_frame (BkFr f) = f" | "bk_frame _ = FSDoc"
fun bk_marker :: "bk_cell \<Rightarrow> open_symbol" where "bk_marker (BkCh (COpen x)) = x" | "bk_marker _ = QuoteOpen"
fun bk_token :: "bk_cell \<Rightarrow> line_token" where "bk_token (BkToken t) = t" | "bk_token _ = LineEnd"
fun bk_leaf_tag :: "bk_cell \<Rightarrow> leaf_tag" where "bk_leaf_tag (BkLeaf t) = t" | "bk_leaf_tag _ = EmptyLine"

interpretation bk: record_codec BkFr bk_frame "\<lambda>x. bk_open x" bk_marker BkBeam
  by unfold_locales simp_all

fun bk_ch_lane :: "chain_lane \<Rightarrow> bk_lane" where
  "bk_ch_lane ChLine = BkLine" | "bk_ch_lane ChAux = BkA" | "bk_ch_lane ChTag = BkTag"
| "bk_ch_lane ChBlanks = BkB" | "bk_ch_lane ChStarts = BkStarts" | "bk_ch_lane ChControl = BkCursor"
fun bk_ch :: "chain_sym \<Rightarrow> bk_cell" where "bk_ch (CChar c) = BkChar c" | "bk_ch x = BkCh x"
fun bk_get_ch :: "bk_cell \<Rightarrow> chain_sym" where
  "bk_get_ch (BkChar c) = CChar c" | "bk_get_ch (BkCh x) = x" | "bk_get_ch _ = COpen QuoteOpen"
fun bk_m_lane :: "match_lane \<Rightarrow> bk_lane" where
  "bk_m_lane MLine = BkLine" | "bk_m_lane MWork = BkA" | "bk_m_lane MOuter = BkOuter"
| "bk_m_lane MInner = BkFrames" | "bk_m_lane MCursor = BkCursor"
fun bk_m :: "match_sym \<Rightarrow> bk_cell" where
  "bk_m (MChar c) = BkChar c" | "bk_m (MFrame f) = BkFr f" | "bk_m x = BkMat x"
fun bk_get_m :: "bk_cell \<Rightarrow> match_sym" where
  "bk_get_m (BkChar c) = MChar c" | "bk_get_m (BkFr f) = MFrame f" | "bk_get_m (BkMat x) = x"
| "bk_get_m _ = MFrame FSDoc"

lemma bk_ch_inj: "inj bk_ch_lane"
  by (rule injI; case_tac x; case_tac y; simp)
lemma bk_ch_inverse [simp]: "bk_get_ch (bk_ch x) = x" by (cases x; simp)
lemma bk_m_inj: "inj bk_m_lane"
  by (rule injI; case_tac x; case_tac y; simp)
lemma bk_m_inverse [simp]: "bk_get_m (bk_m x) = x" by (cases x; simp)

end
