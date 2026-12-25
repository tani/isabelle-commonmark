theory Inline_Bank
  imports Shared_Track_Relocation Lexeme_Dispatch Shortcut_Link Bracket_Stack Delimiter_Resolution
    Link_Tail_Search Link_Wrap
begin

section \<open>Shared tracks for a complete inline field\<close>

datatype in_lane = IL lx_lane | IB b_lane | IC clock_lane | IE e_lane | IFt ft_lane | IW wrap_lane
datatype in_cell = ISrc scalar | IRef ref_symbol | IStack b_cell | IClock clock_cell | ILex lx_letter

instance in_lane :: finite
proof
  have u: "UNIV = range IL \<union> range IB \<union> range IC \<union> range IE \<union> range IFt \<union> range IW"
    by (rule UNIV_eq_I; case_tac x; simp add: image_iff)
  show "finite (UNIV :: in_lane set)" by (subst u) simp
qed

instance in_cell :: finite
proof
  have u: "UNIV = range ISrc \<union> range IRef \<union> range IStack \<union> range IClock \<union> range ILex"
    by (rule UNIV_eq_I; case_tac x; simp add: image_iff)
  show "finite (UNIV :: in_cell set)" by (subst u) simp
qed

type_synonym in_phrase = "(in_lane,in_cell,scalar) phrase"
type_synonym in_store = "(in_lane,in_cell) store"

abbreviation i_piece where "i_piece x \<equiv> IStack (BP x)"
abbreviation i_now where "i_now \<equiv> IB BNow"
abbreviation i_src where "i_src \<equiv> IL LSrc"
abbreviation i_prev where "i_prev \<equiv> IL LPrev"
abbreviation i_tmp where "i_tmp \<equiv> IL LOut"
abbreviation i_acc where "i_acc \<equiv> IB BAcc"
abbreviation i_archive where "i_archive \<equiv> IFt FtArchive"
abbreviation i_flag where "i_flag \<equiv> IFt (FtTL TlFlag)"
abbreviation i_dest where "i_dest \<equiv> IFt (FtTL TlDest)"
abbreviation i_title where "i_title \<equiv> IFt (FtTL TlTitle)"
abbreviation i_key where "i_key \<equiv> IFt (FtTL TlKey)"

fun i_lx :: "lx_letter \<Rightarrow> in_cell" where
  "i_lx (LChar c) = ISrc c" | "i_lx (LPiece p) = i_piece p" | "i_lx x = ILex x"
fun i_get_lx :: "in_cell \<Rightarrow> lx_letter" where
  "i_get_lx (ISrc c) = LChar c" | "i_get_lx (IStack (BP p)) = LPiece p" | "i_get_lx (ILex x) = x"
| "i_get_lx _ = LPiece Bottom"

fun i_get_b :: "in_cell \<Rightarrow> b_cell" where "i_get_b (IStack c) = c" | "i_get_b _ = BP Bottom"
fun i_get_e :: "in_cell \<Rightarrow> piece_cell" where "i_get_e (IStack (BP p)) = p" | "i_get_e _ = Bottom"
fun i_get_w :: "in_cell \<Rightarrow> wrap_cell" where
  "i_get_w (ISrc c) = Inl c" | "i_get_w (IStack (BP p)) = Inr p" | "i_get_w _ = Inr Bottom"
fun i_get_f :: "in_cell \<Rightarrow> ft_cell" where
  "i_get_f (ISrc c) = Inl c" | "i_get_f (IRef r) = Inr r" | "i_get_f _ = Inr RefEnd"
fun i_ck :: "clock_cell \<Rightarrow> in_cell" where "i_ck (CkChar c) = ISrc c" | "i_ck x = IClock x"
fun i_get_ck :: "in_cell \<Rightarrow> clock_cell" where
  "i_get_ck (ISrc c) = CkChar c" | "i_get_ck (IClock x) = x" | "i_get_ck _ = CkEnd"

abbreviation i_ft where "i_ft \<equiv> case_sum ISrc IRef"
abbreviation i_wrap where "i_wrap \<equiv> case_sum ISrc i_piece"

fun i_e_lane :: "e_lane \<Rightarrow> in_lane" where "i_e_lane EInput = i_now" | "i_e_lane i = IE i"
fun i_c_lane :: "clock_lane \<Rightarrow> in_lane" where "i_c_lane CkIn = i_src" | "i_c_lane i = IC i"
definition i_f_lane :: "ft_lane \<Rightarrow> in_lane" where "i_f_lane i = (if i = FtTL TlSrc then i_src else IFt i)"
fun i_w_lane :: "wrap_lane \<Rightarrow> in_lane" where
  "i_w_lane WD = i_dest" | "i_w_lane WT = i_title" | "i_w_lane WK = i_key"
| "i_w_lane WBody = i_now" | "i_w_lane WOut = i_tmp" | "i_w_lane WA = IW WA"
fun i_join_lane :: "b_lane \<Rightarrow> in_lane" where "i_join_lane BNow = i_tmp" | "i_join_lane i = IB i"

lemma i_inj: "inj IL" "inj IB" "inj i_e_lane" "inj i_c_lane" "inj i_f_lane" "inj i_w_lane" "inj i_join_lane"
  unfolding inj_def i_f_lane_def
  by simp_all (intro allI; rename_tac x y; case_tac x; case_tac y; simp)+

lemma i_decode_l [simp]: "i_get_lx (i_lx a) = a" by (cases a; simp)
lemma i_decode_c [simp]: "i_get_ck (i_ck b) = b" by (cases b; simp)
lemma i_decode_f [simp]: "i_get_f (i_ft c) = c" by (cases c; simp)
lemma i_decode_w [simp]: "i_get_w (i_wrap d) = d" by (cases d; simp)

abbreviation use_lx where "use_lx \<equiv> relocate IL i_lx i_get_lx"
abbreviation use_b where "use_b \<equiv> relocate IB IStack i_get_b"
abbreviation use_e where "use_e \<equiv> relocate i_e_lane i_piece i_get_e"
abbreviation use_ck where "use_ck \<equiv> relocate i_c_lane i_ck i_get_ck"
abbreviation use_ft where "use_ft \<equiv> relocate i_f_lane i_ft i_get_f"
abbreviation use_wrap where "use_wrap \<equiv> relocate i_w_lane i_wrap i_get_w"
abbreviation join_tmp where "join_tmp \<equiv> relocate i_join_lane IStack i_get_b"

fun i_pr :: "scalar option \<Rightarrow> in_cell list" where "i_pr None = []" | "i_pr (Some c) = [ISrc c]"

definition i_full :: "source \<Rightarrow> scalar option \<Rightarrow> ref_symbol list \<Rightarrow> clock_cell list \<Rightarrow> b_cell list \<Rightarrow> piece_cell list \<Rightarrow>
     source \<Rightarrow> source \<Rightarrow> source \<Rightarrow> in_store" where
  "i_full xs q ar ws zs now d t k = (\<lambda>_. [])(i_src := map ISrc xs, i_prev := i_pr q,
     i_archive := map IRef ar, IC CkLine := map i_ck ws, i_acc := map IStack zs, i_now := map i_piece now,
     i_dest := map ISrc d, i_title := map ISrc t, i_key := map ISrc k)"

abbreviation i_at where "i_at xs q ar ws zs now \<equiv> i_full xs q ar ws zs now [] [] []"
abbreviation i_live where "i_live xs q ar ws zs \<equiv> i_at xs q ar ws zs []"

lemma i_rows [simp]:
  "i_full xs q ar ws zs now d t k i_src = map ISrc xs"
  "i_full xs q ar ws zs now d t k i_prev = i_pr q"
  "i_full xs q ar ws zs now d t k i_archive = map IRef ar"
  "i_full xs q ar ws zs now d t k (IC CkLine) = map i_ck ws"
  "i_full xs q ar ws zs now d t k i_acc = map IStack zs"
  "i_full xs q ar ws zs now d t k i_now = map i_piece now"
  "i_full xs q ar ws zs now d t k i_dest = map ISrc d"
  "i_full xs q ar ws zs now d t k i_title = map ISrc t"
  "i_full xs q ar ws zs now d t k i_key = map ISrc k"
  "i_full xs q ar ws zs now d t k i_tmp = []"
  "i_full xs q ar ws zs now d t k i_flag = []"
  "i_full xs q ar ws zs now d t k (IFt FtHit) = []"
  "i_full xs q ar ws zs now d t k (IC CkOut) = []"
  by (simp_all add: i_full_def)

end
