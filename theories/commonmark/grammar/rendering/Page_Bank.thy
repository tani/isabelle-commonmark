theory Page_Bank
  imports Inline_Pass Paragraph_Plan RTG.RTG_Syntax
begin

section \<open>From the reverse block skeleton to the output walk\<close>

datatype page_lane = PgTree | PgTight | PgRefs | PgPlan | PgBack | PgOut | PgField in_lane | PgPrint "unit channel"
datatype page_cell = PgBeam beam | PgFlag bool | PgWord plank | PgInner in_cell | PgPacket "unit symbol"

instance page_lane :: finite
proof
  have e: "UNIV = {PgTree,PgTight,PgRefs,PgPlan,PgBack,PgOut} \<union> range PgField \<union> range PgPrint"
    by (rule UNIV_eq_I; case_tac x; simp add: image_iff)
  show "finite (UNIV :: page_lane set)" by (subst e) simp
qed

instance page_cell :: finite
proof
  have e: "UNIV = range PgBeam \<union> range PgFlag \<union> range PgWord \<union> range PgInner \<union> range PgPacket"
    by (rule UNIV_eq_I; case_tac x; simp add: image_iff)
  show "finite (UNIV :: page_cell set)" by (subst e) simp
qed

type_synonym page_phrase = "(page_lane,page_cell,scalar) phrase"
type_synonym page_store = "(page_lane,page_cell) store"

abbreviation pg_src where "pg_src \<equiv> PgField i_src"
abbreviation pg_done where "pg_done \<equiv> PgField i_now"
abbreviation pg_archive where "pg_archive \<equiv> PgField i_archive"
abbreviation pg_ref where "pg_ref r \<equiv> PgInner (IRef r)"
abbreviation pg_char where "pg_char c \<equiv> PgInner (ISrc c)"
abbreviation pg_piece where "pg_piece a \<equiv> PgInner (i_piece a)"

fun pg_put :: "unit symbol \<Rightarrow> page_cell" where
  "pg_put (Inr (Inl r)) = pg_ref r" | "pg_put x = PgPacket x"
fun pg_get :: "page_cell \<Rightarrow> unit symbol" where
  "pg_get (PgInner (IRef r)) = sym r" | "pg_get (PgPacket x) = x" | "pg_get _ = marker"
fun pg_inner :: "page_cell \<Rightarrow> in_cell" where "pg_inner (PgInner c) = c" | "pg_inner _ = IRef RefEnd"
fun pg_beam :: "page_cell \<Rightarrow> beam" where "pg_beam (PgBeam b) = b" | "pg_beam _ = BParaStart"
fun pg_flag :: "page_cell \<Rightarrow> bool" where "pg_flag (PgFlag b) = b" | "pg_flag _ = False"

lemma pg_roundtrip [simp]: "pg_get (pg_put c) = c" by (cases c rule: pg_put.cases; simp)

text \<open>Both input tracks are top-first: the last emitted structural token
  and the last collected definition are nearest the left endmarker.\<close>

definition page_start :: "beam list \<Rightarrow> ref_symbol list \<Rightarrow> page_store" where
  "page_start tree ar = (\<lambda>_. [])(PgTree := map PgBeam tree, PgRefs := map pg_ref ar)"

definition page_at :: "plank list \<Rightarrow> ref_symbol list \<Rightarrow> source \<Rightarrow> piece_cell list \<Rightarrow> unit symbol list \<Rightarrow> page_store" where
  "page_at ps ar xs now out = (\<lambda>_. [])(PgPlan := map PgWord ps, pg_archive := map pg_ref ar,
     pg_src := map pg_char xs, pg_done := map pg_piece now, PgOut := map pg_put out)"

lemma page_rows [simp]:
  "page_at ps ar xs now out PgPlan = map PgWord ps" "page_at ps ar xs now out pg_archive = map pg_ref ar"
  "page_at ps ar xs now out pg_src = map pg_char xs" "page_at ps ar xs now out pg_done = map pg_piece now"
  "page_at ps ar xs now out PgOut = map pg_put out" "page_at ps ar xs now out PgBack = []"
  "page_at ps ar xs now out PgTree = []" "page_at ps ar xs now out PgRefs = []"
  by (simp_all add: page_at_def)

abbreviation page_live where "page_live ps ar out \<equiv> page_at ps ar [] [] out"

end
