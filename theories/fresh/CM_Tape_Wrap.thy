theory CM_Tape_Wrap
  imports CM_Tape_Pieces CM_Tape_Trim
begin

datatype wrap_lane = WD | WT | WK | WBody | WOut | WA

instance wrap_lane :: finite
proof
  have e: "(UNIV :: wrap_lane set) = {WD, WT, WK, WBody, WOut, WA}" by (rule UNIV_eq_I; case_tac x; simp)
  show "finite (UNIV :: wrap_lane set)" by (subst e) simp
qed

type_synonym wrap_cell = "scalar + piece_cell"
type_synonym wrap_script = "(wrap_lane, wrap_cell) script"
type_synonym wrap_store = "wrap_lane \<Rightarrow> wrap_cell list"

definition wrap_at :: "source \<Rightarrow> source \<Rightarrow> source \<Rightarrow> piece_cell list \<Rightarrow> piece_cell list \<Rightarrow> wrap_store" where
  "wrap_at d t k b out = (\<lambda>i. case i of WD \<Rightarrow> map Inl d | WT \<Rightarrow> map Inl t | WK \<Rightarrow> map Inl k | WBody \<Rightarrow> map Inr b | WOut \<Rightarrow> map Inr out | WA \<Rightarrow> [])"

lemma wrap_at_simps [simp]:
  "wrap_at d t k b out WD = map Inl d"
  "wrap_at d t k b out WT = map Inl t"
  "wrap_at d t k b out WK = map Inl k"
  "wrap_at d t k b out WBody = map Inr b"
  "wrap_at d t k b out WOut = map Inr out"
  "wrap_at d t k b out WA = []"
  by (simp_all add: wrap_at_def)

fun wrap_body_cell :: "bool \<Rightarrow> wrap_cell \<Rightarrow> wrap_cell list" where
  "wrap_body_cell False (Inr (DoneCell x)) = [Inr (DoneCell x)]"
| "wrap_body_cell True (Inr (DoneCell (Dual a b))) = [Inr (DoneCell (Dual b b))]"
| "wrap_body_cell True (Inr (DoneCell (Plain b))) = [Inr (DoneCell (Dual b b))]"
| "wrap_body_cell _ _ = []"

fun wrap_url_cell :: "wrap_cell \<Rightarrow> wrap_cell list" where
  "wrap_url_cell (Inl c) = [Inr (DoneCell (Normal (UrlChar c)))]"
| "wrap_url_cell _ = []"

fun wrap_title_cell :: "wrap_cell \<Rightarrow> wrap_cell list" where
  "wrap_title_cell (Inl c) = [Inr (DoneCell (Normal (Glyph c)))]"
| "wrap_title_cell _ = []"

fun wrap_key_cell :: "wrap_cell \<Rightarrow> wrap_cell list" where
  "wrap_key_cell (Inl c) = [Inr (DoneCell (Citation (KeyChar c)))]"
| "wrap_key_cell _ = []"

abbreviation wrap_put where
  "wrap_put x \<equiv> Put WOut (Inr (DoneCell x))"

definition wrap_body :: "bool \<Rightarrow> wrap_script" where
  "wrap_body img = (route WBody WA (wrap_body_cell img) ;; drain WA WOut)"

definition wrap_title :: wrap_script where
  "wrap_title = Inspect (\<lambda>v. if v WT = None then Skip else
    wrap_put (Normal (Mark AttrClose)) ;; route WT WOut wrap_title_cell ;;
    wrap_put (Normal (Mark TitleOpen)))"

definition wrap :: "bool \<Rightarrow> bool \<Rightarrow> wrap_script" where
  "wrap img cite = (if cite then
    (if img then
      wrap_put (Normal (Mark ImageClose)) ;; wrap_put (Citation RefEnd) ;;
      wrap_put (Normal (Mark AttrClose)) ;; wrap_body True ;;
      wrap_put (Normal (Mark AltOpen)) ;; wrap_put (Citation KeyEnd) ;;
      route WK WOut wrap_key_cell ;; wrap_put (Normal (Mark ImageOpen))
    else
      wrap_put (Normal (Mark AnchorClose)) ;; wrap_body False ;;
      wrap_put (Normal (Mark TagEnd)) ;; wrap_put (Citation RefEnd) ;;
      wrap_put (Normal (Mark AttrClose)) ;; wrap_put (Citation KeyEnd) ;;
      route WK WOut wrap_key_cell ;; wrap_put (Normal (Mark LinkOpen)))
   else
    (if img then
      wrap_put (Normal (Mark ImageClose)) ;; wrap_title ;;
      wrap_put (Normal (Mark AttrClose)) ;; wrap_body True ;;
      wrap_put (Normal (Mark AltOpen)) ;; route WD WOut wrap_url_cell ;;
      wrap_put (Normal (Mark ImageOpen))
    else
      wrap_put (Normal (Mark AnchorClose)) ;; wrap_body False ;;
      wrap_put (Normal (Mark TagEnd)) ;; wrap_title ;;
      wrap_put (Normal (Mark AttrClose)) ;; route WD WOut wrap_url_cell ;;
      wrap_put (Normal (Mark LinkOpen))))"

end