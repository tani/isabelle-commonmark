theory Link_Wrap
  imports RTG.RTG_Syntax Inline_Pieces Two_Sided_Trimming
begin

datatype wrap_lane = WD | WT | WK | WBody | WOut | WA

instance wrap_lane :: finite
proof
  have e: "(UNIV :: wrap_lane set) = {WD, WT, WK, WBody, WOut, WA}" by (rule UNIV_eq_I; case_tac x; simp)
  show "finite (UNIV :: wrap_lane set)" by (subst e) simp
qed

type_synonym wrap_cell = "scalar + piece_cell"
type_synonym wrap_phrase = "(wrap_lane, wrap_cell,scalar) phrase"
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
  "wrap_put x \<equiv> Store WOut (Inr (DoneCell x))"

rtg_fragment wrap_body :: "bool \<Rightarrow> wrap_phrase" where
  "wrap_body img" ::=
    \<open>route WBody WA (wrap_body_cell img)\<close>
    \<open>drain WA WOut\<close>
rtg_end

rtg_fragment wrap_title :: wrap_phrase where
  "wrap_title" ::=
    if_top "\<lambda>v. v WT = None"
      (empty)
    else_top
      (\<open>wrap_put (Normal (Mark AttrClose))\<close>
       \<open>route WT WOut wrap_title_cell\<close>
       \<open>wrap_put (Normal (Mark TitleOpen))\<close>)
rtg_end

rtg_fragment wrap :: "bool \<Rightarrow> bool \<Rightarrow> wrap_phrase" where
  "wrap img cite" ::=
    when_top "cite"
      (when_top "img"
         (\<open>wrap_put (Normal (Mark ImageClose))\<close>
          \<open>wrap_put (Citation RefEnd)\<close>
          \<open>wrap_put (Normal (Mark AttrClose))\<close>
          \<open>wrap_body True\<close>
          \<open>wrap_put (Normal (Mark AltOpen))\<close>
          \<open>wrap_put (Citation KeyEnd)\<close>
          \<open>route WK WOut wrap_key_cell\<close>
          \<open>wrap_put (Normal (Mark ImageOpen))\<close>)
       otherwise_top
         (\<open>wrap_put (Normal (Mark AnchorClose))\<close>
          \<open>wrap_body False\<close>
          \<open>wrap_put (Normal (Mark TagEnd))\<close>
          \<open>wrap_put (Citation RefEnd)\<close>
          \<open>wrap_put (Normal (Mark AttrClose))\<close>
          \<open>wrap_put (Citation KeyEnd)\<close>
          \<open>route WK WOut wrap_key_cell\<close>
          \<open>wrap_put (Normal (Mark LinkOpen))\<close>))
    otherwise_top
      (when_top "img"
         (\<open>wrap_put (Normal (Mark ImageClose))\<close>
          wrap_title
          \<open>wrap_put (Normal (Mark AttrClose))\<close>
          \<open>wrap_body True\<close>
          \<open>wrap_put (Normal (Mark AltOpen))\<close>
          \<open>route WD WOut wrap_url_cell\<close>
          \<open>wrap_put (Normal (Mark ImageOpen))\<close>)
       otherwise_top
         (\<open>wrap_put (Normal (Mark AnchorClose))\<close>
          \<open>wrap_body False\<close>
          \<open>wrap_put (Normal (Mark TagEnd))\<close>
          wrap_title
          \<open>wrap_put (Normal (Mark AttrClose))\<close>
          \<open>route WD WOut wrap_url_cell\<close>
          \<open>wrap_put (Normal (Mark LinkOpen))\<close>))
rtg_end

end