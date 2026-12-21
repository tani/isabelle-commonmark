theory CM_Tape_Tag
  imports CM_Tape_Automaton CM_Tape_HTML_Prefix
begin

section \<open>Finite control for HTML tags (CommonMark 6.6)\<close>

text \<open>A gap can lead to a new attribute, an equals sign, a value, or
  the end of a closing tag. Keeping these contexts separate lets the
  machine consume whitespace once, even before an absent equals sign.
  The bits on GapState remember a line ending and any separator.\<close>

datatype gap_kind = OpenGap | CloseGap | AttrGap | ValueGap

datatype tag_state = TagStart bool | SlashState | FirstName bool | MoreName bool
  | MoreAttr | QuotedValue bool | BareValue | GapState gap_kind bool bool | EndSlash

instance gap_kind :: finite
proof
  have "UNIV = {OpenGap, CloseGap, AttrGap, ValueGap}" by (auto; case_tac x; auto)
  then show "finite (UNIV :: gap_kind set)" by (metis finite.insertI finite.emptyI)
qed

instance tag_state :: finite
proof
  have univ: "UNIV = {SlashState,MoreAttr,BareValue,EndSlash} \<union> range TagStart \<union> range FirstName \<union>
      range MoreName \<union> range QuotedValue \<union> range (\<lambda>(k,a,b). GapState k a b)"
  proof (rule UNIV_eq_I)
    fix x show "x \<in> {SlashState,MoreAttr,BareValue,EndSlash} \<union> range TagStart \<union> range FirstName \<union>
      range MoreName \<union> range QuotedValue \<union> range (\<lambda>(k,a,b). GapState k a b)"
      by (cases x) (auto simp: image_iff)
  qed
  show "finite (UNIV :: tag_state set)" by (subst univ) simp
qed

definition attr_head :: "scalar \<Rightarrow> bool" where
  "attr_head c \<longleftrightarrow> ascii_alpha c \<or> c = scalar_of 95 \<or> c = scalar_of 58"

definition attr_more :: "scalar \<Rightarrow> bool" where
  "attr_more c \<longleftrightarrow> ascii_alnum c \<or> c \<in> {scalar_of 95,scalar_of 46,scalar_of 58,scalar_of 45}"

definition unquoted :: "scalar \<Rightarrow> bool" where
  "unquoted c \<longleftrightarrow> \<not> horizontal c \<and> c \<notin> {scalar_of 10,scalar_of 34,scalar_of 39,
      scalar_of 61,scalar_of 60,scalar_of 62,scalar_of 96}"

definition tag_end_edge :: "scalar \<Rightarrow> tag_state edge" where
  "tag_end_edge c = (if c = scalar_of 62 then LastEdge
    else if c = scalar_of 47 then NextEdge EndSlash else FailEdge)"

definition field_edge :: "bool \<Rightarrow> scalar \<Rightarrow> tag_state edge" where
  "field_edge sep c = (if sep \<and> attr_head c then NextEdge MoreAttr else tag_end_edge c)"

definition value_edge :: "scalar \<Rightarrow> tag_state edge" where
  "value_edge c = (if c = scalar_of 34 \<or> c = scalar_of 39 then NextEdge (QuotedValue (c = scalar_of 34))
      else if unquoted c then NextEdge BareValue else FailEdge)"

fun nonblank_edge :: "gap_kind \<Rightarrow> bool \<Rightarrow> scalar \<Rightarrow> tag_state edge" where
  "nonblank_edge OpenGap sep c = field_edge sep c"
| "nonblank_edge CloseGap sep c = (if c = scalar_of 62 then LastEdge else FailEdge)"
| "nonblank_edge AttrGap sep c = (if c = scalar_of 61 then NextEdge (GapState ValueGap False False)
      else field_edge sep c)"
| "nonblank_edge ValueGap sep c = value_edge c"

definition gap_edge :: "gap_kind \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> scalar \<Rightarrow> tag_state edge" where
  "gap_edge k lf sep c = (if horizontal c then NextEdge (GapState k lf True)
     else if \<not> lf \<and> c = scalar_of 10 then NextEdge (GapState k True True)
     else nonblank_edge k sep c)"

fun tag_edge :: "tag_state \<Rightarrow> scalar \<Rightarrow> tag_state edge" where
  "tag_edge (TagStart close) c = (if c \<noteq> scalar_of 60 then FailEdge
    else NextEdge (if close then SlashState else FirstName False))"
| "tag_edge SlashState c = (if c = scalar_of 47 then NextEdge (FirstName True) else FailEdge)"
| "tag_edge (FirstName close) c = (if ascii_alpha c then NextEdge (MoreName close) else FailEdge)"
| "tag_edge (MoreName close) c = (if tape_tagch c then NextEdge (MoreName close)
    else gap_edge (if close then CloseGap else OpenGap) False False c)"
| "tag_edge MoreAttr c = (if attr_more c then NextEdge MoreAttr else gap_edge AttrGap False False c)"
| "tag_edge BareValue c = (if unquoted c then NextEdge BareValue else gap_edge OpenGap False False c)"
| "tag_edge (QuotedValue dq) c = (if c = (if dq then scalar_of 34 else scalar_of 39)
    then NextEdge (GapState OpenGap False False) else NextEdge (QuotedValue dq))"
| "tag_edge (GapState k lf sep) c = gap_edge k lf sep c"
| "tag_edge EndSlash c = (if c = scalar_of 62 then LastEdge else FailEdge)"

definition tag_scan :: "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> (tag_state \<Rightarrow> 'a) \<Rightarrow> ('a \<Rightarrow> tag_state) \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow> bool \<Rightarrow>
    ('i,'a) script" where
  "tag_scan i j u put get dec close = automaton i j u put get (\<lambda>q a. tag_edge q (dec a)) (TagStart close)"

end
