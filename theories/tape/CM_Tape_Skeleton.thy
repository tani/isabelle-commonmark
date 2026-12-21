theory CM_Tape_Skeleton
  imports CM_Tape_Block_Events CM_Tape_Frames
begin

section \<open>A bounded record of closed children and unfinished containers\<close>

text \<open>Each opening and closing is one symbol. Tightness becomes known at the
  closing list marker, so the later pass reads the record backwards. A
  paragraph never copies an enclosing flag. Heading and item numbers fit
  in one and two scalar digits respectively.\<close>

datatype beam = BPrint event | BSource scalar | BParaStart | BParaEnd
  | BHeadStart scalar | BHeadEnd scalar | BQuoteStart | BQuoteEnd
  | BItemStart | BItemEnd | BListStart "(scalar \<times> scalar) option" | BListEnd bool bool

instance beam :: finite
proof
  have e: "UNIV = {BParaStart,BParaEnd,BQuoteStart,BQuoteEnd,BItemStart,BItemEnd} \<union>
      range BPrint \<union> range BSource \<union> range BHeadStart \<union> range BHeadEnd \<union> range BListStart \<union>
      range (\<lambda>(a,b). BListEnd a b)"
    by (rule UNIV_eq_I; case_tac x; auto simp: image_iff)
  show "finite (UNIV :: beam set)" by (subst e) simp
qed

abbreviation b_list_start where "b_list_start st \<equiv> BListStart (map_option enc_num st)"

primrec beams :: "source block \<Rightarrow> beam list"
  and outline_beams :: "outline \<Rightarrow> beam list"
  and row_beams :: "outline list \<Rightarrow> beam list"
where
  "beams (Paragraph xs) = BParaStart # map BSource xs @ [BParaEnd]"
| "beams (Heading h xs) = BHeadStart (scalar_of h) # map BSource xs @ [BHeadEnd (scalar_of h)]"
| "beams ThematicBreak = map BPrint (block_events (\<lambda>_::source. []) False ThematicBreak)"
| "beams (CodeBlock info body) = map BPrint (block_events (\<lambda>_::source. []) False (CodeBlock info body))"
| "beams (RawBlock xs) = map BPrint (block_events (\<lambda>_::source. []) False (RawBlock xs))"
| "beams (BlockQuote bs) = BQuoteStart # outline_beams bs @ [BQuoteEnd]"
| "beams (ListBlock st tight its) = b_list_start st # row_beams its @ [BListEnd (st\<noteq>None) tight]"
| "outline_beams [] = []"
| "outline_beams (b#bs) = beams b @ outline_beams bs"
| "row_beams [] = []"
| "row_beams (bs#its) = BItemStart # outline_beams bs @ BItemEnd # row_beams its"

lemma outline_beams_append [simp]: "outline_beams (bs@cs) = outline_beams bs @ outline_beams cs"
  by (induction bs; simp_all)

lemma row_beams_append [simp]: "row_beams (bs@cs) = row_beams bs @ row_beams cs"
  by (induction bs; simp_all)

fun frame_end :: "fr_sym \<Rightarrow> beam" where
  "frame_end FSQuote = BQuoteEnd"
| "frame_end (FSList k c st older newest gap) = BListEnd (st\<noteq>None) (fr_tight (FSList k c st older newest gap))"
| "frame_end _ = BItemEnd"

end
