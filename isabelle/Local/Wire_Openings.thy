theory Wire_Openings
imports Wire_Columns Wire_Lists Wire_Markup Wire_Entity
begin

section \<open>Block opening decisions\<close>

text \<open>The projections of each tagged record are total. A field unused
by a constructor has a fixed default, so inspecting a tag requires no
partial selectors. The input line and glyphs are never duplicated among
two fields of the same record.\<close>

fun endFieldsW :: "htmlEnd \<Rightarrow> nat \<times> glyphs" where
 "endFieldsW Verbatim = (0,[])"
| "endFieldsW (Until p) = (1,p)"
| "endFieldsW UntilBlank = (2,[])"

instantiation htmlEnd :: coded
begin
definition wire_htmlEnd where "wire e = wire (endFieldsW e)"
instance ..
end

lemma C_endFieldsW [wired]: "C A f \<Longrightarrow> C A (\<lambda>s. endFieldsW (f s))"
 unfolding wire_htmlEnd_def by assumption

lemma C_Until [wired]: "C A f \<Longrightarrow> C A (\<lambda>s. Until (f s))"
 unfolding wire_htmlEnd_def endFieldsW.simps by wire

lemma C_case_htmlEnd [wired]:
 assumes e: "C A e" and v: "C A v" and u: "C A (\<lambda>s. u s (snd (endFieldsW (e s))))" and b: "C A b"
 shows "C A (\<lambda>s. case e s of Verbatim \<Rightarrow> v s | Until p \<Rightarrow> u s p | UntilBlank \<Rightarrow> b s)"
proof -
 have sel: "C A (\<lambda>s. if fst (endFieldsW (e s)) = 0 then v s
     else if fst (endFieldsW (e s)) = 1 then u s (snd (endFieldsW (e s))) else b s)"
   by (wire e v u b)
 show ?thesis by (rule builds_change[OF sel], rename_tac s, case_tac "e s") simp_all
qed

fun literalFieldsW :: "literal \<Rightarrow> nat \<times> nat \<times> nat \<times> nat \<times> glyphs \<times> htmlEnd" where
 "literalFieldsW Indented = (0,0,0,0,[],Verbatim)"
| "literalFieldsW (Fenced c k i xs) = (1,c,k,i,xs,Verbatim)"
| "literalFieldsW (HtmlBlock h) = (2,0,0,0,[],h)"

instantiation literal :: coded
begin
definition wire_literal where "wire a = wire (literalFieldsW a)"
instance ..
end

lemma C_literalFieldsW [wired]: "C A f \<Longrightarrow> C A (\<lambda>s. literalFieldsW (f s))"
 unfolding wire_literal_def by assumption

lemma C_Fenced [wired]:
 "C A c \<Longrightarrow> C A k \<Longrightarrow> C A i \<Longrightarrow> C A xs \<Longrightarrow> C A (\<lambda>s. Fenced (c s) (k s) (i s) (xs s))"
 unfolding wire_literal_def literalFieldsW.simps by wire

lemma C_HtmlBlock [wired]: "C A h \<Longrightarrow> C A (\<lambda>s. HtmlBlock (h s))"
 unfolding wire_literal_def literalFieldsW.simps by wire

abbreviation fenceMarkW where "fenceMarkW a \<equiv> fst (snd (literalFieldsW a))"
abbreviation fenceCountW where "fenceCountW a \<equiv> fst (snd (snd (literalFieldsW a)))"
abbreviation fenceIndentW where "fenceIndentW a \<equiv> fst (snd (snd (snd (literalFieldsW a))))"
abbreviation fenceInfoW where "fenceInfoW a \<equiv> fst (snd (snd (snd (snd (literalFieldsW a)))))"
abbreviation htmlEndW where "htmlEndW a \<equiv> snd (snd (snd (snd (snd (literalFieldsW a)))))"

lemma C_case_literal [wired]:
 assumes a: "C A a" and i: "C A i"
   and f: "C A (\<lambda>s. f s (fenceMarkW (a s)) (fenceCountW (a s))
       (fenceIndentW (a s)) (fenceInfoW (a s)))"
   and h: "C A (\<lambda>s. h s (htmlEndW (a s)))"
 shows "C A (\<lambda>s. case a s of Indented \<Rightarrow> i s | Fenced c k n xs \<Rightarrow> f s c k n xs | HtmlBlock e \<Rightarrow> h s e)"
proof -
 have sel: "C A (\<lambda>s. if fst (literalFieldsW (a s)) = 0 then i s
     else if fst (literalFieldsW (a s)) = 1 then
       f s (fenceMarkW (a s)) (fenceCountW (a s)) (fenceIndentW (a s)) (fenceInfoW (a s))
     else h s (htmlEndW (a s)))" by (wire a i f h)
 show ?thesis by (rule builds_change[OF sel], rename_tac s, case_tac "a s") simp_all
qed

fun openerFieldsW :: "opener \<Rightarrow> nat \<times> literal \<times> line \<times> nat \<times> nat option \<times> nat \<times> glyphs" where
 "openerFieldsW BlankLine = (0,Indented,Line 0 [],0,None,0,[])"
| "openerFieldsW (Literal a) = (1,a,Line 0 [],0,None,0,[])"
| "openerFieldsW (Quoted q) = (2,Indented,q,0,None,0,[])"
| "openerFieldsW (Heading k xs) = (3,Indented,Line 0 [],k,None,0,xs)"
| "openerFieldsW (Underline k) = (4,Indented,Line 0 [],k,None,0,[])"
| "openerFieldsW RuleLine = (5,Indented,Line 0 [],0,None,0,[])"
| "openerFieldsW (Item c a w q) = (6,Indented,q,c,a,w,[])"
| "openerFieldsW Prose = (7,Indented,Line 0 [],0,None,0,[])"

instantiation opener :: coded
begin
definition wire_opener where "wire a = wire (openerFieldsW a)"
instance ..
end

lemma C_openerFieldsW [wired]: "C A f \<Longrightarrow> C A (\<lambda>s. openerFieldsW (f s))"
 unfolding wire_opener_def by assumption

lemma C_Literal [wired]: "C A a \<Longrightarrow> C A (\<lambda>s. Literal (a s))"
 unfolding wire_opener_def openerFieldsW.simps by wire

lemma C_Quoted [wired]: "C A q \<Longrightarrow> C A (\<lambda>s. Quoted (q s))"
 unfolding wire_opener_def openerFieldsW.simps by wire

lemma C_Heading [wired]: "C A k \<Longrightarrow> C A xs \<Longrightarrow> C A (\<lambda>s. Heading (k s) (xs s))"
 unfolding wire_opener_def openerFieldsW.simps by wire

lemma C_Underline [wired]: "C A k \<Longrightarrow> C A (\<lambda>s. Underline (k s))"
 unfolding wire_opener_def openerFieldsW.simps by wire

lemma C_Item [wired]:
 "C A c \<Longrightarrow> C A a \<Longrightarrow> C A w \<Longrightarrow> C A q \<Longrightarrow> C A (\<lambda>s. Item (c s) (a s) (w s) (q s))"
 unfolding wire_opener_def openerFieldsW.simps by wire

abbreviation opTagW where "opTagW p \<equiv> fst (openerFieldsW p)"
abbreviation opLitW where "opLitW p \<equiv> fst (snd (openerFieldsW p))"
abbreviation opLineW where "opLineW p \<equiv> fst (snd (snd (openerFieldsW p)))"
abbreviation opNumW where "opNumW p \<equiv> fst (snd (snd (snd (openerFieldsW p))))"
abbreviation opStartW where "opStartW p \<equiv> fst (snd (snd (snd (snd (openerFieldsW p)))))"
abbreviation opWidthW where "opWidthW p \<equiv> fst (snd (snd (snd (snd (snd (openerFieldsW p))))))"
abbreviation opTextW where "opTextW p \<equiv> snd (snd (snd (snd (snd (snd (openerFieldsW p))))))"

lemma C_case_opener [wired]:
 assumes p: "C A p" and b: "C A b" and a: "C A (\<lambda>s. a s (opLitW (p s)))"
   and q: "C A (\<lambda>s. q s (opLineW (p s)))" and h: "C A (\<lambda>s. h s (opNumW (p s)) (opTextW (p s)))"
   and u: "C A (\<lambda>s. u s (opNumW (p s)))" and r: "C A r"
   and i: "C A (\<lambda>s. i s (opNumW (p s)) (opStartW (p s)) (opWidthW (p s)) (opLineW (p s)))"
   and z: "C A z"
 shows "C A (\<lambda>s. case p s of BlankLine \<Rightarrow> b s | Literal x \<Rightarrow> a s x | Quoted l \<Rightarrow> q s l
    | Heading n xs \<Rightarrow> h s n xs | Underline n \<Rightarrow> u s n | RuleLine \<Rightarrow> r s
    | Item c start w l \<Rightarrow> i s c start w l | Prose \<Rightarrow> z s)"
proof -
 have sel: "C A (\<lambda>s. if opTagW (p s)=0 then b s
     else if opTagW (p s)=1 then a s (opLitW (p s))
     else if opTagW (p s)=2 then q s (opLineW (p s))
     else if opTagW (p s)=3 then h s (opNumW (p s)) (opTextW (p s))
     else if opTagW (p s)=4 then u s (opNumW (p s))
     else if opTagW (p s)=5 then r s
     else if opTagW (p s)=6 then i s (opNumW (p s)) (opStartW (p s)) (opWidthW (p s)) (opLineW (p s))
     else z s)" by (wire p b a q h u r i z)
 show ?thesis by (rule builds_change[OF sel], rename_tac s, case_tac "p s") simp_all
qed

section \<open>Recognition of the line prefixes\<close>

lemma C_marker_number:
 assumes "C A xs"
 shows "C A (\<lambda>s. number 10 (takeWhile digit (take 10 (xs s))))"
 unfolding number_def
 by (rule C_ref_digitsL[where k=10]) (wire, wire assms, rule entity_prefix_lengthL)

lemma C_start_one:
 fixes n :: "'s \<Rightarrow> nat option"
 assumes "C A n"
 shows "C A (\<lambda>s. n s = Some 1)"
 by (rule builds_change[OF C_if[OF C_none[OF assms] C_const[where a=False]
          C_eq_nat[OF C_the[OF assms] C_const[where a=1]]]],
     rename_tac s, case_tac "n s") simp_all

lemma C_listMarker [wired]:
 "C A l \<Longrightarrow> C A r \<Longrightarrow> C A (\<lambda>s. listMarker (l s) (r s))"
 unfolding listMarker_def by (wire C_start_one C_marker_number)

lemma C_atx [wired]: "C A xs \<Longrightarrow> C A (\<lambda>s. atx (xs s))"
 unfolding atx_def by wire

lemma C_fence [wired]:
 "C A i \<Longrightarrow> C A xs \<Longrightarrow> C A (\<lambda>s. fence t (i s) (xs s))"
 unfolding fence_def by (wire C_takeWhile[where p="(=)"])

lemma C_setext [wired]:
 "C A a \<Longrightarrow> C A xs \<Longrightarrow> C A (\<lambda>s. setext (a s) (xs s))"
 unfolding setext_def by (wire C_dropWhile[where p="(=)"])

lemma C_thematic [wired]:
 "C A xs \<Longrightarrow> C A (\<lambda>s. thematic (xs s))"
 unfolding thematic_def
 by (wire C_filter[where p="(=)"] C_list_all[where p="\<lambda>c d. c=d \<or> horizontal d"])

section \<open>Termination of HTML blocks\<close>

text \<open>The closing delimiter of an HTML block may be supplied on the
work tape. While searching, each iteration retains the delimiter and
drops one character from the remaining input.\<close>

lemma C_through_word [wired]:
 assumes xs: "C A xs" and stop: "C A p"
 shows "C A (\<lambda>s. through (xs s) (p s))"
proof -
 let ?step = "\<lambda>s::glyphs \<times> glyphs.
    if fst s=[] then Inl None else if begins (snd s) (fst s)
    then Inl (Some (drop (length (snd s)) (fst s))) else Inr (tl (fst s),snd s)"
 let ?f = "\<lambda>s::glyphs \<times> glyphs. through (fst s) (snd s)"
 have step: "C wire ?step" by wire
 have search: "C wire ?f"
 proof (rule C_tail_decreasing[OF step])
  fix u show "(case ?step u of Inl y \<Rightarrow> y | Inr z \<Rightarrow> ?f z) = ?f u"
    by (cases "fst u") simp_all
 next
  fix u z
  show "?step u = Inr z \<Longrightarrow> costL (wire z) < costL (wire u)"
    by (cases u, rename_tac xs p, case_tac xs) (auto split: if_splits)
 qed
 show ?thesis using C_comp[OF C_pair[OF xs stop] search] by simp
qed

lemma C_htmlCloses [wired]:
 assumes e: "C A e" and xs: "C A xs"
 shows "C A (\<lambda>s. htmlCloses (e s) (xs s))"
proof -
 have ver: "C A (\<lambda>s. list_ex
       (\<lambda>p. through (map lower (xs s)) ([60,47] @ p @ [62]) \<noteq> None) verbatimTags)"
   by (rule C_list_ex[where p="\<lambda>ys p. through (map lower ys) ([60,47] @ p @ [62]) \<noteq> None",
                      OF xs C_const]) wire
 have eq: "htmlCloses stop ys = (case stop of
     Verbatim \<Rightarrow> list_ex (\<lambda>p. through (map lower ys) ([60,47] @ p @ [62]) \<noteq> None) verbatimTags
   | Until p \<Rightarrow> through ys p \<noteq> None | UntilBlank \<Rightarrow> False)" for stop ys
   by (cases stop) simp_all
 show ?thesis unfolding eq by (wire ver e xs)
qed

lemma C_tag_end:
 fixes xs :: "'s \<Rightarrow> 'a::coded list option"
 assumes h: "C A xs"
 shows "C A (\<lambda>s. xs s = Some [])"
 by (rule builds_change[OF C_if[OF C_none[OF h] C_const[where a=False] C_null[OF C_the[OF h]]]],
     rename_tac s, case_tac "xs s") simp_all

lemma C_htmlStart [wired]:
 "C A interrupt \<Longrightarrow> C A xs \<Longrightarrow> C A (\<lambda>s. htmlStart (interrupt s) (xs s))"
 unfolding htmlStart_def by (wire C_tag_end)

theorem C_openLine [wired]:
 "C A i \<Longrightarrow> C A p \<Longrightarrow> C A l \<Longrightarrow> C A (\<lambda>s. openLine t (i s) (p s) (l s))"
 unfolding openLine_def id_def comp_def by wire

end
