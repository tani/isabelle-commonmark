theory Wire_Cells
imports Wire_Machine Wire_Group Wire_Keys
begin

section \<open>Fields of a block tape\<close>

type_synonym siblingFlagsW = "nat option \<times> bool \<times> bool \<times> bool"
type_synonym bcellViewW = "bool option option \<times> siblingFlagsW option \<times> return_kind option option \<times>
                            (tagB + nat option) option \<times> nat option option \<times> nat option"

fun cellViewW :: "bcell \<Rightarrow> bcellViewW" where
 "cellViewW DotC = (None,None,None,None,None,None)"
| "cellViewW (ModeC m) = (Some m,None,None,None,None,None)"
| "cellViewW (FlagC f) = (None,Some f,None,None,None,None)"
| "cellViewW (RetC r) = (None,None,Some r,None,None,None)"
| "cellViewW (BlockC b) = (None,None,None,Some b,None,None)"
| "cellViewW (DataC a) = (None,None,None,None,Some a,None)"
| "cellViewW (GlyphC x) = (None,None,None,None,None,Some x)"

instantiation bcell :: coded
begin
definition wire_bcell where "wire c = wire (cellViewW c)"
instance ..
end

lemma inj_wire_bcell: "inj (wire :: bcell \<Rightarrow> datumL)"
proof -
 have i: "inj (wire :: bcellViewW \<Rightarrow> datumL)"
   by (intro inj_pairW inj_optionW inj_choiceW inj_wire_nat inj_boolW inj_wire_return inj_wire_tagB)
 show ?thesis
   by (rule injI, unfold wire_bcell_def inj_eq[OF i], rename_tac x y, case_tac x; case_tac y) simp_all
qed

lemma C_cellViewW [wired]: "C A c \<Longrightarrow> C A (\<lambda>s. cellViewW (c s))"
 unfolding wire_bcell_def by assumption

lemma C_block_cellsW [wired]:
 "C A m \<Longrightarrow> C A (\<lambda>s. ModeC (m s))"
 "C A f \<Longrightarrow> C A (\<lambda>s. FlagC (f s))"
 "C A r \<Longrightarrow> C A (\<lambda>s. RetC (r s))"
 "C A b \<Longrightarrow> C A (\<lambda>s. BlockC (b s))"
 "C A a \<Longrightarrow> C A (\<lambda>s. DataC (a s))"
 "C A x \<Longrightarrow> C A (\<lambda>s. GlyphC (x s))"
 unfolding wire_bcell_def cellViewW.simps by wire+

lemma C_fieldB [wired]:
 "C wire f \<Longrightarrow> C A xs \<Longrightarrow> C A (\<lambda>s. fieldB f (xs s))"
 unfolding fieldB_def comp_def by wire

lemma C_unaryB [wired]: "C A n \<Longrightarrow> C A (\<lambda>s. unaryB (n s))"
 unfolding unaryB_def by wire

lemma C_rows_code [wired]:
 "C A rows \<Longrightarrow> C A (\<lambda>s. rows_code (rows s))"
proof -
 have eq: "rows_code rs = concat (map (\<lambda>x. Some DotC # fieldB GlyphC x) rs) @ [None]" for rs
   by (induction rs) simp_all
 show "C A rows \<Longrightarrow> C A (\<lambda>s. rows_code (rows s))" unfolding eq by wire
qed

lemma C_line_code [wired]:
 "C A l \<Longrightarrow> C A (\<lambda>s. line_code (l s))"
proof -
 have eq: "line_code x = (case x of None \<Rightarrow> [None]
        | Some y \<Rightarrow> Some DotC # unaryB (column y) @ fieldB GlyphC (content y))" for x
   by (cases x) simp_all
 show "C A l \<Longrightarrow> C A (\<lambda>s. line_code (l s))" unfolding eq by wire
qed

lemma C_siblings_code [wired]:
 assumes h: "C A y"
 shows "C A (\<lambda>s. siblings_code (y s))"
proof -
 have fields: "C A (\<lambda>s. (flagsB (y s),pack_blocks (flushB (y s))))"
   using h unfolding wire_siblings_def .
 have f: "C A (\<lambda>s. flagsB (y s))" using C_fst[OF fields] by simp
 have b: "C A (\<lambda>s. pack_blocks (flushB (y s)))" using C_snd[OF fields] by simp
 show ?thesis unfolding siblings_code_def by (wire f b)
qed

lemma C_slots_code [wired]:
 "C A ks \<Longrightarrow> C A (\<lambda>s. slots_code (ks s))"
proof -
 let ?slot = "\<lambda>k. case k of Spent \<Rightarrow> [Some (RetC None)]
                       | Saved r y \<Rightarrow> Some (RetC (Some r)) # siblings_code y"
 have eq: "slots_code js = concat (map ?slot js) @ [None]" for js
   by (induction js rule: slots_code.induct) simp_all
 show "C A ks \<Longrightarrow> C A (\<lambda>s. slots_code (ks s))" unfolding eq by wire
qed

lemma C_cursor_code [wired]:
 "C A c \<Longrightarrow> C A (\<lambda>s. cursor_code (c s))"
proof -
 have eq: "cursor_code u = (case u of Cursor y ds rows \<Rightarrow>
             siblings_code y @ fieldB DataC (encode_refs ds) @ rows_code rows)" for u
   by (cases u) simp
 show "C A c \<Longrightarrow> C A (\<lambda>s. cursor_code (c s))" unfolding eq by wire
qed

lemma C_machine_code [wired]:
 "C A b \<Longrightarrow> C A (\<lambda>s. machine_code (b s))"
 unfolding machine_code_def by wire

end
