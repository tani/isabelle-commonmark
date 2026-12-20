theory Tree_Start
imports Tree_Normalize CommonMark.Word_Machine
begin

section \<open>Preparing the initial block store\<close>

subsection \<open>Segmentation and row encoding\<close>

text \<open>The Boolean state records whether a new row has yet to start.
A line feed can start and end an empty row. The end marker closes a
pending row, if any, then closes the entire list of rows.\<close>

definition rowStepL :: "bool \<Rightarrow> nat \<Rightarrow> bool \<times> bword" where
 "rowStepL fresh c = (c = lf,
   (if fresh then [Some DotC] else []) @ [if c = lf then None else Some (GlyphC c)])"

definition rowEndL :: "bool \<Rightarrow> bword" where
 "rowEndL fresh = (if fresh then [None] else [None,None])"

fun closedRowsL :: "linesCM \<Rightarrow> bword" where
 "closedRowsL [] = []"
| "closedRowsL (r#rs) = closedRowsL rs @ (Some DotC # fieldB GlyphC r)"

lemma rows_code_rev:
 "rows_code (rev acc @ rs) = closedRowsL acc @ rows_code rs"
 by (induction acc arbitrary: rs) simp_all

definition pendingRowsL where
 "pendingRowsL xs cur acc =
   (let src = splitGlyphs xs lf cur acc in
     if (if xs = [] then cur = [] else last xs = lf) then butlast src else src)"

lemma pendingRowsL_Nil:
 "pendingRowsL [] cur acc = rev acc @ (if cur=[] then [] else [rev cur])"
 by (simp add: pendingRowsL_def Let_def)

lemma pendingRowsL_Cons:
 "pendingRowsL (c#cs) cur acc =
   (if c=lf then pendingRowsL cs [] (rev cur # acc)
    else pendingRowsL cs (c#cur) acc)"
 by (cases cs; simp add: pendingRowsL_def Let_def split: if_splits)

lemma rows_scanL:
 "rows_code (pendingRowsL xs cur acc) =
    closedRowsL acc @ (if cur = [] then [] else Some DotC # map (Some \<circ> GlyphC) (rev cur))
    @ mealyL rowStepL rowEndL (cur = []) xs"
proof (induction xs arbitrary: cur acc)
 case Nil
 show ?case by (simp add: pendingRowsL_Nil rows_code_rev rowEndL_def fieldB_def split: if_splits)
next
 case (Cons c cs)
 show ?case
   by (cases "c=lf"; cases "cur=[]";
       simp add: pendingRowsL_Cons Cons.IH rowStepL_def fieldB_def)
qed

theorem rows_mealyL:
 "rows_code (rowsOf xs) = mealyL rowStepL rowEndL True xs"
proof -
 have "rowsOf xs = pendingRowsL xs [] []"
   by (simp add: rowsOf_def pendingRowsL_def)
 then show ?thesis by (simp add: rows_scanL)
qed

subsection \<open>Initial cursor and fuel\<close>

text \<open>The unary fuel consists of a constant leading dot followed by
two copies of the input with each normalized glyph replaced by a dot.\<close>

lemma start_codeL:
 "machine_code (startBlock xs) =
    [Some (ModeC (Some False)), Some DotC] @
    map (\<lambda>_. Some DotC) xs @ map (\<lambda>_. Some DotC) xs @
    ([None, None] @ siblings_code emptyB @ fieldB DataC (encode_refs [])) @
    rows_code (rowsOf xs) @ [None, None]"
proof -
 have dots: "map (\<lambda>_. Some DotC) xs = replicate (length xs) (Some DotC)"
   by (induction xs) simp_all
 show ?thesis
   by (simp add: machine_code_def startBlock_def initialB_def unaryB_def dots
                 mult_2 replicate_add)
qed

lemma builds_dotsL:
 "builds (\<lambda>xs. set xs \<subseteq> S) (listL e) (\<lambda>xs. listL g (map (\<lambda>_. Some DotC) xs))"
 by (rule builds_map[where Q="\<lambda>_. True" and e=e]) (auto intro: builds_id builds_const)

lemma builds_initL:
 assumes "builds (\<lambda>xs. set xs \<subseteq> S) (listL e) (\<lambda>xs. listL g (rows_code (rowsOf xs)))"
 shows "builds (\<lambda>xs. set xs \<subseteq> S) (listL e) (\<lambda>xs. listL g (machine_code (startBlock xs)))"
 unfolding start_codeL
 by (intro builds_append builds_const builds_dotsL assms)

text \<open>The choice of an intermediate representation for normalized glyphs
does not constrain the caller's input and output alphabets. The compiler
needs its injectivity only on the finite range of normalization.\<close>

theorem builds_word_start:
 assumes syms: "finite S" and dec: "inj_on e S"
 shows "builds (\<lambda>xs. set xs \<subseteq> S) (listL e)
         (\<lambda>xs. listL g (machine_code (startBlock (normalize xs))))"
proof -
 obtain T where fin: "finite T" and closed: "\<forall>xs. set (normalize xs) \<subseteq> T"
   using normalized_alphabet by blast
 obtain u where inj: "inj_on (u :: nat \<Rightarrow> datumL) T"
   using mealy_code[OF fin] by blast
 have norm: "builds (\<lambda>xs. set xs \<subseteq> S) (listL e) (\<lambda>xs. listL u (normalize xs))"
   by (rule builds_normalize[OF syms dec])
 have rows: "builds (\<lambda>xs. set xs \<subseteq> T) (listL u)
              (\<lambda>xs. listL g (rows_code (rowsOf xs)))"
   unfolding rows_mealyL by (rule builds_mealy[OF fin inj]) simp
 show ?thesis
   by (rule builds_seq[where f=normalize, OF norm builds_initL[OF rows]]) (simp add: closed)
qed

end
