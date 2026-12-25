theory Inline_Pieces
  imports RTG.RTG_Syntax Delimiter_Run Packets
begin

section \<open>Resolved letters and pending delimiters\<close>

text \<open>The two projections distinguish HTML from image descriptions. A
  reference occupies only its normalized key and boundary markers.\<close>

datatype ink = Dual event event | Normal event | Plain event | Citation ref_symbol

instance ink :: finite
proof
  have e: "UNIV = range (\<lambda>(a,b). Dual a b) \<union> range Normal \<union> range Plain \<union> range Citation"
    by (rule UNIV_eq_I; case_tac x; auto simp: image_iff)
  show "finite (UNIV :: ink set)" by (subst e) simp
qed

fun normal_part :: "ink \<Rightarrow> unit symbol list" where
  "normal_part (Dual a b) = [ev a]" | "normal_part (Normal a) = [ev a]"
| "normal_part (Plain b) = []" | "normal_part (Citation x) = [sym x]"

fun plain_part :: "ink \<Rightarrow> event list" where
  "plain_part (Dual a b) = [b]" | "plain_part (Normal a) = []"
| "plain_part (Plain b) = [b]" | "plain_part (Citation x) = []"

abbreviation normal_word where "normal_word w \<equiv> concat (map normal_part w)"
abbreviation plain_word where "plain_word w \<equiv> concat (map plain_part w)"
abbreviation literal where "literal c \<equiv> Dual (Glyph c) (Glyph c)"

datatype piece_cell = DoneCell ink | RunHead desc | RunUnit | OpenUnit scalar residue bool | Bottom

instance piece_cell :: finite
proof
  have e: "UNIV = {RunUnit,Bottom} \<union> range DoneCell \<union> range RunHead \<union> range (\<lambda>(a,b,c). OpenUnit a b c)"
    by (rule UNIV_eq_I; case_tac x; auto simp: image_iff)
  show "finite (UNIV :: piece_cell set)" by (subst e) simp
qed

abbreviation finished where "finished w \<equiv> map DoneCell w"

rtg_render run_cells :: "scalar \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> piece_cell list" where
  "run_cells d n co cc" ::= "RunHead (Desc d (residue_of n) co cc) # replicate n RunUnit"
rtg_end

rtg_render open_cells :: "scalar \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> piece_cell list" where
  "open_cells d orig m cc" ::= "replicate m (OpenUnit d (residue_of orig) cc) @ [Bottom]"
rtg_end

fun settle :: "piece_cell \<Rightarrow> piece_cell list" where
  "settle (DoneCell a) = [DoneCell a]"
| "settle (OpenUnit d r cc) = [DoneCell (literal d)]"
| "settle _ = []"

fun admissible :: "scalar \<Rightarrow> residue \<Rightarrow> bool \<Rightarrow> piece_cell \<Rightarrow> bool" where
  "admissible d r co (OpenUnit c s cc) = (d=c \<and>
      \<not> ((co \<or> cc) \<and> (residue_nat s + residue_nat r) mod 3 = 0 \<and> s \<noteq> R0))"
| "admissible _ _ _ _ = False"

end
