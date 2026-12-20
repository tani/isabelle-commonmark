theory CommonMark
imports Transducer List_Equations
begin

section \<open>CommonMark productions\<close>

production forest :: "Blocks \<otimes> Tape" \<rightarrow> Forest where
  "split\<^sub>g (bs, ds) in \<langle>ds \<rhd> Presence, bs\<rangle> \<rhd> Each BuildTree"

production grammar :: Source \<rightarrow> Syntax where
  "Normalize \<rhd> Extract \<rhd> \<langle>\<pi>\<^sub>2, forest\<rangle> \<rhd> Document"

section \<open>Interpretation over concrete, typed syntax\<close>

datatype datum = SourceD glyphs | BlocksD "block list" | BlockD block
  | TapeD tape | KeysD keys | TreeD treeCM | ForestD "treeCM list"
  | DocumentD documentCM | PairD datum datum

cm_rule buildTree :: "tables \<Rightarrow> keys \<Rightarrow> block \<Rightarrow> treeCM" where
  "buildTree t ks b \<longmapsto>\<^sub>r map_blockNode (inlines t ks) b"

fun treeOf :: "datum option \<Rightarrow> treeCM option" where
 "treeOf (Some (TreeD v)) = Some v" | "treeOf _ = None"

primrec evaluate :: "tables \<Rightarrow> flow \<Rightarrow> datum \<Rightarrow> datum option" where
 "evaluate t First x = (case x of PairD a b \<Rightarrow> Some a | _ \<Rightarrow> None)"
| "evaluate t Second x = (case x of PairD a b \<Rightarrow> Some b | _ \<Rightarrow> None)"
| "evaluate t (f \<rhd> g) x = Option.bind (evaluate t f x) (evaluate t g)"
| "evaluate t \<langle>f,g\<rangle> x = do { a \<leftarrow> evaluate t f x; b \<leftarrow> evaluate t g x; Some (PairD a b) }"
| "evaluate t (Each f) x = (case x of PairD (KeysD ks) (BlocksD bs) \<Rightarrow>
     map_option ForestD (those (map (\<lambda>b. treeOf (evaluate t f (PairD (KeysD ks) (BlockD b)))) bs))
   | _ \<Rightarrow> None)"
| "evaluate t Normalize x = (case x of SourceD xs \<Rightarrow> Some (SourceD (normalize xs)) | _ \<Rightarrow> None)"
| "evaluate t Extract x = (case x of SourceD xs \<Rightarrow>
      (let (bs,ds) = extractBlocks t xs in Some (PairD (BlocksD bs) (TapeD ds))) | _ \<Rightarrow> None)"
| "evaluate t Presence x = (case x of TapeD ds \<Rightarrow> Some (KeysD (map fst ds)) | _ \<Rightarrow> None)"
| "evaluate t BuildTree x = (case x of PairD (KeysD ks) (BlockD b) \<Rightarrow>
      Some (TreeD (buildTree t ks b)) | _ \<Rightarrow> None)"
| "evaluate t Document x = (case x of PairD (TapeD ds) (ForestD ts) \<Rightarrow>
      Some (DocumentD (ds,ts)) | _ \<Rightarrow> None)"

lemma each_tree:
 "those (map (\<lambda>b. Some (buildTree t ks b)) bs) = Some (map (buildTree t ks) bs)"
  by (induction bs) simp_all

theorem grammar_result:
  assumes "extractBlocks t (normalize xs) = (bs,ds)"
  shows "evaluate t grammar (SourceD xs) =
    Some (DocumentD (ds,map (buildTree t (map fst ds)) bs))"
  by (simp add: grammar_def forest_def assms each_tree)

definition parse :: "tables \<Rightarrow> glyphs \<Rightarrow> documentCM" where
 "parse t xs = (case evaluate t grammar (SourceD xs) of Some (DocumentD doc) \<Rightarrow> doc | _ \<Rightarrow> ([],[]))"

theorem parse_total: "evaluate t grammar (SourceD xs) = Some (DocumentD (parse t xs))"
  by (cases "extractBlocks t (normalize xs)") (simp add: parse_def grammar_result)

definition html :: "tables \<Rightarrow> glyphs \<Rightarrow> glyphs" where "html t xs = render (resolveRefs (parse t xs))"

export_code grammar parse resolveRefs render html in Scala
 module_name CommonMark file_prefix "CommonMark"
end
