theory CommonMark
imports Transducer List_Equations
begin

text \<open>Interpret the document productions and expose the parser and HTML function. The
  evaluation theorems connect the typed grammar to the concrete block and inline
  passes.\<close>

section \<open>CommonMark productions\<close>

text \<open>Pair every block with the same definition keys so inline recognition can see
  forward references.\<close>
production forest :: "Blocks \<otimes> Tape" \<rightarrow> Forest where
  "split\<^sub>g (bs, ds) in \<langle>ds \<rhd> Presence, bs\<rangle> \<rhd> Each BuildTree"

text \<open>Normalize the source and extract blocks and definitions. Pair the unchanged tape
  with the parsed forest to form the unresolved document.\<close>
production grammar :: Source \<rightarrow> Syntax where
  "Normalize \<rhd> Extract \<rhd> \<langle>\<pi>\<^sub>2, forest\<rangle> \<rhd> Document"

section \<open>Interpretation over concrete, typed syntax\<close>

text \<open>Tag intermediate values so the interpreter can reject incompatible flow inputs.\<close>
datatype datum = SourceD glyphs | BlocksD "block list" | BlockD block
  | TapeD tape | KeysD keys | TreeD treeCM | ForestD "treeCM list"
  | DocumentD documentCM | PairD datum datum

text \<open>Parse the text leaves of one block with the shared definition keys so forward
  references can be recognized.\<close>
cm_rule buildTree :: "tables \<Rightarrow> keys \<Rightarrow> block \<Rightarrow> treeCM" where
  "buildTree t ks b \<longmapsto>\<^sub>r map_blockNode (inlines t ks) b"

text \<open>Extract a successful tree result for the traversal of a block sequence.\<close>
fun treeOf :: "datum option \<Rightarrow> treeCM option" where
 "treeOf (Some (TreeD v)) = Some v" | "treeOf _ = None"

text \<open>Interpret flow constructors on tagged values, propagating failure through
  composition.\<close>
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

text \<open>Remove the option wrappers from a traversal in which every block yields a tree.
  This is the Each case of grammar_result.\<close>
lemma each_tree:
 "those (map (\<lambda>b. Some (buildTree t ks b)) bs) = Some (map (buildTree t ks) bs)"
  by (induction bs) simp_all

text \<open>Identify the document produced by the grammar after extraction. Each block sees the
  keys of the entire tape, including later definitions.\<close>
theorem grammar_result:
  assumes "extractBlocks t (normalize xs) = (bs,ds)"
  shows "evaluate t grammar (SourceD xs) =
    Some (DocumentD (ds,map (buildTree t (map fst ds)) bs))"
  by (simp add: grammar_def forest_def assms each_tree)

text \<open>Project the document from grammar evaluation. The following totality theorem rules
  out the fallback branch on every source.\<close>
definition parse :: "tables \<Rightarrow> glyphs \<Rightarrow> documentCM" where
 "parse t xs = (case evaluate t grammar (SourceD xs) of Some (DocumentD doc) \<Rightarrow> doc | _ \<Rightarrow> ([],[]))"

text \<open>Rule out both failure and a result of the wrong shape. This justifies projecting
  the document in parse.\<close>
theorem parse_total: "evaluate t grammar (SourceD xs) = Some (DocumentD (parse t xs))"
  by (cases "extractBlocks t (normalize xs)") (simp add: parse_def grammar_result)

text \<open>Apply reference resolution and rendering to the parsed document. This composite
  function specifies the output in commonmark_to_html.\<close>
definition html :: "tables \<Rightarrow> glyphs \<Rightarrow> glyphs" where "html t xs = render (resolveRefs (parse t xs))"

text \<open>Export the grammar and its stages to Scala for the JVM and browser conformance
  tests.\<close>
export_code grammar parse resolveRefs render html in Scala
 module_name CommonMark file_prefix "CommonMark"
end
