theory Transducer
imports Rendering
keywords "production" :: thy_defn and "\<rightarrow>"
begin

text \<open>Describe document processing as typed flows. A production supplies a flow and a
  certificate that its input and output shapes agree with its declared interface.\<close>

text \<open>A stage cannot inject a host callback. Each constructor designates a
  fixed production or combines subprograms. The type judgement is extrinsic.
  In particular Both duplicates its input, and Each shares one environment.\<close>

text \<open>Describe the input and output sorts admitted by document productions.\<close>
datatype shape = Source | Blocks | Block | Tape | Keys | Tree | Forest | Syntax
  | Product shape shape

text \<open>Represent the combinators and primitive stages interpreted by evaluate.\<close>
datatype flow = First | Second | Seq flow flow | Both flow flow | Each flow
  | Normalize | Extract | Presence | BuildTree | Document

text \<open>Check how the shapes of adjacent stages fit together when declaring a production.\<close>
inductive typed :: "shape \<Rightarrow> flow \<Rightarrow> shape \<Rightarrow> bool" where
 tfst: "typed (Product a b) First a"
| tsnd: "typed (Product a b) Second b"
| tseq: "typed a f b \<Longrightarrow> typed b g c \<Longrightarrow> typed a (Seq f g) c"
| tboth: "typed a f b \<Longrightarrow> typed a g c \<Longrightarrow> typed a (Both f g) (Product b c)"
| teach: "typed (Product Keys Block) f Tree \<Longrightarrow> typed (Product Keys Blocks) (Each f) Forest"
| tnorm: "typed Source Normalize Source"
| text_blocks: "typed Source Extract (Product Blocks Tape)"
| tkeys: "typed Tape Presence Keys"
| ttree: "typed (Product Keys Block) BuildTree Tree"
| tdoc: "typed (Product Tape Forest) Document Syntax"

section \<open>Concrete syntax\<close>

text \<open>Introduce notation for the product of input shapes so that the operands are visible
  in the surrounding judgements.\<close>
notation Product (infixr "\<otimes>" 70)
  and First ("\<pi>\<^sub>1")
  and Second ("\<pi>\<^sub>2")
  and Seq (infixr "\<rhd>" 55)
  and Both ("\<langle>_,/ _\<rangle>")
  and typed ("_ \<turnstile> _ \<longrightarrow>\<^sub>g _" [51,51,51] 50)

text \<open>The pattern names projections of the current input. HOL abstraction
  provides capture avoidance. The declaration command contracts the redexes
  before admitting the term to the first-order grammar.\<close>

text \<open>Bind names for the two projections when a production consumes a pair.\<close>
syntax
  "_cm_split" :: "idt \<Rightarrow> idt \<Rightarrow> logic \<Rightarrow> logic"
    ("(3split\<^sub>g '(_, _') in/ _)" [0,0,51] 51)

text \<open>Expand the split binder to First and Second so the interpreter needs no additional
  binding operation.\<close>
translations
  "split\<^sub>g (x,y) in f" \<rightleftharpoons> "(\<lambda>x y. f) CONST First CONST Second"

section \<open>Checked production declarations\<close>

text \<open>Register the typing certificates that the publication printer uses to display the
  checked productions.\<close>
named_theorems productions "typing certificates of named productions"

text \<open>Install the production command to define a flow and prove its typing judgement at
  declaration time.\<close>
ML \<open>
structure CM_Production =
struct
  val constructors = [@{const_name First}, @{const_name Second}, @{const_name Seq},
    @{const_name Both}, @{const_name Each}, @{const_name Normalize},
    @{const_name Extract}, @{const_name Presence}, @{const_name BuildTree},
    @{const_name Document}]

  fun read ctxt T s =
    let
      val t = Syntax.read_term ctxt s |> Envir.beta_norm
      val _ = if fastype_of t = T andalso not (Term.exists_subterm
        (fn Free _ => true | Var _ => true | _ => false) t) then ()
        else error ("Expected a closed " ^ Syntax.string_of_typ ctxt T ^ ": " ^ s)
    in t end

  fun declare (((b, src), dst), rhs) ctxt =
    let
      val a = read ctxt @{typ shape} src
      val z = read ctxt @{typ shape} dst
      val t = read ctxt @{typ flow} rhs
      val certs = Named_Theorems.get ctxt @{named_theorems productions}
      fun name th = Thm.concl_of th |> HOLogic.dest_Trueprop |> strip_comb
        |> snd |> (fn xs => nth xs 1) |> dest_Const |> fst
      val allowed = constructors @ map name certs
      fun check (f $ x) = (check f; check x)
        | check (Const (c, _)) = if member (op =) allowed c then ()
            else error ("Not a grammar production: " ^ c)
        | check _ = error "Expected first-order grammar syntax"
      val _ = check t
      val ((lhs, (_, def)), ctxt') =
        Local_Theory.define ((b, NoSyn), ((Thm.def_binding b, @{attributes [code]}), t)) ctxt
      val prop = HOLogic.mk_Trueprop (@{const typed} $ a $ lhs $ z)
      val th = Goal.prove ctxt' [] [] prop (fn {context, ...} =>
        unfold_tac context [def] THEN
        REPEAT_DETERM (resolve_tac context (@{thms typed.intros} @ certs) 1))
        handle ERROR msg => error ("Ill-typed production " ^ Binding.name_of b ^ "\n" ^ msg)
      val attr = Attrib.internal @{here} (K (Named_Theorems.add @{named_theorems productions}))
    in
      Local_Theory.note ((Binding.suffix_name "_typed" b, [attr]), [th]) ctxt' |> snd
    end

  val _ = Outer_Syntax.local_theory @{command_keyword production}
    "define a closed transducer and prove its input/output judgement"
    (Parse.binding -- (@{keyword "::"} |-- Parse.term) --
      (Parse.$$$ "\<rightarrow>" |-- Parse.term) -- (@{keyword "where"} |-- Parse.term)
      >> declare)
end
\<close>
end
