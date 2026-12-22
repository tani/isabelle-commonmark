theory RTG_Syntax
  imports Productions
  keywords
    "rtg_grammar" "rtg_rules" "rtg_fragment" "rtg_class" "rtg_literals" "rtg_token" "rtg_predicate" "rtg_render" :: thy_decl
  and "rtg_end" "::="
begin

section \<open>Executable production notation\<close>

text \<open>Concatenation groups to the right. A bare name calls a later production
  in a rulebook, but denotes a local phrase in a fragment. A cartouche embeds
  a typed expression without introducing a call. Repetition needs a rank;
  selection needs a guard. Neither implies nondeterministic search.\<close>

syntax
  "_rtg_ascii" :: "str_position \<Rightarrow> nat" ("ASCII _")

parse_translation \<open>
  let
    fun ascii [(c as Const (\<^syntax_const>\<open>_constrain\<close>, _)) $ t $ u] = c $ ascii [t] $ u
      | ascii [Free (s, _)] =
          (case Lexicon.explode_str (s, Position.none) of
            [(ch, _)] => if Symbol.is_ascii ch then HOLogic.mk_number HOLogic.natT (ord ch)
              else error "Expected an ASCII character"
          | _ => error "Expected one character after ASCII")
      | ascii ts = raise TERM ("ASCII", ts)
  in [(\<^syntax_const>\<open>_rtg_ascii\<close>, K ascii)] end
\<close>

ML \<open>
structure RTG_Syntax =
struct

(* Only the command names and delimiter are reserved globally. *)
fun word s = Scan.one (fn tok => Token.content_of tok = s andalso
  (Token.is_kind Token.Ident tok orelse Token.is_kind Token.Sym_Ident tok orelse
   Token.is_kind Token.Keyword tok)) >> Token.content_of
val term = Parse.string || Parse.cartouche
val header = Parse.binding -- (word "::" |-- Parse.typ)
val clause = header -- (word "where" |-- term --| word "::=")
val finish = word "rtg_end"
fun par s = "(" ^ s ^ ")"
fun app f xs = par (space_implode " " (par f :: map par xs))
fun lam x body = "\<lambda>" ^ x ^ ". " ^ body
fun cond g p q = par ("if " ^ par g ^ " then " ^ par p ^ " else " ^ par q)

(* Keep HOL name resolution, type inference, locale parameters and definition
   bindings identical to the ordinary definition command. *)
fun define (b, ty) lhs rhs =
  snd o Specification.definition_cmd (SOME (b, SOME ty, NoSyn)) [] []
    (Binding.empty_atts, lhs ^ " = " ^ par rhs) false

val rank =
    (word "decreases" |-- term >> (fn i => app "Consume" [i])) ||
    (word "increases" |-- term >> (fn i => app "Accumulate" [i])) ||
    (word "decreases2" |-- term -- term >> (fn (i,j) => app "Consume2" [i,j]))

fun choices p = Scan.repeat (p -- (word "when" |-- term) --| word "|") -- p --
  Scan.option (word "otherwise") >>
  (fn (([],x),NONE) => x
    | ((branches,x),SOME _) => fold_rev (fn (v,g) => cond g v) branches x
    | _ => error "Guarded production needs an otherwise branch")

fun value cmd = Outer_Syntax.local_theory cmd "define an RTG attribute equation"
  (clause -- choices term --| finish >> (fn ((spec,lhs),rhs) => define spec lhs rhs))
val _ = value \<^command_keyword>\<open>rtg_predicate\<close>
val _ = value \<^command_keyword>\<open>rtg_render\<close>

(* Ranges compare the supplied numeric projection, never an implicit character
   encoding. Decimal values also cover control and non-ASCII characters. *)
val point = Parse.nat || (Parse.string >> (fn s =>
  if size s = 1 andalso Char.isAscii (String.sub (s, 0)) then Char.ord (String.sub (s, 0))
  else error "Expected an ASCII character or a decimal code point"))

(* Recognise a maximal run in a lookahead window, reporting its width only
   when the following cell is a separator or the window ends. *)
val width = word "[" |-- Parse.nat -- (word "," |-- Parse.nat) --| word "]"
val prefix_run = word "prefix_run" |-- term -- (word "via" |-- term) -- point -- width --
    (word "followed_by" |-- term) >>
  (fn ((((xs,projection),c),(lo,hi)),sep) =>
    let
      val used = String.tokens (not o Char.isAlphaNum) (cat_lines [xs,projection,sep])
      val new = singleton (Name.variant_list used)
      val (x,n,r) = (new "x", new "n", new "r")
      val _ = if lo <= hi then () else error "Reversed RTG repetition bounds"
      val test = lam x (app projection [x] ^ " = " ^ string_of_int c)
    in par ("let " ^ n ^ " = length " ^ app "takeWhile" [test,xs] ^ "; " ^
      r ^ " = " ^ app "drop" [n,xs] ^ " in " ^
      cond (string_of_int lo ^ " \<le> " ^ n ^ " \<and> " ^ n ^ " \<le> " ^ string_of_int hi ^
        " \<and> (" ^ r ^ " = [] \<or> " ^ app sep ["hd " ^ r] ^ ")") ("Some " ^ n) "None") end)

val _ = Outer_Syntax.local_theory \<^command_keyword>\<open>rtg_token\<close> "define a lexical value"
  (clause -- (prefix_run || choices term) --| finish >>
    (fn ((spec,lhs),rhs) => define spec lhs rhs))

val interval = point -- Scan.option (word "-" |-- point)
fun within x (lo, NONE) = par (par x ^ " = " ^ string_of_int lo)
  | within x (lo, SOME hi) =
      if hi < lo then error "Reversed RTG character range"
      else par (string_of_int lo ^ " \<le> " ^ par x ^ " \<and> " ^ par x ^ " \<le> " ^ string_of_int hi)

val _ = Outer_Syntax.local_theory \<^command_keyword>\<open>rtg_class\<close> "define a character class"
  (clause -- term -- (word "in" |-- word "[" |-- Parse.enum1 "|" interval --| word "]") --| finish >>
    (fn (((spec,lhs),x),ranges) => define spec lhs (space_implode " \<or> " (map (within x) ranges))))

fun literal s =
  if forall Char.isPrint (String.explode s) andalso not (String.isSubstring "''" s)
  then "''" ^ s ^ "''" else error "Expected a printable HOL string literal"

(* Templates refer to output words rather than the constructor that encodes
   them. Keep this reverse dictionary local to the importing theories. *)
structure Words = Theory_Data
(
  type T = string Symtab.table
  val empty = Symtab.empty
  val merge = Symtab.merge (op =)
)
fun literal_name ctxt s =
  (case Symtab.lookup (Words.get (Proof_Context.theory_of ctxt)) s of
    SOME name => name
  | NONE => error ("No declared output word " ^ quote s))

val _ = Outer_Syntax.local_theory \<^command_keyword>\<open>rtg_literals\<close> "map constructors to output words"
  (header -- (word "via" |-- term) -- (word "where" |--
      Parse.enum1 "|" (Parse.short_ident -- (word "::=" |-- Parse.string))) --| finish >>
    (fn (((b,ty),enc),rows) => fn lthy =>
      let
        (* Resolve once, before another theory can shadow the constructor. *)
        fun resolve (c,s) =
          (case Proof_Context.read_const {proper = true, strict = true} lthy c of
            Const (name,_) => (name,s)
          | _ => error ("Expected an output constructor " ^ quote c))
        val words = map resolve rows
        fun eq (c,s) = ((Binding.empty_atts, Binding.name_of b ^ " " ^ c ^ " = " ^
              app enc [literal s]), [], [])
      in
        lthy
        |> Function_Fun.add_fun_cmd [(b,SOME ty,NoSyn)] (map eq words) Function_Fun.fun_config false
        |> Local_Theory.background_theory (Words.map (fold (Symtab.update_new o swap) words))
      end))

(* A body carries its explicit nonterminal calls for source-order diagnostics.
   HOL checks the complete scoped predicate, including embedded expressions. *)
type body = string * string list
fun atom s : body = (s, [])
fun unary f (s, ns) : body = (f s, ns)
fun binary f ((s, ns), (t, ms)) : body = (f s t, ns @ ms)
fun fresh text = singleton (Name.variant_list (String.tokens (not o Char.isAlphaNum) text)) "heads"

fun expression rules =
  let
    val seq = if rules then "Cat" else "Follow"
    val observe = if rules then "Observe" else "Predict"
    val loop = if rules then "Many" else "Repeat"
    fun terminal r p args = atom (if rules then app "Terminal" [app r args] else app p args)
    fun branch guard a b =
      if rules then app "Alternative" [guard,a,b]
      else let val v = fresh (guard ^ " " ^ a ^ " " ^ b)
        in app observe [lam v (cond (app guard [v]) a b)] end
    fun drain i = unary (fn p => let val v = fresh i in
        app loop [app "Consume" [i], lam v (app v [i] ^ " \<noteq> None"), p] end)
    fun cases (s, arms) =
      let fun arm (pat, (rhs, _)) = pat ^ " \<Rightarrow> " ^ par rhs
      in (par ("case " ^ par s ^ " of " ^ space_implode " | " (map arm arms)), maps (snd o snd) arms) end
    fun dispatch (((x,enc),arms),default) =
      let fun arm (cs,p) q =
        let fun test c = par (par x ^ " = " ^ app enc [string_of_int c])
        in binary (cond (space_implode " \<or> " (map test cs))) (p,q) end
      in fold_rev arm arms default end
    fun name x = if rules then (app "Call" [x], [x]) else atom x
    val id = Scan.unless (word "when" || word "otherwise") Parse.short_ident
    fun group toks = (word "(" |-- sequence --| word ")") toks
    and primary toks =
      (group || (term >> atom) ||
       (word "empty" >> K (terminal "Epsilon" "Silent" [])) ||
       (word "pop" |-- term >> (fn i => terminal "DropTop" "Discard" [i])) ||
       (word "push" |-- term -- term >> (fn (i,x) => terminal "Save" "Store" [i,x])) ||
       (word "emit" |-- term >> (fn x => terminal "EmitScalar" "Yield" [x])) ||
       (word "while" |-- term -- rank -- group >>
          (fn ((g,r),body) => unary (fn p => app loop [r,g,p]) body)) ||
       (word "if_top" |-- term -- group -- (word "else_top" |-- group) >>
          (fn ((g,a),b) => binary (branch g) (a,b))) ||
       (word "when_top" |-- term -- group -- (word "otherwise_top" |-- group) >>
          (fn ((g,a),b) => binary (cond g) (a,b))) ||
       (word "switch_top" |-- term -- (word "via" |-- term) --
          Scan.repeat1 (word "on" |-- (word "[" |-- Parse.enum1 "|" point --| word "]") -- group) --
          (word "otherwise_top" |-- group) >> dispatch) ||
       (word "inspect" |-- term -- group >>
          (fn (v,body) => unary (fn p => app observe [lam v p]) body)) ||
       (word "bind_top" |-- term -- term -- group >>
          (fn ((f,v),body) => unary (fn p => app f [lam v p]) body)) ||
       (word "let_top" |-- term -- term -- group >>
          (fn ((v,x),body) => unary (fn p => par ("let " ^ v ^ " = " ^ par x ^ " in " ^ p)) body)) ||
       (word "case_top" |-- term -- Scan.repeat1 (word "on" |-- term -- group) >> cases) ||
       (id >> name)) toks
    and factor toks = (primary -- Scan.option
        (word "*" |-- word "[" |-- word "decreases" |-- term --| word "]") >>
        (fn (p, NONE) => p | (p, SOME i) => drain i p)) toks
    and sequence toks = (Scan.repeat1 factor >> foldr1
      (binary (fn p => fn q => app seq [p,q]))) toks
  in
    sequence -- Scan.option (word "when" |-- term -- (word "|" |-- sequence --| word "otherwise")) >>
      (fn (p, NONE) => p | (p, SOME (g,q)) => binary (branch g) (p,q))
  end

val _ = Outer_Syntax.local_theory \<^command_keyword>\<open>rtg_fragment\<close> "define a local RTG scanner"
  (clause -- expression false --| finish >>
    (fn ((spec,lhs),(rhs,_)) => define spec lhs rhs))

val productions = Parse.and_list1 (Parse.short_ident -- (word "::=" |-- expression true)) --| finish

fun rulebook (spec as (b,_)) rules =
  let
    fun check (n,(_,calls)) later =
      if member (op =) later n then error ("Duplicate RTG production " ^ quote n)
      else (case subtract (op =) later calls of
        [] => n :: later
      | bad => error ("RTG production " ^ quote n ^ " must call later rules: " ^ commas_quote bad))
    val _ = fold_rev check rules []
    fun entry (n,(p,_)) = par (n ^ ", " ^ p)
  in define spec (Binding.name_of b) ("[" ^ commas (map entry rules) ^ "]") end

val _ = Outer_Syntax.local_theory \<^command_keyword>\<open>rtg_rules\<close> "define an ordered RTG rulebook"
  (header -- (word "where" |-- productions) >> uncurry rulebook)

(* Use the datatype package itself: constructors, induction and distinctness
   theorems are exactly those of an ordinary enumeration. *)
fun nonterminals ty names lthy =
  let
    val parse = BNF_FP_Def_Sugar.parse_co_datatype_cmd BNF_Util.Least_FP BNF_LFP.construct_lfp
    val tokens = Token.explode0 (Thy_Header.get_keywords' lthy)
      (ty ^ " = " ^ space_implode " | " names) |> filter Token.is_proper
  in
    (case Scan.read Token.stopper parse tokens of
      SOME declare => declare lthy
    | NONE => error ("Bad RTG nonterminal datatype " ^ quote ty))
  end

(* Check the HOL predicate as well as the surface call graph. In particular,
   a cartouche cannot hide a backwards call in a complete grammar. *)
fun scope grammar book lthy =
  let
    val defs = Proof_Context.get_thm lthy (book ^ "_def")
    val prop = Syntax.read_prop lthy ("scoped " ^ book)
    val thm = Goal.prove lthy [] [] prop
      (fn {context, ...} => HEADGOAL (simp_tac (context addsimps [defs])))
  in snd (Local_Theory.note ((Binding.suffix_name "_scoped" grammar, []), [thm]) lthy) end

val _ = Outer_Syntax.local_theory \<^command_keyword>\<open>rtg_grammar\<close> "define a ranked transduction grammar"
  (header -- (word "nonterminals" |-- Parse.short_ident) -- (word "rules" |-- header) --
    (word "start" |-- Parse.short_ident) -- (word "capacity" |-- term) --
    (word "input" |-- term) -- (word "encode" |-- term) -- (word "where" |-- productions) >>
    (fn (((((((spec,ty),book),start),cap),lane),enc),rules) =>
      let
        val names = map fst rules
        val _ = if member (op =) names start then () else error ("Unknown RTG start " ^ quote start)
      in
        nonterminals ty names #> rulebook book rules #>
        scope (fst spec) (Binding.name_of (fst book)) #>
        define spec (Binding.name_of (fst spec))
          (app "Grammar" [cap,lane,enc,start,Binding.name_of (fst book)])
      end))

end
\<close>

end
