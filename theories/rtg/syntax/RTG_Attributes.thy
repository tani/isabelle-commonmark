theory RTG_Attributes
  imports RTG_Syntax
  keywords
    "rtg_attribute" "rtg_terminals" "rtg_cases" "rtg_primitive" "rtg_relation" :: thy_decl
  and "rtg_recursive" :: thy_goal_defn
begin

section \<open>Attributed recognition and synthesis\<close>

text \<open>An alternative selects a pattern or an ordered guard. A successful
  recognition binds its captures only in that branch. Equations, recursive
  productions and deductions use the usual Isabelle packages, including
  their exhaustiveness, termination and monotonicity checks.\<close>

ML \<open>
structure RTG_Attributes =
struct
open RTG_Syntax


(* Split only at grammar boundaries. Parenthesised attributes, patterns and
   HOL strings are indivisible: neither a comma in a pair nor a bar in a
   nested case can separate productions. *)
datatype part = Atom of string | Group of string * part list * string
fun show (Atom x) = x
  | show (Group (l,args,r)) = l ^ source args ^ r
and source ts = space_implode " " (map show ts)

val brackets = [("(",")"), ("[","]"), ("{","}")]
fun parts text =
  let
    fun string_lit _ [] = error "Unclosed string in RTG attribute"
      | string_lit acc ("'" :: "'" :: rest) = (Atom ("''" ^ implode (rev acc) ^ "''"),rest)
      | string_lit acc (x::xs) = string_lit (x::acc) xs
    fun delim x = member (op =) ["(",")","[","]","{","}",",",";","|"] x
    fun scan "" acc [] = (rev acc, [])
      | scan close _ [] = error ("Expected " ^ quote close)
      | scan close acc ("'" :: "'" :: xs) =
          let val (s,rest) = string_lit [] xs in scan close (s::acc) rest end
      | scan close acc (x::xs) =
          if x = close then (rev acc,xs)
          else if Symbol.is_blank x then scan close acc xs
          else (case AList.lookup (op =) brackets x of
            SOME r => let val (ys,rest) = scan r [] xs
              in scan close (Group (x,ys,r)::acc) rest end
          | NONE =>
              if member (op =) (map snd brackets) x then error ("Unexpected " ^ quote x)
              else if delim x then scan close (Atom x::acc) xs
              else let val (tail,rest) = chop_prefix (fn y => not (Symbol.is_blank y orelse delim y)) xs
                in scan close (Atom (implode (x::tail))::acc) rest end)
  in fst (scan "" [] (Symbol.explode text)) end

fun split_at_token sep ts =
  (case chop_prefix (fn t => t <> Atom sep) ts of
    (_,[]) => error ("Missing " ^ quote sep ^ " in " ^ source ts)
  | (front,_::rest) => (front,rest))
fun fields sep ts =
  (case chop_prefix (fn t => t <> Atom sep) ts of
    ([],_) => error ("Missing field around " ^ quote sep)
  | (x,[]) => [x]
  | (x,_::rest) => x :: fields sep rest)
fun args ts = map source (fields "," ts)
fun call (Atom f :: Group ("(",xs,_) :: rest) = (f,args xs,rest)
  | call (Atom f :: rest) = (f,[],rest)
  | call ts = error ("Expected an RTG symbol in " ^ source ts)

(* Guards are local to an alternative. The last arm is mandatory; failure
   is represented by the grammar itself, not by parser backtracking. *)
fun guarded emit arms =
  let
    fun build [([Atom "_"],rhs)] = emit rhs
      | build (([Atom "_"],_)::_) = error "Only the last branch may be a default"
      | build ((g,p)::more) = cond (source g) (emit p) (build more)
      | build [] = error "Missing default branch"
  in build arms end
fun arms ts =
  let
    fun label (Atom s :: rest) =
          if String.isSuffix ":" s andalso Symbol_Pos.is_identifier (unsuffix ":" s)
          then rest else Atom s :: rest
      | label [] = []
      | label xs = xs
  in map (split_at_token "=>" o label) (fields "|" ts) end
fun match emit x rows =
  let fun row (pat,body) = source pat ^ " \<Rightarrow> " ^ par (emit body)
  in par ("case " ^ par (source x) ^ " of " ^ space_implode " | " (map row rows)) end

fun value [Atom "choose",Group ("{",rows,_)] = guarded value (arms rows)
  | value [Atom "match",Group ("(",x,_),Group ("{",rows,_)] = match value x (arms rows)
  | value [Atom "let",Group ("(",bindings,_),Group ("{",body,_)] =
      par ("let " ^ source bindings ^ " in " ^ value body)
  | value [Atom "from",Group ("(",x,_),Atom "as",Group ("(",p,_),Group ("{",a,_)] =
      match value x [([Group ("(",p,")")],a)]
  | value [Atom "try",Group ("(",x,_),Atom "as",Group ("(",p,_),Group ("{",a,_),
           Atom "otherwise",Group ("{",b,_)] =
      match value x [([Atom "Some",Group ("(",p,")")],a),([Atom "None"],b)]
  | value [Atom "test",Group ("(",g,_),Group ("{",a,_),Atom "otherwise",Group ("{",b,_)] =
      cond (source g) (value a) (value b)
  | value [Atom kind,Group ("(",xs,_),Atom "of",Group ("(",p,_),Atom "as",Group ("(",names,_),Group ("{",a,_)] =
      let
        val (n,r) = split_at_token "," names
        val count = app "length" [app "takeWhile" [source p,source xs]]
        val rest = (case kind of
            "run" => app "drop" [source n,source xs]
          | "span_run" => app "dropWhile" [source p,source xs]
          | _ => error ("Bad run operator " ^ quote kind))
      in par ("let " ^ source n ^ " = " ^ count ^ "; " ^ source r ^ " = " ^ rest ^ " in " ^ value a) end
  | value [Atom "result",Group ("(",out,_),Group ("{",rhs,_)] =
      par (source out ^ " = " ^ par (value rhs))
  | value [Atom "exists",Group ("(",vars,_),Group ("{",prems,_)] =
      par ("\<exists>" ^ source vars ^ ". " ^ space_implode " \<and> "
        (map (par o value) (fields ";" prems)))
  | value [] = error "Missing attribute value"
  | value xs = source xs

(* A production name labels the corresponding definition equation. A case
   family can instead use the HOL names directly (including mutual recursion). *)
fun head_of ts =
  (case call ts of (f,xs,[]) => (f,xs)
   | _ => error ("Bad production head " ^ source ts))
fun lhs f xs = space_implode " " (f :: map par xs)
val body = word "where" |-- Parse.cartouche >> parts
val _ = Outer_Syntax.local_theory \<^command_keyword>\<open>rtg_attribute\<close>
  "define a synthesized attribute from a named production"
  (header -- body >> (fn ((b,ty),ts) =>
    let
      val (l,r) = split_at_token "::=" ts
      val (name,xs) = head_of l
      val f = Binding.name_of b
      val _ = if Symbol_Pos.is_identifier name then () else error "Expected production name"
    in define (b,ty) (lhs f xs) (value r) #> (fn lthy =>
      snd (Local_Theory.note ((Binding.name (name ^ "_rule"), []),
        [Proof_Context.get_thm lthy (f ^ "_def")]) lthy)) end))

val _ = Outer_Syntax.local_theory \<^command_keyword>\<open>rtg_terminals\<close>
  "define a table of terminal symbols with a common type"
  (Parse.typ -- body >> (fn (ty,ts) =>
    let fun terminal ([Atom name],r) = define (Binding.name name,ty) name (value r)
          | terminal _ = error "Expected a terminal name"
    in fold (terminal o split_at_token "::=") (fields "|" ts) end))

fun fix (b,ty) = (b,SOME ty,NoSyn)
fun equation row =
  let val (l,r) = split_at_token "::=" row
  in ((Binding.empty_atts, uncurry lhs (head_of l) ^ " = " ^ par (value r)), [], []) end
val equations = (Parse.and_list1 (header >> fix)) -- (body >> (map equation o fields "|"))
val _ = Outer_Syntax.local_theory \<^command_keyword>\<open>rtg_cases\<close>
  "define ordered pattern productions"
  (equations >> (fn (fs,eqs) => Function_Fun.add_fun_cmd fs eqs Function_Fun.fun_config false))
val _ = Outer_Syntax.local_theory \<^command_keyword>\<open>rtg_primitive\<close>
  "define structurally recursive productions"
  (equations >> (fn (fs,eqs) => snd o BNF_LFP_Rec_Sugar.primrec_cmd false [] fs eqs))
val _ = Outer_Syntax.local_theory_to_proof' \<^command_keyword>\<open>rtg_recursive\<close>
  "define recursive productions with explicit termination proof"
  (Scan.optional (Parse.$$$ "(" |-- word "sequential" --| Parse.$$$ ")" >> K true) false -- equations
    >> (fn (seq,(fs,eqs)) => Function.function_cmd fs eqs
      (Function_Common.FunctionConfig {sequential=seq,default=NONE,domintros=false,partials=true})))

(* Premises in a relational right-hand side compose from left to right.
   Variables present only on the right are the intermediate witnesses. *)
fun deduction f row =
  let
    val (l,r) = split_at_token "::=" row
    val (name,xs) = head_of l
    val (intro,prems) = (case r of
        Group ("[",[Atom "intro"],_) :: rest => ([Token.make_src ("intro",Position.none) []],rest)
      | _ => ([],r))
    val ps = if prems = [Atom "empty"] then [] else map (par o source) (fields ";" prems)
    val prop = space_implode " \<Longrightarrow> " (ps @ [lhs f xs])
  in (((Binding.name name,intro),prop),[],[]) end
val _ = Outer_Syntax.local_theory \<^command_keyword>\<open>rtg_relation\<close>
  "define an inductive grammar relation"
  ((header >> fix) -- Parse.for_fixes -- body >> (fn ((decl as (b,_,_),params),ts) =>
    snd o Inductive.add_inductive_cmd true false [decl] params
      (map (deduction (Binding.name_of b)) (fields "|" ts)) []))
end
\<close>

end
