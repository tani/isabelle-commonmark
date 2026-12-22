theory RTG_Structure
  imports RTG_Syntax
  keywords "rtg_structure" :: thy_decl
begin

section \<open>Declarative structure rules\<close>

text \<open>A structure command is one cartouche of BNF-style rules:

  @{text [display] "Inline ::= Text(source) | SoftBreak | Emphasis(Inline*)
Block(a) ::= Paragraph(a) | BlockQuote(Block(a)*) | ListBlock(nat?,bool,Block(a)**)
Document ::= Block(Inline*)*"}

  A capitalised head names a type, @{text snake_case}d: @{text Inline} defines
  @{text inline} and @{text "Block(a)"} defines @{text "'a block"}. A rule with
  several alternatives, or whose alternatives are constructors, is an ordinary
  datatype, elaborated by the datatype package; a rule whose only alternative
  is a type expression is a type synonym. In argument positions, lowercase
  words are HOL types or the rule's parameters, a capitalised word is a rule
  (with its arguments in parentheses), and the suffixes @{text "*"} and
  @{text "?"} mean @{text list} and @{text option}; they may be stacked.
  Constructors take comma-separated argument types. Rules are elaborated in
  order, so a rule can only mention itself and earlier rules.\<close>

ML \<open>
structure RTG_Structure =
struct

fun is_id s = s <> "" andalso (Symbol.is_ascii_letter s orelse Symbol.is_ascii_digit s
  orelse s = "_" orelse s = "'")
fun is_word w = forall (fn c => is_id c) (Symbol.explode w)
fun upper w = Symbol.is_ascii_upper (hd (Symbol.explode w))

fun tokenize text =
  let
    fun go [] acc = rev acc
      | go (":" :: ":" :: "=" :: r) acc = go r ("::=" :: acc)
      | go (c :: r) acc =
          if Symbol.is_blank c then go r acc
          else if is_id c then
            let val w = take_prefix is_id (c :: r)
                val r' = drop (length w) (c :: r)
            in go r' (implode w :: acc) end
          else if member (op =) ["(", ")", ",", "*", "?", "|"] c then go r (c :: acc)
          else error ("Unexpected symbol in structure rule: " ^ quote c)
  in go (Symbol.explode text) [] end

(* matching parenthesis: tokens after "(" *)
fun group toks =
  let
    fun go _ [] = error "Unbalanced parentheses in structure rules"
      | go 0 (")" :: r) = ([], r)
      | go n (t :: r) =
          let val n' = if t = "(" then n + 1 else if t = ")" then n - 1 else n
              val (a, b) = go n' r
          in (t :: a, b) end
  in go 0 toks end

type rule = {name: string, params: string list, rhs: string list}

fun rules toks =
  let
    fun head (name :: "::=" :: r) = SOME (name, [], r)
      | head (name :: "(" :: r) =
          (case group r of
             (ps, "::=" :: r') => SOME (name, ps, r')
           | _ => NONE)
      | head _ = NONE
    fun split acc cur [] = rev (case cur of NONE => acc | SOME (h, b) => (h, rev b) :: acc)
      | split acc cur (ts as t :: r) =
          (case (is_word t andalso upper t, head ts) of
             (true, SOME (name, ps, r')) =>
               split (case cur of NONE => acc | SOME (h, b) => (h, rev b) :: acc)
                 (SOME ((name, ps), [])) r'
           | _ =>
              (case cur of
                 NONE => error "Structure rules must start with a rule head"
               | SOME (h, b) => split acc (SOME (h, t :: b)) r))
    fun params ps =
      let val ps' = filter (fn p => p <> ",") ps
      in if forall (fn p => is_word p andalso not (upper p)) ps' then ps'
         else error "Rule parameters must be lowercase words" end
  in map (fn ((name, ps), rhs) => {name = name, params = params ps, rhs = rhs}) (split [] NONE toks) end

fun snake w =
  let
    fun go _ [] = []
      | go first (c :: r) =
          if Symbol.is_ascii_upper c then
            (if first then [] else ["_"]) @ [String.map Char.toLower c] @ go false r
          else c :: go false r
  in implode (go true (Symbol.explode w)) end

fun par s = "(" ^ s ^ ")"

(* type expression; returns the HOL type text and remaining tokens *)
fun typ (known: (string * int) list) ps toks =
  let
    fun arglist ts =
      let val (a, r) = typ known ps ts in
        case r of
          "," :: r' => let val (b, r'') = arglist r' in (a :: b, r'') end
        | ")" :: r' => ([a], r')
        | _ => error "Expected , or ) in structure type"
      end
    fun atom (w :: r) =
          if not (is_word w) then error ("Expected a type, found " ^ quote w) else
          let
            val (args, r') = (case r of "(" :: r1 => arglist r1 | _ => ([], r))
            val n = length args
            val name =
              if upper w then
                (case AList.lookup (op =) known w of
                   SOME k => if k = n then snake w
                     else error ("Rule " ^ w ^ " expects " ^ string_of_int k ^ " arguments")
                 | NONE => error ("Unknown rule " ^ w))
              else if n = 0 andalso member (op =) ps w then "'" ^ w
              else w
            val t = if member (op =) ps w andalso not (upper w) then
                      (if n = 0 then name else error "Type parameter applied to arguments")
                    else case args of
                        [] => name
                      | [a] => par a ^ " " ^ name
                      | _ => par (commas args) ^ " " ^ name
          in (t, r') end
      | atom [] = error "Unexpected end of structure rule"
    fun post (t, "*" :: r) = post (par t ^ " list", r)
      | post (t, "?" :: r) = post (par t ^ " option", r)
      | post x = x
  in post (atom toks) end

fun alternatives toks =
  let fun go cur [] = [rev cur]
        | go cur ("|" :: r) = rev cur :: go [] r
        | go cur ("(" :: r) = let val (g, r') = group r in go (")" :: rev g @ ["("] @ cur) r' end
        | go cur (t :: r) = go (t :: cur) r
  in go [] toks end

fun constructor known ps alt =
  case alt of
    c :: r =>
      if not (is_word c andalso upper c) then error ("Expected a constructor name, found " ^ quote c)
      else if AList.defined (op =) known c then error ("Constructor clashes with rule " ^ c)
      else
        let
          fun args ts =
            let val (a, r') = typ known ps ts in
              case r' of "," :: r'' => let val (b, rest) = args r'' in (a :: b, rest) end
                       | _ => ([a], r') end
          val tys = (case r of
              [] => []
            | "(" :: r1 =>
                let val (inner, rest) = group r1
                    val (tys, left) = args inner
                in if null left andalso null rest then tys
                   else error ("Trailing text after constructor " ^ c) end
            | _ => error ("Expected ( after constructor " ^ c))
        in space_implode " " (c :: map quote tys) end
  | [] => error "Empty alternative in structure rule"

fun is_synonym known alts =
  (case alts of
     [w :: _] => not (upper w) orelse AList.defined (op =) known w
   | _ => false)

fun run_datatype text lthy =
  let
    val toks = Token.explode (Thy_Header.get_keywords' lthy) Position.none text
      |> filter Token.is_proper
    val cmd = BNF_FP_Def_Sugar.parse_co_datatype_cmd BNF_Util.Least_FP BNF_LFP.construct_lfp
  in
    (case Scan.error (Scan.finite Token.stopper cmd) toks of
       (f, []) => f lthy
     | _ => error "Malformed generated datatype")
  end

fun elaborate (known, lthy) ({name, params, rhs}: rule) =
  let
    val alts = alternatives rhs
    val known' = (name, length params) :: known
    val tvs = map (fn p => "'" ^ p) params
  in
    if is_synonym known alts then
      let val (t, rest) = typ known params (hd alts)
          val _ = if null rest then () else error ("Trailing text in rule " ^ name)
      in (known', lthy |> Typedecl.abbrev_cmd (Binding.name (snake name), tvs, NoSyn) t |> snd) end
    else
      let
        val lhs = (case tvs of [] => "" | [v] => v ^ " " | _ => par (commas tvs) ^ " ")
        val ctrs = map (constructor known' params) alts
        val text = lhs ^ snake name ^ " = " ^ space_implode " | " ctrs
      in (known', run_datatype text lthy) end
  end

fun structure_cmd text lthy =
  let val rs = rules (tokenize text)
  in if null rs then error "Empty structure" else #2 (fold (fn r => fn st => elaborate st r) rs ([], lthy)) end

val _ = Outer_Syntax.local_theory \<^command_keyword>\<open>rtg_structure\<close>
  "define datatypes and type synonyms from declarative structure rules"
  (Parse.$$$ "where" |-- Parse.cartouche >> structure_cmd)

end
\<close>

end
