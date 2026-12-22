theory RTG_Lexemes
  imports RTG_Syntax
  keywords "rtg_lexemes" :: thy_decl
begin

section \<open>Ordered lexeme decisions\<close>

text \<open>One command defines a decision over the leading symbols of a list. The body
  is a single cartouche of declarations and rules; it is parsed here and elaborated
  into an ordinary HOL definition (or @{command fun} equations), so every name
  is resolved and type checked by HOL.

  Declarations:
  \<^item> @{text "arguments a, b"}: parameters of the defined constant.
  \<^item> @{text "bind F(args) as w"}: continuation-bind a lookahead.
  \<^item> @{text "scan S as c, d"}: nested decision over the first symbols of list @{text S}
    (a decision tree that tests each position once, in rule order);
    @{text "scan S head c tail cs"}: ordered chain of guards on head and tail;
    @{text "equations head x tail xs"}: chain given as two function equations.
  \<^item> @{text "token T = value"}, @{text "predicate p, q"}: named symbol tests
    (@{text "x = value"} and @{text "p x"}). Tokens denote distinct values.
  \<^item> @{text "sequence J"}: rule actions are phrases joined by @{text J};
    @{text "advance F(args)"} prefixes each action with @{text "F args n"}, where
    @{text n} is the number of matched symbols (or the rule's @{text consuming} term); rules matching no symbol advance only when they state @{text consuming}.
    Without @{text sequence}, a rule action is one value.
  \<^item> @{text "production P(x) := calls"}: a parameterised action template.
  \<^item> @{text "R ::= sym ... [probe [via] E as pat] [consuming E] => action"}: a rule.
    A symbol is @{text "[b:]name"} with name a token, predicate, @{text any} or @{text end};
    binder @{text b} names the symbol in the action. A probe @{text E} yields an option;
    @{text None} falls through to the following rules. With @{text via}, @{text E} takes
    the continuation.\<close>

ML \<open>
structure RTG_Lexemes =
struct

datatype exp = Id of string | Num of int | Str of string | App of string * exp list
  | Lst of exp list | Tup of exp list

val par = RTG_Syntax.par

fun render (Id s) = s
  | render (Num n) = string_of_int n
  | render (Str s) =
      if size s = 1 andalso Char.isAscii (String.sub (s, 0))
      then par ("ASCII " ^ RTG_Syntax.literal s) else error "Expected one ASCII character"
  | render (App (f, xs)) = par (space_implode " " (f :: map render xs))
  | render (Lst xs) = "[" ^ commas (map render xs) ^ "]"
  | render (Tup xs) = par (commas (map render xs))

fun ids (Id s) = [s]
  | ids (App (_, xs)) = maps ids xs
  | ids (Lst xs) = maps ids xs
  | ids (Tup xs) = maps ids xs
  | ids _ = []

fun subst m (Id s) = (case AList.lookup (op =) m s of SOME e => e | NONE => Id s)
  | subst m (App (f, xs)) = App (f, map (subst m) xs)
  | subst m (Lst xs) = Lst (map (subst m) xs)
  | subst m (Tup xs) = Tup (map (subst m) xs)
  | subst _ e = e

(* parsing *)

fun is_word tok = Token.is_kind Token.Ident tok orelse Token.is_kind Token.Sym_Ident tok orelse
  Token.is_kind Token.Keyword tok orelse Token.is_kind Token.Command tok
fun kw s = Scan.one (fn tok => Token.content_of tok = s andalso is_word tok) >> Token.content_of
val ident = Scan.one (Token.is_kind Token.Ident) >> Token.content_of
fun enum1 p = p -- Scan.repeat (kw "," |-- p) >> op ::

fun exp toks =
  ((Parse.nat >> Num) ||
   (Parse.string >> Str) ||
   (kw "[" |-- Scan.optional (enum1 exp) [] --| kw "]" >> Lst) ||
   (kw "(" |-- enum1 exp --| kw ")" >> (fn [e] => e | es => Tup es)) ||
   (ident -- Scan.option (kw "(" |-- Scan.optional (enum1 exp) [] --| kw ")") >>
     (fn (f, NONE) => Id f | (f, SOME []) => Id f | (f, SOME xs) => App (f, xs)))) toks

val decl_words = ["token", "predicate", "production", "arguments", "bind", "scan",
  "equations", "sequence", "advance"]
val stmt_start =
  Scan.one (fn tok => member (op =) decl_words (Token.content_of tok) andalso is_word tok) >> K () ||
  (ident -- kw "::=" >> K ())
val calls = Scan.repeat1 (Scan.unless stmt_start exp)

type raw_sym = string option * string
type raw_rule = {name: string, syms: raw_sym list,
  probe: (bool * exp * string list * string) option, consuming: exp option, action: exp list}

datatype shape = Nested of string list | Chain of string * string | Equations of string * string

datatype stmt =
    Arguments of string list
  | Bind of exp * string
  | Scan of exp * shape
  | Sequence of string
  | Advance of exp
  | Token_ of string * exp
  | Predicates of string list
  | Production of string * string list * exp list
  | Rule of raw_rule

val name = ident || kw "end"
val raw_sym = Scan.unless (kw "probe" || kw "consuming" || kw "=>" || kw "\<Rightarrow>")
  (name -- Scan.option (kw ":" |-- name)) >>
  (fn (a, NONE) => (NONE, a) | (a, SOME b) => (SOME a, b))
val pattern = (ident >> (fn x => ([x], x))) ||
  (kw "(" |-- enum1 ident --| kw ")" >> (fn xs => (xs, par (commas xs))))
val arrow = kw "=>" || kw "\<Rightarrow>"

val rule =
  ident --| kw "::=" -- Scan.repeat1 raw_sym --
  Scan.option (kw "probe" |-- Scan.optional (kw "via" >> K true) false -- exp --|
    kw "as" -- pattern) --
  Scan.option (kw "consuming" |-- exp) --| arrow -- calls >>
  (fn ((((n, syms), probe), consuming), action) =>
    Rule {name = n, syms = syms, consuming = consuming, action = action,
      probe = Option.map (fn (((via, e), (vs, pat))) => (via, e, vs, pat)) probe})

val stmt =
  (kw "arguments" |-- enum1 ident >> Arguments) ||
  (kw "bind" |-- exp --| kw "as" -- ident >> Bind) ||
  (kw "scan" |-- exp -- ((kw "as" |-- enum1 ident >> Nested) ||
      (kw "head" |-- ident -- (kw "tail" |-- ident) >> Chain)) >> Scan) ||
  (kw "equations" |-- kw "head" |-- ident -- (kw "tail" |-- ident) >>
    (fn ht => Scan (Id "", Equations ht))) ||
  (kw "sequence" |-- ident >> Sequence) ||
  (kw "advance" |-- exp >> Advance) ||
  (kw "token" |-- ident --| kw "=" -- exp >> Token_) ||
  (kw "predicate" |-- enum1 ident >> Predicates) ||
  (kw "production" |-- ident -- Scan.optional (kw "(" |-- enum1 ident --| kw ")") [] --|
    kw ":" --| kw "=" -- calls >> (fn ((n, ps), body) => Production (n, ps, body))) ||
  rule

(* elaboration *)

datatype test = Tok of string | Pred of string | Any | End
type sym = {bind: string option, test: test}
type rule = {name: string, syms: sym list,
  probe: (bool * exp * string list * string) option, consuming: exp option, action: exp list}
type entry = {rule: rule, syms: sym list, ok: bool}

fun same (Tok a) (Tok b) = a = b
  | same (Pred a) (Pred b) = a = b
  | same _ _ = false
fun disjoint (Tok a) (Tok b) = a <> b
  | disjoint _ _ = false

fun single what xs = (case xs of [] => NONE | [x] => SOME x | _ => error ("Duplicate " ^ what))

fun elaborate (b, ty) src lthy =
  let
    val (text, pos) = Input.source_content src
    val toks = Token.explode (Thy_Header.get_keywords' lthy) pos text |> filter Token.is_proper
    val (stmts, rest) = Scan.finite Token.stopper (Scan.repeat stmt) toks
    val _ = (case rest of [] => () | t :: _ =>
      error ("Bad lexeme declaration" ^ Position.here (Token.pos_of t) ^ ": " ^ Token.print t))
    val used = String.tokens (not o Char.isAlphaNum) text
    val fname = Binding.name_of b

    val arguments = these (single "arguments" (map_filter (fn Arguments a => SOME a | _ => NONE) stmts))
    val bind = single "bind" (map_filter (fn Bind a => SOME a | _ => NONE) stmts)
    val (scan_exp, shape) = (case map_filter (fn Scan a => SOME a | _ => NONE) stmts of
        [s] => s | _ => error "Expected exactly one scan or equations declaration")
    val seq = single "sequence" (map_filter (fn Sequence a => SOME a | _ => NONE) stmts)
    val advance = single "advance" (map_filter (fn Advance a => SOME a | _ => NONE) stmts)
    val tokens = map_filter (fn Token_ a => SOME a | _ => NONE) stmts
    val preds = maps (fn Predicates a => a | _ => []) stmts
    val templates = map_filter (fn Production a => SOME a | _ => NONE) stmts
    val raw_rules = map_filter (fn Rule a => SOME a | _ => NONE) stmts

    val _ = if has_duplicates (op =) (map fst tokens @ preds @ map #1 templates)
      then error "Duplicate token, predicate or production name" else ()
    val _ = if has_duplicates (op =) (map #name raw_rules) then error "Duplicate rule name" else ()
    fun distinct_values [] = ()
      | distinct_values ((n, v) :: r) =
          (case find_first (fn (_, w) => w = v) r of
            SOME (m, _) => error ("Tokens " ^ n ^ " and " ^ m ^ " denote the same value")
          | NONE => distinct_values r)
    val _ = distinct_values tokens

    fun resolve "any" = Any
      | resolve "end" = End
      | resolve n =
          if AList.defined (op =) tokens n then Tok n
          else if member (op =) preds n then Pred n
          else error ("Unknown lexeme symbol " ^ quote n)
    fun check_syms (r: raw_rule) =
      let
        val syms = map (fn (bd, n) => {bind = bd, test = resolve n}) (#syms r)
        val _ = if exists (fn {test = End, ...} => true | _ => false) (take (length syms - 1) syms)
          then error ("Rule " ^ #name r ^ ": end must be last") else ()
        val bs = map_filter #bind syms
        val _ = if has_duplicates (op =) bs then error ("Rule " ^ #name r ^ ": repeated binder") else ()
      in {name = #name r, syms = syms, probe = #probe r, consuming = #consuming r,
          action = #action r} : rule end
    val rules = map check_syms raw_rules
    val _ = if null rules then error "No lexeme rules" else ()

    val reached = Unsynchronized.ref ([] : string list)
    val value_mode = is_none seq

    fun token_value n = the (AList.lookup (op =) tokens n)
    fun test_text (Tok n) v = par v ^ " = " ^ par (render (token_value n))
      | test_text (Pred p) v = par (p ^ " " ^ v)
      | test_text _ _ = error "Internal: no test"

    val posvars = (case shape of Nested vs => vs | Chain (h, t) => [h, t]
      | Equations (h, t) => [h, t])
    val tail_names = Name.variant_list (posvars @ used) (replicate (length posvars + 1) "r")

    fun expand depth cs =
      if depth > 20 then error "Production templates are cyclic" else
      maps (fn c =>
        let val (f, args) = (case c of App (f, xs) => (f, xs) | Id f => (f, []) | _ => ("", []))
        in (case AList.lookup (op =) (map (fn (n, ps, bd) => (n, (ps, bd))) templates) f of
              NONE => [c]
            | SOME (ps, body) =>
                if length ps <> length args
                then error ("Production " ^ f ^ " expects " ^ string_of_int (length ps) ^ " arguments")
                else expand (depth + 1) (map (subst (ps ~~ args)) body))
        end) cs

    fun join parts = foldr1 (fn (p, q) => RTG_Syntax.app (the seq) [p, q]) parts

    fun leaf posexp (r: rule) fall =
      let
        val _ = reached := #name r :: ! reached
        val binders = map_filter I (map_index (fn (i, {bind = SOME x, ...}) => SOME (x, posexp i)
          | _ => NONE) (#syms r))
        val all = maps ids (#action r @ the_list (#consuming r) @
          (case #probe r of SOME (_, e, _, _) => [e] | NONE => []))
        val _ = (case filter (fn x => member (op =) posvars x andalso
            not (AList.defined (op =) binders x)) all of
          [] => () | x :: _ => error ("Rule " ^ #name r ^ ": unbound position variable " ^ x))
        val _ = (case #probe r of
            SOME (_, _, vs, _) => if exists (fn v => member (op =) posvars v orelse
                AList.defined (op =) binders v) vs
              then error ("Rule " ^ #name r ^ ": probe pattern shadows a symbol") else ()
          | NONE => ())
        val sub = subst binders
        val width = length (filter (fn {test = End, ...} => false | _ => true) (#syms r))
        val body =
          if value_mode then
            (case #action r of
              [a] => if is_some advance then error "advance needs sequence" else (case expand 0 [sub a] of [x] => render x | _ => error "Template expands to several terms")
            | _ => error ("Rule " ^ #name r ^ ": value rule needs one term"))
          else
            let
              val count = (case #consuming r of SOME k => sub k | NONE => Num width)
              val adv =
                if width = 0 andalso is_none (#consuming r) then []
                else (case advance of
                    NONE => []
                  | SOME (App (f, xs)) => [App (f, xs @ [count])]
                  | SOME (Id f) => [App (f, [count])]
                  | SOME _ => error "Bad advance declaration")
            in join (map render (expand 0 (adv @ map sub (#action r)))) end
      in
        (case #probe r of
          NONE => body
        | SOME (via, e, _, pat) =>
            let
              val e' = render (sub e)
              val v = singleton (Name.variant_list (posvars @ used)) "v"
              val arms = " of None \<Rightarrow> " ^ par (fall ()) ^ " | Some " ^ pat ^ " \<Rightarrow> " ^ par body
            in
              if via then par (par e' ^ " " ^ par (RTG_Syntax.lam v ("case " ^ v ^ arms)))
              else par ("case " ^ par e' ^ arms)
            end)
      end

    fun exhausted () = error "Lexeme rules are not exhaustive"

    fun finish_check () =
      (case filter_out (fn r => member (op =) (! reached) (#name r)) rules of
        [] => () | r :: _ => error ("Unreachable lexeme rule " ^ #name r))

    (* nested decision tree *)
    fun nested (vars as _) scr =
      let
        val n = length vars
        fun posexp i = Id (nth vars i)
        fun lf r fall = leaf posexp r fall
        fun at_list (es: entry list) p lst fall =
          (case es of
            [] => fall ()
          | e :: more =>
              (case #syms e of
                [] => lf (#rule e) (fn () => at_list more p lst fall)
              | _ =>
                  let
                    val v = if p < n then nth vars p
                      else error ("Rule " ^ #name (#rule e) ^ " has more symbols than the window")
                    val tl = if p + 1 < n then nth tail_names (p + 1) else "_"
                    val nil_es = map_filter (fn e => (case #syms e of
                        [] => SOME e
                      | [{test = End, ...}] => SOME {rule = #rule e, syms = [], ok = false}
                      | _ => NONE)) es
                    val cons_es = filter_out (fn e => (case #syms e of
                        {test = End, ...} :: _ => true | _ => false)) es
                    val nil_b = if null nil_es then fall () else at_list nil_es p lst fall
                    val cons_b = elem cons_es p v tl fall
                  in
                    par ("case " ^ par lst ^ " of [] \<Rightarrow> " ^ par nil_b ^ " | " ^ v ^ " # " ^ tl ^
                      " \<Rightarrow> " ^ par cons_b)
                  end))
        and elem (es: entry list) p v tl fall =
          (case es of
            [] => fall ()
          | e :: more =>
              (case #syms e of
                [] => lf (#rule e) (fn () => elem more p v tl fall)
              | s :: _ =>
                  let
                    fun sat (e: entry) = (case #syms e of
                      [] => true | s :: _ => #ok e orelse #test s = Any)
                  in
                    if sat e then
                      let
                        val (pre, post) = chop_prefix sat es
                        val adv = map (fn e => {rule = #rule e, syms = drop 1 (#syms e), ok = false}) pre
                      in at_list adv (p + 1) tl (fn () => elem post p v tl fall) end
                    else
                      let
                        val t = #test s
                        val then_es = map_filter (fn e => (case #syms e of
                            [] => SOME e
                          | s' :: r =>
                              if #ok e orelse #test s' = Any then SOME e
                              else if same (#test s') t then SOME {rule = #rule e, syms = #syms e, ok = true}
                              else if disjoint (#test s') t then NONE else SOME e)) es
                        val else_es = filter (fn e => (case #syms e of
                            [] => true
                          | s' :: _ => #ok e orelse #test s' = Any orelse not (same (#test s') t))) es
                      in
                        RTG_Syntax.cond (test_text t v) (elem then_es p v tl fall) (elem else_es p v tl fall)
                      end
                  end))
        val body = at_list (map (fn r => {rule = r, syms = #syms r, ok = false}) rules) 0 scr exhausted
      in body end

    (* ordered chain *)
    fun chain (h, t) =
      let
        fun tailexp k = funpow k (fn e => App ("tl", [e])) (Id t)
        fun posexp 0 = Id h
          | posexp i = App ("hd", [tailexp (i - 1)])
        fun lf r fall = leaf posexp r fall
        val (nil_rules, cons_rules) = List.partition
          (fn (r: rule) => (case #syms r of {test = End, ...} :: _ => true | _ => false)) rules
        val nil_rule = (case nil_rules of [r] => r
          | _ => error "Expected exactly one rule starting with end")
        val _ = if length (#syms nil_rule) = 1 then () else error "end rule has extra symbols"
        fun guards (r: rule) =
          let
            val s0 :: more = #syms r
            val g0 = (case #test s0 of Any => [] | tst => [test_text tst h])
            val (body, ended) = (case rev more of
                {test = End, ...} :: r' => (rev r', true) | _ => (more, false))
            val gs =
              if ended then
                let val vals = map (fn {test = Tok n, ...} => render (token_value n)
                  | _ => error ("Rule " ^ #name r ^ ": exact tails need tokens")) body
                in [par t ^ " = [" ^ commas vals ^ "]"] end
              else
                maps (fn (i, s) =>
                  let val tl = render (tailexp i)
                  in par tl ^ " \<noteq> []" ::
                    (case #test s of
                      Any => []
                    | Tok n => [par (render (App ("hd", [tailexp i]))) ^ " = " ^ par (render (token_value n))]
                    | Pred p => [par (p ^ " " ^ render (App ("hd", [tailexp i])))]
                    | End => []) end) (map_index I body)
          in g0 @ gs end
        fun go [] = exhausted ()
          | go (r :: more) =
              let val gs = guards r
              in
                (case (#probe r, gs) of
                  (SOME _, []) => lf r (fn () => go more)
                | (SOME _, _) => error ("Rule " ^ #name r ^ ": a probe rule cannot test symbols in a chain")
                | (NONE, []) => lf r (fn () => "")
                | (NONE, _) =>
                    RTG_Syntax.cond (space_implode " \<and> " (map par gs)) (lf r (fn () => "")) (go more))
              end
        val nil_b = lf nil_rule exhausted
        val cons_b = go cons_rules
      in (nil_b, cons_b) end

    val lhs = space_implode " " (fname :: arguments)
    val wrap = (case bind of
        NONE => (fn s => s)
      | SOME (e, w) => (fn s => par (par (render e) ^ " " ^ par (RTG_Syntax.lam w s))))
    fun finish rhs = (finish_check (); rhs)
  in
    (case shape of
      Nested vars =>
        let val scr = render scan_exp
        in RTG_Syntax.define (b, ty) lhs (finish (wrap (nested vars scr))) lthy end
    | Chain (h, t) =>
        let
          val scr = render scan_exp
          val (n, c) = chain (h, t)
          val rhs = "case " ^ par scr ^ " of [] \<Rightarrow> " ^ par n ^ " | " ^ h ^ " # " ^ t ^ " \<Rightarrow> " ^ par c
        in RTG_Syntax.define (b, ty) lhs (finish (wrap (par rhs))) lthy end
    | Equations (h, t) =>
        let
          val (n, c) = chain (h, t)
          val _ = finish_check ()
          fun eq s = ((Binding.empty_atts, s), [], [])
        in
          Function_Fun.add_fun_cmd [(b, SOME ty, NoSyn)]
            [eq (fname ^ " [] = " ^ par n), eq (fname ^ " (" ^ h ^ " # " ^ t ^ ") = " ^ par c)]
            Function_Fun.fun_config false lthy
        end)
  end

val _ = Outer_Syntax.local_theory \<^command_keyword>\<open>rtg_lexemes\<close>
  "define an ordered lexeme decision from declarations"
  (RTG_Syntax.header -- (RTG_Syntax.word "where" |-- Parse.input Parse.cartouche) >>
    (fn (spec, src) => elaborate spec src))

end
\<close>

end
