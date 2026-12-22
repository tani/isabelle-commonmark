theory RTG_Templates
  imports RTG_Syntax
  keywords "rtg_emission" "rtg_template" "rtg_output" :: thy_decl
begin

section \<open>Output templates\<close>

text \<open>Templates define the event streams of a serializer declaratively. A
  rule \<open>render C(x) ::= ...\<close> names a constructor, and the right-hand side lists
  output words (registered with \<open>rtg_literals\<close>), escaped or raw text, and
  recursive calls. The commands generate ordinary primitive recursive functions
  and definitions, not an interpreter.

  \<^item> \<open>rtg_emission\<close> names the event constructors that templates target.
  \<^item> \<open>rtg_template\<close> defines mutually primitive recursive functions. A
    bracketed parameter is the Boolean mode flag; a rule headed by its name
    replaces the \<open>render\<close> rule when the flag holds.
  \<^item> \<open>rtg_output\<close> defines one non-recursive function by case analysis.

  Adjacent single events are grouped in one list literal, and groups and
  computed segments are joined by right-nested append.\<close>

ML \<open>
structure RTG_Templates =
struct

(* Output vocabulary *)

structure Emission = Theory_Data
(
  type T = (string * string) list;
  val empty = [];
  fun merge (a, b) =
    if a = b orelse null b then a
    else if null a then b
    else error "Conflicting RTG emission vocabularies";
);

val emission_keys = ["glyph", "verbatim", "url", "fresh", "mark", "char"];

fun emission ctxt key =
  (case AList.lookup (op =) (Emission.get (Proof_Context.theory_of ctxt)) key of
    SOME c => c
  | NONE => error ("Missing rtg_emission entry " ^ quote key));

fun declare_emission rows lthy =
  let
    val keys = map fst rows;
    val _ =
      if sort_strings keys = sort_strings emission_keys then ()
      else error ("rtg_emission needs exactly: " ^ commas emission_keys);
    val _ = map (fn (_, c) => Proof_Context.read_const {proper = true, strict = false} lthy c) rows;
  in Local_Theory.background_theory (Emission.map (K rows)) lthy end;

val _ = Outer_Syntax.local_theory \<^command_keyword>\<open>rtg_emission\<close>
  "declare the event constructors targeted by RTG templates"
  (Scan.repeat1 (Parse.short_ident -- Parse.name) >> declare_emission);


(* Template syntax *)

datatype mode = Inherit | Force of bool | Under of string;

datatype item =
    Lit of string
  | Fresh
  | Newline
  | Glyph of string
  | Verb of string
  | Url of string
  | Pick of string * ((string * string list) * string) list
  | Call of mode * string
  | Use of string * string;

datatype test = Empty of string | Equal of string * int;

datatype body = Items of item list | Cond of test * body * body;

datatype kind = Render | Flagged;

type pattern = string * string list;

type rule = kind * pattern * body;

fun word s =
  Scan.one (fn tok => Token.content_of tok = s andalso
    (Token.is_kind Token.Ident tok orelse Token.is_kind Token.Sym_Ident tok orelse
     Token.is_kind Token.Keyword tok orelse Token.is_kind Token.Command tok)) >> Token.content_of;

val reserved =
  ["render", "not", "glyph", "verbatim", "url", "fresh", "pick", "if", "then", "else", "of",
   "empty", "until", "under", "match", "newline"];

fun ident bad =
  Scan.unless (Scan.one (fn tok => member (op =) bad (Token.content_of tok) andalso
      not (Token.is_kind Token.String tok))) (Scan.one (Token.is_kind Token.Ident) >> Token.content_of);

val name = Scan.one (fn tok => Token.is_kind Token.Ident tok orelse Token.is_kind Token.Long_Ident tok)
  >> Token.content_of;

fun atom bad toks =
  (ident bad ||
   (Parse.nat >> string_of_int) ||
   (word "(" |-- Scan.repeat1 (atom bad) --| word ")" >> (RTG_Syntax.par o space_implode " "))) toks;

(* Constructor pattern; "_" is a wildcard. *)
fun pattern bad : pattern parser =
  name -- Scan.optional (word "(" |-- Parse.enum1 "," (ident bad || word "_") --| word ")") [];

fun pattern_text (c, []) = c
  | pattern_text (c, args) = RTG_Syntax.par (space_implode " " (c :: args));

fun head flag =
  Scan.first [word "render" >> K Render, (case flag of SOME f => word f >> K Flagged | NONE => Scan.fail)]
    -- pattern [] --| word "::=";

fun test bad =
  (word "empty" |-- atom bad >> Empty) ||
  (atom bad --| word "=" -- Parse.nat >> Equal);

fun body flag section toks =
  let
    val bad = reserved @ the_list flag
    fun item toks =
      Scan.unless (head flag >> K () || section >> K ())
       (Scan.first
         [Parse.string >> Lit,
          word "newline" >> K Newline,
          word "fresh" >> K Fresh,
          word "glyph" |-- atom bad >> Glyph,
          word "verbatim" |-- atom bad >> Verb,
          word "url" |-- atom bad >> Url,
          word "pick" |-- atom bad --| word "of" --
            Parse.enum1 "|" (pattern bad --| word "::=" -- Parse.string) >> Pick,
          word "render" |-- ident bad -- Scan.option (word "under" |-- ident bad) >>
            (fn (x, NONE) => Call (Inherit, x) | (x, SOME v) => Call (Under v, x)),
          word "not" |-- (case flag of SOME f => word f | NONE => Scan.fail) |-- ident bad >>
            (fn x => Call (Force false, x)),
          (case flag of SOME f => word f |-- ident bad >> (fn x => Call (Force true, x)) | NONE => Scan.fail),
          ident bad -- atom bad >> Use]) toks
  in
    ((word "if" |-- test bad) -- (word "then" |-- body flag section) --
        (word "else" |-- body flag section) >> (fn ((t, a), b) => Cond (t, a, b)) ||
      Scan.repeat item >> Items) toks
  end;

fun rule flag section : rule parser =
  head flag -- body flag section >> (fn ((k, p), b) => (k, p, b));

val section_head = ident [] --| word ":";


(* Event text *)

fun fail_literal s = error ("Unregistered RTG output word " ^ quote s);

(* Registered output words denote tags; other literals may only be spaces; use newline for a line feed. *)
fun char_event ctxt c =
  emission ctxt "verbatim" ^ " " ^ RTG_Syntax.par (emission ctxt "char" ^ " " ^ string_of_int (ord (String.str c)));

fun literal ctxt s =
  let
    val mark = emission ctxt "mark"
    fun char c = char_event ctxt (String.sub (c, 0))
  in
    (case try (RTG_Syntax.literal_name ctxt) s of
      SOME tag => [mark ^ " " ^ tag]
    | NONE =>
        if s <> "" andalso forall (fn c => c = " ") (raw_explode s)
        then map char (raw_explode s)
        else fail_literal s)
  end;

datatype piece = Ev of string | Seg of string;

fun run [] = []
  | run vs = [Seg ("[" ^ commas (rev vs) ^ "]")];

fun join pieces =
  let
    fun go [] acc = run acc
      | go (Ev e :: ps) acc = go ps (e :: acc)
      | go (Seg s :: ps) acc = run acc @ (Seg s :: go ps [])
    val segs = go pieces []
  in
    if null segs then "[]"
    else space_implode " @ " (map (fn Seg s => s | Ev s => s) segs)
  end;

fun test_text (Empty a) = RTG_Syntax.par (a ^ " = []")
  | test_text (Equal (a, n)) = RTG_Syntax.par (a ^ " = " ^ string_of_int n);

type entry = {name: string, params: (string * bool) list, subject: typ};

fun call_text ({name, params, ...}: entry) mode x =
  space_implode " " (name :: map (fn (p, is_flag) =>
    if not is_flag then p
    else (case mode of Inherit => p | Force b => if b then "True" else "False" | Under v => v)) params @ [x]);

fun body_text ctxt resolve (Items items) =
      let
        fun piece (Lit s) = map Ev (literal ctxt s)
          | piece Fresh = [Ev (emission ctxt "fresh")]
          | piece Newline = [Ev (char_event ctxt #"\n")]
          | piece (Glyph a) = [Seg (space_implode " " ["map", emission ctxt "glyph", a])]
          | piece (Verb a) = [Seg (space_implode " " ["map", emission ctxt "verbatim", a])]
          | piece (Url a) = [Seg (space_implode " " ["map", emission ctxt "url", a])]
          | piece (Pick (a, arms)) =
              let
                fun arm (p, s) =
                  (case try (RTG_Syntax.literal_name ctxt) s of
                    SOME tag => pattern_text p ^ " \<Rightarrow> " ^ tag
                  | NONE => fail_literal s)
                val cases = RTG_Syntax.par ("case " ^ a ^ " of " ^ space_implode " | " (map arm arms))
              in [Ev (emission ctxt "mark" ^ " " ^ cases)] end
          | piece (Call (mode, x)) = let val e = resolve x in [Seg (call_text e mode x)] end
          | piece (Use (f, a)) = [Seg (f ^ " " ^ a)]
      in join (maps piece items) end
  | body_text ctxt resolve (Cond (t, a, b)) =
      RTG_Syntax.par ("if " ^ test_text t ^ " then " ^ body_text ctxt resolve a ^
        " else " ^ body_text ctxt resolve b);


(* Recursive templates: mutually primitive recursive functions over datatypes *)

fun normalize_sorts T = Term.map_atyps (fn TFree (a, _) => TFree (a, []) | U => U) T;

fun prepare_signature lthy ((b, params), ty_text) =
  let
    val (arg_tys, _) = strip_type (Syntax.read_typ lthy ty_text);
    val _ = if length arg_tys > length params then ()
      else error ("RTG template " ^ quote (Binding.name_of b) ^ " lacks a subject argument");
    val _ = ListPair.app (fn ((p, is_flag), T) =>
        if is_flag andalso T <> \<^typ>\<open>bool\<close>
        then error ("Flag parameter " ^ quote p ^ " must be bool") else ())
      (params, arg_tys);
  in {name = Binding.name_of b, params = params, subject = List.last arg_tys} : entry end;

fun group_rules rules =
  let
    fun add (k, p, b) groups =
      let val key = pattern_text p
      in
        (case AList.lookup (op =) groups key of
          NONE => groups @ [(key, (p, [(k, b)]))]
        | SOME (p', ks) =>
            if p' <> p then error ("Rules for " ^ quote key ^ " bind different variables")
            else if AList.defined (op =) ks k then error ("Duplicate RTG rule for " ^ quote key)
            else AList.update (op =) (key, (p', ks @ [(k, b)])) groups)
      end
  in fold add rules [] end;

fun section_specs lthy flag fns (fname, rules) =
  let
    val entry as {name, params, ...} =
      (case find_first (fn {name, ...} => name = fname) fns of
        SOME e => e
      | NONE => error ("Unknown RTG function " ^ quote fname));
    val lhs_params = map fst params;
    fun resolve_in vars x =
      (case AList.lookup (op =) vars x of
        NONE => error ("Unknown variable " ^ quote x ^ " in RTG rule")
      | SOME T =>
          (case filter (fn {subject, ...} => normalize_sorts subject = normalize_sorts T) fns of
            [e] => e
          | [] => error ("No RTG function handles variable " ^ quote x ^ " of type " ^
                   Syntax.string_of_typ lthy T)
          | _ => error ("Ambiguous RTG function for variable " ^ quote x)));
    fun spec (key, ((_, args), ks)) =
      let
        val _ = if member (op =) args "_" then error "Wildcards are only allowed in attribute rules" else ();
        val pat = Syntax.check_term lthy
          (Type.constraint (#subject entry) (Syntax.parse_term lthy key));
        val vars = map (fn (x, T) => (x, T)) (Term.add_frees pat []);
        val resolve = resolve_in vars;
        fun text k = Option.map (body_text lthy resolve) (AList.lookup (op =) ks k);
        val rhs =
          (case (text Render, text Flagged) of
            (SOME r, NONE) => r
          | (SOME r, SOME f) =>
              RTG_Syntax.par ("if " ^ the flag ^ " then " ^ f ^ " else " ^ r)
          | (NONE, _) => error ("RTG rule for " ^ quote key ^ " lacks a render case"));
      in ((Binding.empty_atts, space_implode " " (name :: lhs_params @ [key]) ^ " = " ^ rhs), [], []) end;
  in map spec (group_rules rules) end;

fun check_sections fns sections =
  let
    val names = map #name fns and given = map fst sections;
    val _ = if sort_strings names = sort_strings given then ()
      else error ("RTG template needs one section for each of: " ^ commas_quote names);
  in () end;

fun check_shape fns =
  (case distinct (op =) (map #params fns) of
    [_] => ()
  | _ => error "RTG template functions must share the same parameters");

fun read_text ctxt what scan text =
  let
    val toks = Token.explode0 (Thy_Header.get_keywords' ctxt) text |> filter Token.is_proper;
    fun msg (toks, _) () = "Bad RTG " ^ what ^ " near " ^
      quote (space_implode " " (map Token.content_of (take 4 toks)));
  in
    (case Scan.error (Scan.finite Token.stopper (Scan.!! msg scan)) toks of
      (x, []) => x
    | (_, rest) => error (msg (rest, NONE) ()))
  end;

fun flag_name fns =
  (case distinct (op =) (map fst (filter snd (maps #params fns))) of
    [] => NONE
  | [f] => SOME f
  | _ => error "RTG template has two flag parameters");

fun template_cmd (sigs, text) lthy =
  let
    val fns = map (prepare_signature lthy) sigs;
    val _ = check_shape fns;
    val flag = flag_name fns;
    val section = section_head;
    val parse = Scan.repeat1 (section -- Scan.repeat (rule flag section));
    val sections = read_text lthy "template" parse text;
    val _ = check_sections fns sections;
    val specs = maps (section_specs lthy flag fns) sections;
    val fixes = map (fn ((b, _), ty) => (b, SOME ty, NoSyn)) sigs;
  in snd (BNF_LFP_Rec_Sugar.primrec_cmd true [] fixes specs lthy) end;

val param = (Scan.one (Token.is_kind Token.Ident) >> (fn t => (Token.content_of t, false))) ||
  (word "[" |-- Parse.short_ident --| word "]" >> (fn p => (p, true)));

val template_sig = Parse.binding -- Scan.repeat param -- (word "::" |-- Parse.typ);

val _ = Outer_Syntax.local_theory \<^command_keyword>\<open>rtg_template\<close>
  "define mutually recursive event templates over datatypes"
  (Parse.and_list1 template_sig -- (word "where" |-- Parse.cartouche) >> template_cmd);


(* Attribute templates: one non-recursive function by case analysis *)

fun until_text p a =
  let
    val used = String.tokens (not o Char.isAlphaNum) (p ^ " " ^ a);
    val c = singleton (Name.variant_list used) "c";
  in
    RTG_Syntax.par ("takeWhile " ^ RTG_Syntax.par ("\<lambda>" ^ c ^ ". \<not> " ^ p ^ " " ^ c) ^ " " ^ a)
  end;

datatype attribute = Direct of body | Cases of string option * rule list;

fun output_cmd (((b, arg), ty), text) lthy =
  let
    val bad = reserved;
    val scrutinee =
      Scan.option (word "match" |-- Scan.first
        [word "until" |-- ident bad -- atom bad >> (fn (p, a) => until_text p a),
         atom bad]);
    val direct = body NONE Scan.fail >> Direct;
    val cases = scrutinee -- Scan.repeat1 (rule NONE Scan.fail) >> Cases;
    val resolve = fn x => error ("Recursive calls are not available in attribute " ^ quote x);
    val rhs =
      (case read_text lthy "attribute" (cases || direct) text of
        Direct b => body_text lthy resolve b
      | Cases (scrut, rules) =>
          let
            val _ = if forall (fn (k, _, _) => k = Render) rules then ()
              else error "Attribute templates only have render cases";
            fun arm_text (_, p, b) = pattern_text p ^ " \<Rightarrow> " ^ body_text lthy resolve b;
          in
            RTG_Syntax.par ("case " ^ the_default arg scrut ^ " of " ^ space_implode " | " (map arm_text rules))
          end);
  in RTG_Syntax.define (b, ty) (Binding.name_of b ^ " " ^ arg) rhs lthy end;

val _ = Outer_Syntax.local_theory \<^command_keyword>\<open>rtg_output\<close>
  "define an event attribute by case analysis"
  (Parse.binding -- Parse.short_ident -- (word "::" |-- Parse.typ) -- (word "where" |-- Parse.cartouche)
    >> output_cmd);

end;
\<close>

end
