theory Delimiter_Attributes
  imports CommonMark_Syntax.Character_Attributes
begin

section \<open>Attribute summaries: delimiter runs and emphasis (CommonMark 6.2)\<close>

text \<open>The inline scanner hands this stage a stream of pieces. A
  @{text Node} is an opaque inline that emphasis never looks into. A
  @{text Delims} piece is a maximal run of @{text "*"} or @{text "_"}:
  delimiter, original length, can-open, can-close.\<close>

datatype piece = Node inline | Delims scalar nat bool bool

subsection \<open>Flanking classification of a run\<close>

text \<open>Every neighbour of a run is sorted into one of three classes. The
  boundary of the leaf counts as whitespace.\<close>

datatype nb_class = NbSpace | NbPunct | NbOther

rtg_attribute nb_class :: "scalar option \<Rightarrow> nb_class" where \<open>
  NeighbourClass(x) ::= match(x) {
      None => NbSpace
    | Some c => choose {
          Whitespace: unicode_space c => NbSpace
        | Punctuation: ascii_punct c \<or> unicode_punct c => NbPunct
        | _ => NbOther } }
\<close>

text \<open>@{text "make_delims before d len after"} classifies a run of
  @{text d} of length @{text len} that follows the character @{text before}
  and precedes @{text after}. A run left-flanks when what follows it is not
  whitespace, and, if it is punctuation, what precedes is whitespace or
  punctuation; right-flanking is the mirror image. Underscore additionally
  needs a punctuation neighbour on the side where it could be inside a
  word.\<close>

rtg_attribute make_delims ::
  "scalar option \<Rightarrow> scalar \<Rightarrow> nat \<Rightarrow> scalar option \<Rightarrow> piece" where \<open>
  MakeDelims(before, d, len, after) ::=
    let(b = nb_class before;
        a = nb_class after;
        lf = (a \<noteq> NbSpace \<and> (a \<noteq> NbPunct \<or> b \<noteq> NbOther));
        rf = (b \<noteq> NbSpace \<and> (b \<noteq> NbPunct \<or> a \<noteq> NbOther))) {
      test (d = scalar_of (ASCII ''_'')) {
        Delims d len (lf \<and> (\<not> rf \<or> b = NbPunct)) (rf \<and> (\<not> lf \<or> a = NbPunct))
      } otherwise {
        Delims d len lf rf } }
\<close>

subsection \<open>Resolution with an explicit stack\<close>

text \<open>The stack holds everything read so far, most recent entry first. An
  entry is either a finished inline or a delimiter run that may still be
  opened against: delimiter, original length, remaining count, and whether
  it could also close.\<close>

datatype ec_entry = EcDone inline | EcOpen scalar nat nat bool

text \<open>The result of a search down the stack: the inlines passed on the way
  (in document order), and the opener found with the stack below it.\<close>

datatype ec_hit = EcHit "inline list" nat nat bool "ec_entry list"

text \<open>While a closer run is being matched, it is kept as the pending item:
  delimiter, original length, remaining count and can-open.\<close>

datatype ec_cursor = EcIdle | EcPending scalar nat nat bool

rtg_attribute ec_inline :: "ec_entry \<Rightarrow> inline" where \<open>
  EntryInline(e) ::= match(e) {
      EcDone i => i
    | EcOpen d _ n _ => Text (replicate n d) }
\<close>

rtg_cases ec_collect :: "ec_entry list \<Rightarrow> inline list \<Rightarrow> inline list" where \<open>
  ec_collect([], acc) ::= acc
| ec_collect(e # es, acc) ::= ec_collect es (ec_inline e # acc)
\<close>

text \<open>An opener for a closer of delimiter @{text d}, original length
  @{text orig} and can-open flag @{text co}: the same delimiter, something
  left, and if either side can both open and close the two original
  lengths must not sum to a multiple of 3 unless the opener's is one.\<close>

rtg_attribute ec_fits ::
  "scalar \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> scalar \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> bool" where \<open>
  OpenerFits(d, orig, co, d', lo, n, cc) ::=
    d' = d \<and> n \<noteq> 0 \<and>
    \<not> ((co \<or> cc) \<and> (lo + orig) mod 3 = 0 \<and> lo mod 3 \<noteq> 0)
\<close>

rtg_cases ec_seek ::
  "scalar \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> ec_entry list \<Rightarrow> inline list \<Rightarrow> ec_hit option" where \<open>
  ec_seek(d, orig, co, [], acc) ::= None
| ec_seek(d, orig, co, EcDone i # es, acc) ::= ec_seek d orig co es (i # acc)
| ec_seek(d, orig, co, EcOpen d' lo n cc # es, acc) ::=
    choose {
      ec_fits d orig co d' lo n cc => Some (EcHit acc lo n cc es)
    | _ => ec_seek d orig co es (Text (replicate n d') # acc)
    }
\<close>

rtg_cases ec_size :: "ec_cursor \<Rightarrow> nat" where \<open>
  ec_size(EcIdle) ::= 0
| ec_size(EcPending _ _ m _) ::= Suc m
\<close>

text \<open>Pending closers are retried after each match with what is left of
  them; this terminates because either the remaining count drops or the
  closer is shelved and the next piece is read.\<close>

rtg_recursive (sequential) ec_loop ::
  "ec_entry list \<Rightarrow> ec_cursor \<Rightarrow> piece list \<Rightarrow> inline list" where \<open>
  ec_loop(stk, EcIdle, []) ::= ec_collect stk []
| ec_loop(stk, EcIdle, Node a # ps) ::= ec_loop (EcDone a # stk) EcIdle ps
| ec_loop(stk, EcIdle, Delims d n co cc # ps) ::=
    choose {
      n = 0 => ec_loop stk EcIdle ps
    | cc => ec_loop stk (EcPending d n n co) ps
    | co => ec_loop (EcOpen d n n False # stk) EcIdle ps
    | _ => ec_loop (EcDone (Text (replicate n d)) # stk) EcIdle ps
    }
| ec_loop(stk, EcPending d orig m co, ps) ::=
    match(ec_seek d orig co stk []) {
      None =>
        ec_loop (if co then EcOpen d orig m True # stk else EcDone
          (Text (replicate m d)) # stk) EcIdle ps
    | Some (EcHit inner lo n cc below) =>
        choose {
          2 \<le> n \<and> 2 \<le> m =>
            ec_loop (EcDone (Strong inner) # (if 2 < n then EcOpen d
              lo (n - 2) cc # below else below)) (if 2 < m then EcPending d orig (m - 2) co
              else EcIdle) ps
        | _ =>
            ec_loop (EcDone (Emphasis inner) # (if 1 < n then EcOpen
              d lo (n - 1) cc # below else below)) (if 1 < m then EcPending d orig (m - 1) co
              else EcIdle) ps
        }
    }
\<close>
  by pat_completeness auto

termination
  by (relation "measures [\<lambda>(stk, cur, ps). length ps, \<lambda>(stk, cur, ps). ec_size cur]")
     auto

rtg_attribute resolve_runs :: "piece list \<Rightarrow> inline list" where \<open>
  ResolveRuns(ps) ::= ec_loop [] EcIdle ps
\<close>

end
