theory Scalars
imports Rule_Syntax
begin

section \<open>Unicode scalars and lexical judgements\<close>
type_synonym glyphs = "nat list"
type_synonym 'a reading = "('a \<times> glyphs) option"
type_synonym target = "glyphs \<times> glyphs"
type_synonym tape = "(glyphs \<times> target) list"

cm_rule ascii :: "string \<Rightarrow> glyphs" where
  "ascii s \<longmapsto>\<^sub>r map nat_of_char s"
abbreviation lf :: nat where "lf \<equiv> 10"
abbreviation tab :: nat where "tab \<equiv> 9"
abbreviation sp :: nat where "sp \<equiv> 32"
abbreviation slash :: nat where "slash \<equiv> 92"
abbreviation tick :: nat where "tick \<equiv> 96"
abbreviation at0 :: "glyphs \<Rightarrow> nat" where "at0 xs \<equiv> (case xs of [] \<Rightarrow> 0 | c # _ \<Rightarrow> c)"
abbreviation has :: "glyphs \<Rightarrow> nat \<Rightarrow> bool" where "has xs c \<equiv> List.member xs c"
abbreviation begins :: "glyphs \<Rightarrow> glyphs \<Rightarrow> bool" where "begins p xs \<equiv> (take (length p) xs = p)"
abbreviation runOf :: "nat \<Rightarrow> glyphs \<Rightarrow> glyphs" where "runOf c \<equiv> takeWhile ((=) c)"
abbreviation horizontal :: "nat \<Rightarrow> bool" where "horizontal c \<equiv> (c = sp \<or> c = tab)"
abbreviation white :: "nat \<Rightarrow> bool" where "white c \<equiv> (horizontal c \<or> c = lf \<or> c = 13)"

cm_rule rtrim :: "glyphs \<Rightarrow> glyphs" where
  "rtrim xs \<longmapsto>\<^sub>r rev (dropWhile white (rev xs))"

cm_rule trim :: "glyphs \<Rightarrow> glyphs" where
  "trim xs \<longmapsto>\<^sub>r rtrim (dropWhile white xs)"

cm_rule lower :: "nat \<Rightarrow> nat" where
  "lower c \<longmapsto>\<^sub>r (if glyph ''A'' \<le> c \<and> c \<le> glyph ''Z'' then c+32 else c)"

cm_rule letter :: "nat \<Rightarrow> bool" where
  "letter c \<longmapsto>\<^sub>r (glyph ''a'' \<le> lower c \<and> lower c \<le> glyph ''z'')"

cm_rule digit :: "nat \<Rightarrow> bool" where
  "digit c \<longmapsto>\<^sub>r (glyph ''0'' \<le> c \<and> c \<le> glyph ''9'')"
abbreviation alnum :: "nat \<Rightarrow> bool" where "alnum c \<equiv> (letter c \<or> digit c)"

cm_rule punct :: "nat \<Rightarrow> bool" where
  "punct c \<longmapsto>\<^sub>r (32 < c \<and> c < 127 \<and> \<not> alnum c)"

cm_rule guardP :: "bool \<Rightarrow> unit option" where
  "guardP b \<longmapsto>\<^sub>r (if b then Some () else None)"

text \<open>Ordered choice expands to a case, so only a failed left arm tries the right arm.\<close>

definition retry :: "'a option \<Rightarrow> (unit \<Rightarrow> 'a option) \<Rightarrow> 'a option" where
 "retry x f = (case x of None \<Rightarrow> f () | Some u \<Rightarrow> Some u)"
syntax "_choiceCM" :: "logic \<Rightarrow> logic \<Rightarrow> logic" (infixr "\<oplus>\<^sub>p" 52)
translations "x \<oplus>\<^sub>p y" \<rightharpoonup> "CONST retry x (\<lambda>_. y)"

datatype dictionary = Vacant | Branch dictionary nat nat glyphs dictionary

datatype tables = Tables (spaces: dictionary) (symbols: dictionary)
  (folding: dictionary) (entities: dictionary)

primrec lookupD :: "dictionary \<Rightarrow> nat \<Rightarrow> glyphs option" where
  "lookupD Vacant k = None"
| "lookupD (Branch l a b v r) k =
    (if k < a then lookupD l k else if b < k then lookupD r k else Some v)"

cm_rule whitespace :: "tables \<Rightarrow> nat \<Rightarrow> bool" where
  "whitespace t c \<longmapsto>\<^sub>r (if c < 128 then white c \<or> c=12 else lookupD (spaces t) c \<noteq> None)"

cm_rule punctuation :: "tables \<Rightarrow> nat \<Rightarrow> bool" where
  "punctuation t c \<longmapsto>\<^sub>r (if c < 128 then punct c else lookupD (symbols t) c \<noteq> None)"

cm_rule casefold :: "tables \<Rightarrow> nat \<Rightarrow> glyphs" where
  "casefold t c \<longmapsto>\<^sub>r (if c < 128 then [lower c] else
    case lookupD (folding t) c of None \<Rightarrow> [c] | Some xs \<Rightarrow> xs)"

cm_rule scalar :: "nat \<Rightarrow> nat" where
  "scalar n \<longmapsto>\<^sub>r (if n=0 \<or> (55296 \<le> n \<and> n \<le> 57343) \<or> n>1114111 then 65533 else n)"

cm_rule hexDigit :: "nat \<Rightarrow> nat" where
  "hexDigit c \<longmapsto>\<^sub>r (if digit c then c - glyph ''0'' else if glyph ''a'' \<le> lower c \<and> lower c \<le> glyph ''f'' then lower c-87 else 16)"

cm_rule number :: "nat \<Rightarrow> glyphs \<Rightarrow> nat" where
  "number b ds \<longmapsto>\<^sub>r foldl (\<lambda>n d. b*n + hexDigit d) 0 ds"

cm_rule numeric :: "nat \<Rightarrow> nat \<Rightarrow> glyphs \<Rightarrow> glyphs reading" where
  "numeric base limit xs \<longmapsto>\<^sub>r (let ds = takeWhile (\<lambda>d. hexDigit d < base) (take limit xs);
     ys = drop (length ds) xs in
   if ds \<noteq> [] \<and> at0 ys = glyph '';'' then Some ([scalar (number base ds)], tl ys) else None)"

cm_rule entity :: "tables \<Rightarrow> glyphs \<Rightarrow> glyphs reading" where
  "entity t xs \<longmapsto>\<^sub>r (if at0 xs = glyph ''#'' then
    (if lower (at0 (tl xs)) = glyph ''x'' then numeric 16 6 (drop 2 xs) else numeric 10 7 (tl xs))
   else let name = takeWhile alnum (take 31 xs); ys = drop (length name) xs
    in if at0 ys = glyph '';'' then map_option (\<lambda>v. (v,tl ys))
      (lookupD (entities t) (foldl (\<lambda>a c. 128*a+c) 0 name)) else None)"

primrec decodeEsc :: "nat \<Rightarrow> tables \<Rightarrow> glyphs \<Rightarrow> glyphs \<Rightarrow> glyphs" where
 "decodeEsc 0 t xs acc = rev acc"
| "decodeEsc (Suc n) t xs acc = (case xs of [] \<Rightarrow> rev acc | c#cs \<Rightarrow>
    if c=slash \<and> punct (at0 cs) then decodeEsc n t (tl cs) (at0 cs # acc)
    else case (if c = glyph ''&'' then entity t cs else None) of
      None \<Rightarrow> decodeEsc n t cs (c#acc)
    | Some (v,ys) \<Rightarrow> decodeEsc n t ys (rev v @ acc))"

cm_rule unescape :: "tables \<Rightarrow> glyphs \<Rightarrow> glyphs" where
  "unescape t xs \<longmapsto>\<^sub>r decodeEsc (length xs) t xs []"

primrec normalizeAcc :: "glyphs \<Rightarrow> bool \<Rightarrow> glyphs \<Rightarrow> glyphs" where
 "normalizeAcc [] cr acc = rev acc"
| "normalizeAcc (c#cs) cr acc = normalizeAcc cs (c=13)
    (if c=lf \<and> cr then acc else (if c=13 then lf else scalar c)#acc)"

cm_rule normalize :: "glyphs \<Rightarrow> glyphs" where
  "normalize xs \<longmapsto>\<^sub>r normalizeAcc xs False []"
end
