theory Scalars
imports Rule_Syntax
begin

text \<open>Provide the common character operations for the block and inline grammars. The
  dictionaries are fixed parameters shared by all lookups during a parse.\<close>

section \<open>Unicode scalars and lexical judgements\<close>

text \<open>Represent source and output strings uniformly as lists of code points.\<close>
type_synonym glyphs = "nat list"

text \<open>Pair a successful parser result with the remaining input, using absence for
  failure.\<close>
type_synonym 'a reading = "('a \<times> glyphs) option"

text \<open>Keep destination and title together for links and images.\<close>
type_synonym target = "glyphs \<times> glyphs"

text \<open>Retain reference bindings in source order for first-match lookup.\<close>
type_synonym tape = "(glyphs \<times> target) list"

text \<open>Convert a fixed HOL string into the code points expected by grammar rules.\<close>
cm_rule ascii :: "string \<Rightarrow> glyphs" where
  "ascii s \<longmapsto>\<^sub>r map nat_of_char s"

text \<open>Name the normalized line terminator for block and inline rules.\<close>
abbreviation lf :: nat where "lf \<equiv> 10"

text \<open>Name the tab character used in indentation calculations.\<close>
abbreviation tab :: nat where "tab \<equiv> 9"

text \<open>Name an ordinary space for whitespace handling and tab expansion.\<close>
abbreviation sp :: nat where "sp \<equiv> 32"

text \<open>Identify the backslash that introduces escapes.\<close>
abbreviation slash :: nat where "slash \<equiv> 92"

text \<open>Identify the backtick used in fences and code spans.\<close>
abbreviation tick :: nat where "tick \<equiv> 96"

text \<open>Return the first character or zero at end of input so lexical guards can test a
  sentinel without consuming text.\<close>
abbreviation at0 :: "glyphs \<Rightarrow> nat" where "at0 xs \<equiv> (case xs of [] \<Rightarrow> 0 | c # _ \<Rightarrow> c)"

text \<open>Test membership in a finite list of characters.\<close>
abbreviation has :: "glyphs \<Rightarrow> nat \<Rightarrow> bool" where "has xs c \<equiv> List.member xs c"

text \<open>Check a fixed prefix before dispatching to a more specific rule.\<close>
abbreviation begins :: "glyphs \<Rightarrow> glyphs \<Rightarrow> bool" where "begins p xs \<equiv> (take (length p) xs = p)"

text \<open>Take the initial contiguous run of equal markers.\<close>
abbreviation runOf :: "nat \<Rightarrow> glyphs \<Rightarrow> glyphs" where "runOf c \<equiv> takeWhile ((=) c)"

text \<open>Recognize spaces and tabs within a physical line.\<close>
abbreviation horizontal :: "nat \<Rightarrow> bool" where "horizontal c \<equiv> (c = sp \<or> c = tab)"

text \<open>Recognize whitespace used by lexical rules.\<close>
abbreviation white :: "nat \<Rightarrow> bool" where "white c \<equiv> (horizontal c \<or> c = lf \<or> c = 13)"

text \<open>Remove trailing whitespace when preparing a block field.\<close>
cm_rule rtrim :: "glyphs \<Rightarrow> glyphs" where
  "rtrim xs \<longmapsto>\<^sub>r rev (dropWhile white (rev xs))"

text \<open>Strip surrounding whitespace before interpreting a field.\<close>
cm_rule trim :: "glyphs \<Rightarrow> glyphs" where
  "trim xs \<longmapsto>\<^sub>r rtrim (dropWhile white xs)"

text \<open>Fold an ASCII letter to lowercase for case-insensitive matching.\<close>
cm_rule lower :: "nat \<Rightarrow> nat" where
  "lower c \<longmapsto>\<^sub>r (if glyph ''A'' \<le> c \<and> c \<le> glyph ''Z'' then c+32 else c)"

text \<open>Test for an ASCII letter in a lexical production.\<close>
cm_rule letter :: "nat \<Rightarrow> bool" where
  "letter c \<longmapsto>\<^sub>r (glyph ''a'' \<le> lower c \<and> lower c \<le> glyph ''z'')"

text \<open>Test for a decimal digit before accumulating a number.\<close>
cm_rule digit :: "nat \<Rightarrow> bool" where
  "digit c \<longmapsto>\<^sub>r (glyph ''0'' \<le> c \<and> c \<le> glyph ''9'')"

text \<open>Combine letter and digit tests for lexical names.\<close>
abbreviation alnum :: "nat \<Rightarrow> bool" where "alnum c \<equiv> (letter c \<or> digit c)"

text \<open>Recognize ASCII punctuation that may be backslash-escaped.\<close>
cm_rule punct :: "nat \<Rightarrow> bool" where
  "punct c \<longmapsto>\<^sub>r (32 < c \<and> c < 127 \<and> \<not> alnum c)"

text \<open>Turn a Boolean condition into success or failure in an optional computation.\<close>
cm_rule guardP :: "bool \<Rightarrow> unit option" where
  "guardP b \<longmapsto>\<^sub>r (if b then Some () else None)"

text \<open>Ordered choice expands to a case, so only a failed left arm tries the right arm.\<close>

text \<open>Delay the fallback parser until the first alternative fails.\<close>
definition retry :: "'a option \<Rightarrow> (unit \<Rightarrow> 'a option) \<Rightarrow> 'a option" where
 "retry x f = (case x of None \<Rightarrow> f () | Some u \<Rightarrow> Some u)"

text \<open>Give optional parsers a right-associative choice operator for ordered alternatives.\<close>
syntax "_choiceCM" :: "logic \<Rightarrow> logic \<Rightarrow> logic" (infixr "\<oplus>\<^sub>p" 52)

text \<open>Delay the right operand of choice until the left parser fails, keeping the original
  input available.\<close>
translations "x \<oplus>\<^sub>p y" \<rightharpoonup> "CONST retry x (\<lambda>_. y)"

text \<open>Store ordered ranges and their values in a binary search tree.\<close>
datatype dictionary = Vacant | Branch dictionary nat nat glyphs dictionary

text \<open>Group the fixed Unicode and entity dictionaries used throughout parsing.\<close>
datatype tables = Tables (spaces: dictionary) (symbols: dictionary)
  (folding: dictionary) (entities: dictionary)

text \<open>Search a dictionary for the entry covering a key.\<close>
primrec lookupD :: "dictionary \<Rightarrow> nat \<Rightarrow> glyphs option" where
  "lookupD Vacant k = None"
| "lookupD (Branch l a b v r) k =
    (if k < a then lookupD l k else if b < k then lookupD r k else Some v)"

text \<open>Use Unicode whitespace classification when testing delimiter flanks.\<close>
cm_rule whitespace :: "tables \<Rightarrow> nat \<Rightarrow> bool" where
  "whitespace t c \<longmapsto>\<^sub>r (if c < 128 then white c \<or> c=12 else lookupD (spaces t) c \<noteq> None)"

text \<open>Use Unicode punctuation classification when testing delimiter flanks.\<close>
cm_rule punctuation :: "tables \<Rightarrow> nat \<Rightarrow> bool" where
  "punctuation t c \<longmapsto>\<^sub>r (if c < 128 then punct c else lookupD (symbols t) c \<noteq> None)"

text \<open>Fold label characters using the dictionary before comparing reference keys.\<close>
cm_rule casefold :: "tables \<Rightarrow> nat \<Rightarrow> glyphs" where
  "casefold t c \<longmapsto>\<^sub>r (if c < 128 then [lower c] else
    case lookupD (folding t) c of None \<Rightarrow> [c] | Some xs \<Rightarrow> xs)"

text \<open>Replace invalid numeric character references with the replacement character.\<close>
cm_rule scalar :: "nat \<Rightarrow> nat" where
  "scalar n \<longmapsto>\<^sub>r (if n=0 \<or> (55296 \<le> n \<and> n \<le> 57343) \<or> n>1114111 then 65533 else n)"

text \<open>Convert a hexadecimal character to its numerical value for character references.\<close>
cm_rule hexDigit :: "nat \<Rightarrow> nat" where
  "hexDigit c \<longmapsto>\<^sub>r (if digit c then c - glyph ''0'' else if glyph ''a'' \<le> lower c \<and> lower c \<le> glyph ''f'' then lower c-87 else 16)"

text \<open>Accumulate digits in the chosen radix.\<close>
cm_rule number :: "nat \<Rightarrow> glyphs \<Rightarrow> nat" where
  "number b ds \<longmapsto>\<^sub>r foldl (\<lambda>n d. b*n + hexDigit d) 0 ds"

text \<open>Read a bounded numeric character reference and check its terminator.\<close>
cm_rule numeric :: "nat \<Rightarrow> nat \<Rightarrow> glyphs \<Rightarrow> glyphs reading" where
  "numeric base limit xs \<longmapsto>\<^sub>r (let ds = takeWhile (\<lambda>d. hexDigit d < base) (take limit xs);
     ys = drop (length ds) xs in
   if ds \<noteq> [] \<and> at0 ys = glyph '';'' then Some ([scalar (number base ds)], tl ys) else None)"

text \<open>Decode a named or numeric character reference in the input.\<close>
cm_rule entity :: "tables \<Rightarrow> glyphs \<Rightarrow> glyphs reading" where
  "entity t xs \<longmapsto>\<^sub>r (if at0 xs = glyph ''#'' then
    (if lower (at0 (tl xs)) = glyph ''x'' then numeric 16 6 (drop 2 xs) else numeric 10 7 (tl xs))
   else let name = takeWhile alnum (take 31 xs); ys = drop (length name) xs
    in if at0 ys = glyph '';'' then map_option (\<lambda>v. (v,tl ys))
      (lookupD (entities t) (foldl (\<lambda>a c. 128*a+c) 0 name)) else None)"

text \<open>Interpret escapes and entities while scanning a text field.\<close>
primrec decodeEsc :: "nat \<Rightarrow> tables \<Rightarrow> glyphs \<Rightarrow> glyphs \<Rightarrow> glyphs" where
 "decodeEsc 0 t xs acc = rev acc"
| "decodeEsc (Suc n) t xs acc = (case xs of [] \<Rightarrow> rev acc | c#cs \<Rightarrow>
    if c=slash \<and> punct (at0 cs) then decodeEsc n t (tl cs) (at0 cs # acc)
    else case (if c = glyph ''&'' then entity t cs else None) of
      None \<Rightarrow> decodeEsc n t cs (c#acc)
    | Some (v,ys) \<Rightarrow> decodeEsc n t ys (rev v @ acc))"

text \<open>Decode escaped text for use in link and block fields.\<close>
cm_rule unescape :: "tables \<Rightarrow> glyphs \<Rightarrow> glyphs" where
  "unescape t xs \<longmapsto>\<^sub>r decodeEsc (length xs) t xs []"

text \<open>Accumulate normalized source characters while processing line endings and nulls.\<close>
primrec normalizeAcc :: "glyphs \<Rightarrow> bool \<Rightarrow> glyphs \<Rightarrow> glyphs" where
 "normalizeAcc [] cr acc = rev acc"
| "normalizeAcc (c#cs) cr acc = normalizeAcc cs (c=13)
    (if c=lf \<and> cr then acc else (if c=13 then lf else scalar c)#acc)"

text \<open>Prepare the source for block extraction with uniform line endings and replacement
  characters.\<close>
cm_rule normalize :: "glyphs \<Rightarrow> glyphs" where
  "normalize xs \<longmapsto>\<^sub>r normalizeAcc xs False []"
end
